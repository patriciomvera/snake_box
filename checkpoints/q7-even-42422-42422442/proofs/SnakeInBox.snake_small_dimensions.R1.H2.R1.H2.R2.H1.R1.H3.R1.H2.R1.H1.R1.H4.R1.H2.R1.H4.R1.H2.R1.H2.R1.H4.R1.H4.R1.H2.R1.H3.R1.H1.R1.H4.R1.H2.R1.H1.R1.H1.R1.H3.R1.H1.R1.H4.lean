import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s22831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954870334929666092) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 8855211866882985787432) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 78074720927756) (lf 1663051) (lf 1663051)) (node (lf 62129722499121) (lf 8560226092389193351210) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 92918464454789) (lf 7822104113566684741648) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707655931444491223180) (lf 1080958476622889004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898621072) (lf 1099008060846604300) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 141303352131776)) (node (node (lf 44531361882121) (lf 8855391997673941401616) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 7822347334334842257472) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 130852890460196) (lf 1810587) (lf 1810587)) (lf 3473729)) (node (node (lf 972861642219094152) (lf 7084306415907579953182) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028272) (lf 140752454975524) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449944167) (lf 6494001601647080685604) (lf 7449944167) (lf 7449944167)) (lf 3473785))) (node (node (node (lf 1597587) (lf 900827140340645946) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 8855337967672552390696) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695823) (lf 96766418878476) (lf 1695823) (lf 1695823)) (node (lf 141303419314353) (lf 1153025970023153712) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9597722763) (lf 7084306408210998558736) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 900819989085880374) (lf 12819161231) (lf 12819161231)) (node (lf 729159) (lf 8560027918612425900046) (lf 729159) (lf 729159)) (lf 3162383)) (node (node (lf 936828446616682632) (lf 7084306412609045069848) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107875993) (lf 954873080219074632) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 127554758180906) (lf 1843423) (lf 1843423)) (lf 3457357)) (node (node (lf 1220749) (lf 6863008537417445982238) (lf 1220749) (lf 1220749)) (node (lf 1630403) (lf 1152998479547695112) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 1153018272636338212) (lf 132506789388489) (lf 132506789388489)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 1080971125838446656) (lf 10000375941) (lf 10000375941)) (node (lf 10994736873683535806474) (lf 7084387488397454164012) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523155985) (lf 6494001588452941152268) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706416615636) (lf 1044942878038360132) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9887797121270329483268) (lf 8855256889685120040976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695639569) (lf 7822284280641524072506) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728663) (lf 90169885884436) (lf 1728663) (lf 1728663)) (lf 3490079)) (node (node (lf 10268876947) (lf 7084387477402337886232) (lf 10268876947) (lf 10268876947)) (node (lf 12550824091) (lf 1080977168320561230) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 16376021042) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 16375676936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 140753864261668) (lf 16040943787) (lf 16040943787)) (lf 878296495538143256))) (node (node (node (lf 11208417415) (lf 1008922877850550356) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 8265042159511796252716) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192721) (lf 1153018271025725452) (lf 62128917192721) (lf 62128917192721)) (node (lf 25502253148) (lf 140753864474686) (lf 25502253148) (lf 25502253148))) (node (node (lf 10671497359) (lf 864770301345923088) (lf 10671497359) (lf 10671497359)) (node (lf 132504104607889) (lf 8855392020763685584954) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901657) (lf 1153018271562596372) (lf 8120901657) (lf 8120901657)) (lf 3178801)) (node (node (lf 12282159251) (lf 8265042148516679974936) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 14966669354) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 16376168516) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 1368103) (lf 8855364983772758523934) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 8560081958509419560968) (lf 128107132035271) (lf 128107132035271)) (node (lf 131957302001836) (lf 140753864278054) (lf 131957302001836) (lf 131957302001836)) (lf 927848736225869854)))) (node (node (node (node (lf 1138821) (lf 107213927415852) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 7084387486198430908456) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053955576127045770) (lf 7674485122781442850828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419363565) (lf 1153051258388316202) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 110511187435657) (lf 6346391609265000529936) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468651) (lf 8264979114614571089974) (lf 16040468651) (lf 16040468651)) (node (lf 1990867) (lf 90169483231246) (lf 1990867) (lf 1990867)) (lf 3227907)) (node (node (lf 10035389073414974177288) (lf 6198817661073102192664) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 8265096213702441074752) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 96768163708966) (lf 1728667) (lf 1728667)) (lf 3178821)) (node (node (lf 972878684850651272) (lf 8264898036627138740254) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 21475369008) (lf 140752455090226) (lf 21475369008) (lf 21475369008)) (node (lf 15638257863) (lf 8781397866791225835556) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1008908582051905594) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1008898681950797864) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920481182758551566) (lf 127552744914956) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8892402629997261095088) (lf 8707908134668730171440) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403045515) (lf 756683910288834576) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 1080963973643862070) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 974931) (lf 8560036925811680657422) (lf 974931) (lf 974931)) (lf 3490065)) (node (node (lf 936845489248239752) (lf 7084324427007554584600) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105565532897432) (lf 1008919572671742028) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401323098192) (lf 17181261866) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440975)) (node (node (lf 1302559) (lf 819742001653530654) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1153002877594271752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461608) (lf 1044936279626416164) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 878301992559493136))) (node (node (node (lf 13221666949) (lf 927851487487967304) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 8264979109117012951084) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 828755799320117260) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 134155989352552) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 837748700628860944) (lf 11611021453) (lf 11611021453)) (node (lf 16174686381) (lf 900822185156345914) (lf 16174686381) (lf 16174686381)) (node (lf 2023575) (lf 12349243412) (lf 2023575) (lf 2023575)) (lf 3227941)) (node (node (lf 117108257235077) (lf 8855274908481676066840) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227823600260169882) (lf 9127485448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 13960151120) (lf 1876131) (lf 1876131)) (lf 3391835)) (node (node (lf 1368227) (lf 7600959365160463040542) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 828752500516749320) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194637) (lf 828759099599880230) (lf 7584194637) (lf 7584194637)) (lf 878307490654584856))) (node (node (node (lf 40133315338247) (lf 1080987068958376032) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234469) (lf 954857684640301100) (lf 11611234469) (lf 11611234469)) (node (lf 132505178595529) (lf 882806691430170636) (lf 132505178595529) (lf 132505178595529)) (node (lf 25502253148) (lf 140753864523844) (lf 25502253148) (lf 25502253148))) (node (node (lf 13892706443) (lf 8265042144118633463824) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 1080966173204283450) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 1153025968144105492) (lf 15101272265) (lf 15101272265)) (lf 3359031)) (node (node (lf 1253401) (lf 954846689524023320) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 14966734898) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 130855843250256) (lf 7315693605) (lf 7315693605)) (lf 3195245)) (node (node (lf 88859811120682653817520134) (lf 954849990474891294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 1062950676256882696) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090831) (lf 7231916403891613597738) (lf 132507192090831) (lf 132507192090831)) (lf 1080971123556745246)))) (node (node (node (node (lf 1138823) (lf 927848737836482614) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 7600923341861002149928) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 1152999579327774732) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363505) (lf 1153019372953288752) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7379382255801213173892) (lf 7379409277394614468624) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243151) (lf 864791189114060854) (lf 12819243151) (lf 12819243151)) (node (lf 102762089264516544363790356) (lf 127552879132686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178761)) (node (node (lf 79724190736521) (lf 7379409281792660979736) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1008911877701107776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 129753513033766) (lf 6510321741) (lf 6510321741)) (lf 3342661)) (node (node (lf 1269907) (lf 7084324430306089467934) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 140753327874156) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 8707628904894762926116) (lf 1908841) (lf 1908841)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 900827140743299136) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289417) (lf 1080956277599633448) (lf 128104984289417) (lf 128104984289417)) (node (lf 8191291231262545068174) (lf 6272631652368769122316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 1062950679075455026) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 8264916043329066860560) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176328683662) (lf 8265096208204882935862) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974871) (lf 140749837549582) (lf 974871) (lf 974871)) (lf 3408153)) (node (node (lf 12013723795) (lf 7822194189957278826520) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 1080980466318344268) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556769360) (lf 107763951239216) (lf 193520556769360) (lf 193520556769360)) (lf 3244369)) (node (node (lf 1288063580368977934) (lf 7822257243650597011486) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1026937276696404162) (lf 96766150443016) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 1153025969217847332) (lf 7449976939) (lf 7449976939)) (lf 900827137522073616))) (node (node (node (lf 1006706695) (lf 113262784528460) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 864785691555921964) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1153014972490792972) (lf 62127843418185) (lf 62127843418185)) (node (lf 135805928259766) (lf 140753327554668) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 43432789811215) (lf 8855274904083629555728) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460881) (lf 927843783054819386) (lf 12953460881) (lf 12953460881)) (node (lf 5973385289) (lf 129752305074196) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 2080579607) (lf 7600923333064909127704) (lf 2080579607) (lf 2080579607)) (node (lf 1581229) (lf 14966489108) (lf 1581229) (lf 1581229)) (node (lf 1990891) (lf 2097336) (lf 1990891) (lf 1990891)) (lf 3440993)) (node (node (lf 3020234789) (lf 900806794946347038) (lf 3020234789) (lf 3020234789)) (node (lf 57729796874249) (lf 1153011673687425032) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 1044936279760633894) (lf 7315497005) (lf 7315497005)) (lf 1080971123154092056))) (node (node (node (lf 40134926082057) (lf 5829855753602429288464) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 7822347323339725979692) (lf 11879686309) (lf 11879686309)) (node (lf 132505178595473) (lf 140749837533196) (lf 132505178595473) (lf 132505178595473)) (node (lf 25636487230) (lf 140753864622160) (lf 25636487230) (lf 25636487230))) (node (node (lf 7600770206283894702214) (lf 954842291477512208) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3422855189) (lf 8265042170506912530496) (lf 3422855189) (lf 3422855189)) (node (lf 761931) (lf 96768029491236) (lf 761931) (lf 761931)) (lf 3359035)) (node (node (lf 1261056275853262856) (lf 927825094175735832) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691372703) (lf 15839518828) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241477) (lf 130857453863016) (lf 15638241477) (lf 15638241477)) (lf 3375473)) (node (node (lf 100616656707719) (lf 6715389554328785485864) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 1098986070345285640) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080995317913796814) (lf 8707664936990316838954) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 864783491727163427)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 864783495485456424) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344237589254090412032012) (lf 1153002877862707212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057856689) (lf 134152768061488) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7379454317793767399556) (lf 8264852992934283558928) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040419495) (lf 864791192066850870) (lf 16040419495) (lf 16040419495)) (node (lf 8117540287063797563540) (lf 6125057700878335901710) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178765)) (node (node (lf 97316510998665) (lf 8264852997332330070040) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651826838) (lf 1080973869248512072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761933) (lf 97867943788586) (lf 761933) (lf 761933)) (lf 3457353)) (node (node (lf 10671579275) (lf 7822194193255813709854) (lf 10671579275) (lf 10671579275)) (node (lf 17248559281) (lf 6051162634893771505672) (lf 17248559281) (lf 17248559281)) (node (lf 66527500509225) (lf 7010555471708161441828) (lf 66527500509225) (lf 66527500509225)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 954870336271843392) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 7822239236948668891180) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 8560027917512914272268) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 1153051258925187122) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 42334217707533) (lf 819734302119346192) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672361) (lf 1080963974181027894) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777863) (lf 1098992667817803790) (lf 1777863) (lf 1777863)) (lf 3359007)) (node (node (lf 46730922074131) (lf 7084369463003828371480) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819325107) (lf 131949449314380) (lf 12819325107) (lf 12819325107)) (node (lf 1153045214564942032) (lf 16376004656) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473749)) (node (node (lf 999903581552459918) (lf 7379562407478526738462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 114358336749576) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 8781695104366632828964) (lf 16846266603) (lf 16846266603)) (lf 89619862323216))) (node (node (node (lf 10134560903) (lf 13087211596) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 8855301941074556616748) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 7231916387398939181068) (lf 62127843418129) (lf 62127843418129)) (node (lf 1693419988264484952) (lf 1153035866567475262) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9731956875) (lf 7600923328666862616592) (lf 9731956875) (lf 9731956875)) (node (lf 132503030833297) (lf 102262635069498) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967257) (lf 8707601874500905631764) (lf 8120967257) (lf 8120967257)) (lf 3195179)) (node (node (lf 10671562903) (lf 864774699392434200) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244511) (lf 14966620196) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990819) (lf 17181425726) (lf 1990819) (lf 1990819)) (lf 3539297)) (node (node (lf 1026915284316102818) (lf 1080950779504328734) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485861384) (lf 1153012773199069192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957302051044) (lf 8560226090190170095654) (lf 131957302051044) (lf 131957302051044)) (lf 878301993499017246))) (node (node (node (lf 92918464454791) (lf 7084234350616960499728) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611185293) (lf 8855392013067104190508) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353681) (lf 8707800028486463782924) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248944320) (lf 140753864851564) (lf 17248944320) (lf 17248944320))) (node (node (lf 26939175854089) (lf 8265069165716397735952) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 954868679756578880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 614427) (lf 107763145932836) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 101715094446217) (lf 8855446045267516456984) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 116010826104868) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 17181802604) (lf 15906676901) (lf 15906676901)) (lf 3375481)) (node (node (lf 1384489) (lf 774711499985092648) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 8781695088973470040072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856946225) (lf 134152768012330) (lf 62129856946225) (lf 62129856946225)) (lf 864785697394393132))))) (node (node (node (node (node (lf 90119) (lf 1008900885470511148) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 774711502937882664) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 6051171644292049518604) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510795824) (lf 8781695107665167712298) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 110510650499205) (lf 8264825971336519286800) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669927) (lf 7084387493895012302902) (lf 11879669927) (lf 11879669927)) (node (lf 696403) (lf 1153051256375050252) (lf 696403) (lf 696403)) (lf 3162371)) (node (node (lf 44533509398541) (lf 954842293893496848) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 8265069192104676802624) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 16375906340) (lf 1827019) (lf 1827019)) (lf 3506497)) (node (node (lf 972878684850667668) (lf 7379454321087469649950) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 21475369022) (lf 140752454991910) (lf 21475369022) (lf 21475369022)) (node (lf 7047274535) (lf 828753601907441700) (lf 7047274535) (lf 7047274535)) (lf 3506553))) (node (node (node (lf 7158066364012550996100) (lf 107214866579514) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 900812292504485928) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806735) (lf 12349177868) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789224625) (lf 7674728336952530599984) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403029131) (lf 7379454313390888255504) (lf 10403029131) (lf 10403029131)) (node (lf 16040386703) (lf 927841584031563830) (lf 16040386703) (lf 16040386703)) (node (lf 974937) (lf 8707601871202370748430) (lf 974937) (lf 974937)) (lf 3293455)) (node (node (lf 7674638247921714299016) (lf 7822176175558769311768) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106115288604825) (lf 8855446071655795523656) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 129753781469226) (lf 1827023) (lf 1827023)) (lf 3490125)) (node (node (lf 1810581) (lf 7084369466302363254814) (lf 1810581) (lf 1810581)) (node (lf 1663171) (lf 78074452492296) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 1153019372147982372) (lf 132506789388457) (lf 132506789388457)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 105564055994432) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 7379535393577343860780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412361) (lf 828753600296828940) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443539668) (lf 1062957276547874884) (lf 16443539668) (lf 16443539668))) (node (node (lf 9731940491) (lf 819734305072136208) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446929) (lf 8265006138411358617658) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826967) (lf 91269397528596) (lf 1826967) (lf 1826967)) (lf 3522847)) (node (node (lf 14295408787) (lf 837753098675372056) (lf 14295408787) (lf 14295408787)) (node (lf 16845856947) (lf 1008922872817385556) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 17181327410) (lf 1925349) (lf 1925349)) (lf 3473751)) (node (node (lf 352291) (lf 8855301933377975222302) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 17180983304) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 6567806593440074252326) (lf 16846250155) (lf 16846250155)) (lf 819744752580083736))) (node (node (node (lf 13356032135) (lf 1080980471888609364) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 8855337969871575646252) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553901283135817486237712) (lf 8707664920497642422284) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3113068) (lf 1098992671441682500) (lf 3113068) (lf 3113068))) (node (node (lf 113810124972175) (lf 900799095412162576) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855301943827363070096) (lf 954865383637680186) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101272277) (lf 1062950677062189076) (lf 15101272277) (lf 15101272277)) (lf 3211569)) (node (node (lf 10671546503) (lf 8855337958876459368472) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 14161412144) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 17181474884) (lf 7047258181) (lf 7047258181)) (lf 3309929)) (node (node (lf 10846928731713944436742) (lf 927828392710619166) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 8707655911099364409352) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 6567833617236861780010) (lf 1957999) (lf 1957999)) (lf 954870333990141982)))) (node (node (node (node (lf 1204357) (lf 878304194132918326) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 8264979106917989695528) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 8559928838321111941132) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107217) (lf 140753864310826) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 110512261177481) (lf 6715326490739862650896) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819243175) (lf 8855274924974350483510) (lf 12819243175) (lf 12819243175)) (node (lf 1728659) (lf 93468018163726) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 10035389090457605750796) (lf 6346391613663047041048) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669479) (lf 8855392024062220468288) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 97867675353126) (lf 1663131) (lf 1663131)) (lf 3195205)) (node (node (lf 1269787) (lf 8855193846986918133790) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 129757338861676) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 6494019616045590200356) (lf 15638257831) (lf 15638257831)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 1008913531397734458) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1080956277062467624) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920481182758518798) (lf 129751768203276) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9445818464107209818288) (lf 1099008063262523440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11476787339) (lf 7084324422609508073488) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 100063611813942) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 679959) (lf 828755799454334990) (lf 679959) (lf 679959)) (lf 3522833)) (node (node (lf 1204243) (lf 7379472332187444281368) (lf 1204243) (lf 1204243)) (node (lf 101717040758936) (lf 1080977167783411788) (lf 101717040758936) (lf 101717040758936)) (node (lf 1585320401323098192) (lf 97868346441776) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457359)) (node (node (lf 1288046537603203086) (lf 7084387480700872769566) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 97926681115941660810297348) (lf 90169080578056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 1062950678135930916) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 878304191582781456))) (node (node (node (lf 13221798021) (lf 1008916280780783688) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 8855274919476792344620) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412305) (lf 7674611223571009454092) (lf 53331750412305) (lf 53331750412305)) (node (lf 974903) (lf 140753059119208) (lf 974903) (lf 974903))) (node (node (lf 11610988677) (lf 7600896307069098344464) (lf 11610988677) (lf 11610988677)) (node (lf 12953460905) (lf 7600959380553625829434) (lf 12953460905) (lf 12953460905)) (node (lf 9076798002143725928598) (lf 104463537258516) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326245)) (node (node (lf 14295408773) (lf 837753101628162072) (lf 14295408773) (lf 14295408773)) (node (lf 12953542829) (lf 1004392886252634124) (lf 12953542829) (lf 12953542829)) (node (lf 1925351) (lf 15570763880) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 1400995) (lf 7822320294045380313118) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 8560027915313891016712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194605) (lf 8560081975002093977638) (lf 7584194605) (lf 7584194605)) (lf 107212584878104))) (node (node (node (lf 22541666230281) (lf 123156242038880) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234445) (lf 1008900880974053420) (lf 11611234445) (lf 11611234445)) (node (lf 114912858284177) (lf 1044936278015803404) (lf 114912858284177) (lf 114912858284177)) (node (lf 7986864191) (lf 8707908152260916215888) (lf 7986864191) (lf 7986864191))) (node (node (lf 10671480967) (lf 8855337954478412857360) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376620322978) (lf 900825483691229248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272217) (lf 140753864130580) (lf 15101272217) (lf 15101272217)) (lf 3408183)) (node (node (lf 1261021641035644936) (lf 1008889885857775640) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575611) (lf 13154017348) (lf 12953575611) (lf 12953575611)) (node (lf 6778560549) (lf 16376266832) (lf 6778560549) (lf 6778560549)) (lf 3342701)) (node (node (lf 10847144912192639614982) (lf 8855446048566051340318) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906181) (lf 134152767733768) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 8707655929791062081578) (lf 16175194347) (lf 16175194347)) (lf 89620801847326)))) (node (node (node (node (lf 1204359) (lf 954870335600754742) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 7822284270745919422504) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468997) (lf 6051198665889813790732) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507191877809) (lf 855785096081817648) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7379454313395251101828) (lf 711647911062257680) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468623) (lf 7822284278442500816950) (lf 16040468623) (lf 16040468623)) (node (lf 12544200349672429731860) (lf 130851414065166) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3211529)) (node (node (lf 97316511015053) (lf 711652309108768792) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925158) (lf 1080969471739166784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 16375922726) (lf 794717) (lf 794717)) (lf 3375433)) (node (node (lf 1269899) (lf 7379472335485979164702) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 17181868243) (lf 141300197744825) (lf 141300197744825)) (node (lf 66528037642313) (lf 1098971778572959780) (lf 66528037642313) (lf 66528037642313)) (lf 3473789))) (node (node (node (lf 2483200005) (lf 107215269232704) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 7084369473998944649260) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297806) (lf 6493992581253686394892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 134152768077874) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 774698308798349328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 12618104419557378146326) (lf 7674728318260832927758) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3424537)) (node (node (lf 12013756563) (lf 8264916047727113371672) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 116556286296140) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9445746397716005191888) (lf 127555160834096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375445)) (node (node (lf 10551816850382935736334) (lf 8264979101420431556638) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 954873085387358340) (lf 12349145096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742763) (lf 8560226089090658467876) (lf 7315742763) (lf 7315742763)) (lf 107212048007184))) (node (node (node (lf 2617319431) (lf 123156241842252) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 7600923344060025405484) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388905489) (lf 6567833600744187363340) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693419988264484952) (lf 140753461772398) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9961593089371192508422) (lf 837748703581650960) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174817457) (lf 954865381221695546) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 130851816718356) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 3691192343) (lf 7822284261949826400280) (lf 3691192343) (lf 3691192343)) (node (lf 12886425772) (lf 950349691261059092) (lf 12886425772) (lf 12886425772)) (node (lf 1925315) (lf 107764890763326) (lf 1925315) (lf 1925315)) (lf 3473761)) (node (node (lf 88255274378863047984037892) (lf 927828389892030494) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 6494001586253917896712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016382146554406048989228) (lf 1062950678270148646) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 89620399194136))) (node (node (node (lf 79791760605864921497911300) (lf 6346364587667236257808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 8265069181109560524844) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 1153025967607234572) (lf 132506252353737) (lf 132506252353737)) (node (lf 210014640652350) (lf 8781713156148537688168) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187857) (lf 1008885487811264528) (lf 1187857) (lf 1187857)) (node (lf 20669939748) (lf 8855337980866691924032) (lf 20669939748) (lf 20669939748)) (node (lf 761883) (lf 97867541135396) (lf 761883) (lf 761883)) (lf 3391803)) (node (node (lf 1261056275853246472) (lf 8265096191712208519192) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575583) (lf 2097235) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 16376463464) (lf 15638241445) (lf 15638241445)) (lf 3457393)) (node (node (lf 12282290311) (lf 6862963506918730334248) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906121) (lf 1153029265873731592) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 882806693443436586) (lf 1974385) (lf 1974385)) (lf 864783491928686632)))) (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 101716168335497) (lf 900812289551695912) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 90169349013516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347153) (lf 140749837828144) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1006739467) (lf 8855148803294062952464) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 900819986133090358) (lf 12819193999) (lf 12819193999)) (node (lf 9003002018649834406036) (lf 6272631653468280750094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244301)) (node (node (lf 114908697043081) (lf 8855148807692109463576) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 109959216463944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 12349423658) (lf 15101305045) (lf 15101305045)) (lf 3490121)) (node (node (lf 12550660251) (lf 8264916051025648255006) (lf 12550660251) (lf 12550660251)) (node (lf 1153027620231119024) (lf 6493884492663606050824) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 108807751488355205487820840) (lf 8560081973902582349860) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 1008911880586788928) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 8264961094718503436332) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523156041) (lf 8707601870102859120652) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443654372) (lf 1062953978012991550) (lf 16443654372) (lf 16443654372))) (node (node (lf 9887652990688889487364) (lf 7600878292670588829712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 7379562422871689527354) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023641) (lf 8707908115977032499214) (lf 2023641) (lf 2023641)) (lf 3408159)) (node (node (lf 5704425491) (lf 8264961083723387158552) (lf 5704425491) (lf 5704425491)) (node (lf 12819325099) (lf 954876378753957966) (lf 12819325099) (lf 12819325099)) (node (lf 1153045214564909264) (lf 17181311024) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490133)) (node (node (lf 999903581552427150) (lf 864777994974527518) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893181639) (lf 127552476479496) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 8781713118765142343716) (lf 15906726091) (lf 15906726091)) (lf 107212048367632))) (node (node (node (lf 11208302727) (lf 954876383787122766) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 864785694508711980) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 8560081960708442816524) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307046488) (lf 1153049060707205182) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 113809185431691) (lf 7822284257551779889168) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751733905) (lf 8265069188806141919290) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288921) (lf 8707628896098669903892) (lf 6510288921) (lf 6510288921)) (lf 3244331)) (node (node (lf 10268893319) (lf 900803493458673688) (lf 10268893319) (lf 10268893319)) (node (lf 4362592315) (lf 14161330214) (lf 4362592315) (lf 4362592315)) (node (lf 1597603) (lf 114362363281476) (lf 1597603) (lf 1597603)) (lf 3195235)) (node (node (lf 8412490009117514285188) (lf 86869472280606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 828755799051681800) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080994218402152620) (lf 8781695105466144456742) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878307491057238046))) (node (node (node (lf 92919001325703) (lf 7379382255796850196496) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218149) (lf 954857687056285740) (lf 15906218149) (lf 15906218149)) (node (lf 1008921229322158224) (lf 8781587004781436207116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248813248) (lf 140753864867950) (lf 17248813248) (lf 17248813248))) (node (node (lf 44531361898505) (lf 8855364976076177129488) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015777091763) (lf 1008911876090331200) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558296054108602394) (lf 114360215797796) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3375425)) (node (node (lf 119307280490633) (lf 1080947481506611224) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 122607895871524) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 16376512622) (lf 16443547845) (lf 16443547845)) (lf 3408249)) (node (node (lf 26940786663461) (lf 7600833269868454576168) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1153049057083326472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856913457) (lf 140749837778986) (lf 62129856913457) (lf 62129856913457)) (lf 878307491996762156))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530458210348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 7379517376979811090472) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 6124958620587021942796) (lf 15772278987) (lf 15772278987)) (node (lf 13577312604388730732592) (lf 1153049059365027882) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 92919001325701) (lf 684626316250775568) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819243179) (lf 7379535399074901999670) (lf 12819243179) (lf 12819243179)) (node (lf 1745107) (lf 140753864065036) (lf 1745107) (lf 1745107)) (lf 3187075)) (node (node (lf 44533509398537) (lf 8855446040869469945872) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091735) (lf 8855365002464456196160) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 17181212708) (lf 1826971) (lf 1826971)) (lf 3522881)) (node (node (lf 7969822186296669536392) (lf 756691603917439006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 140752455024682) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449927719) (lf 7674593222366639472676) (lf 7449927719) (lf 7449927719)) (lf 3539321))) (node (node (node (lf 1089541) (lf 927848738104918074) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 927833887450169384) (lf 128104984289445) (lf 128104984289445)) (node (lf 12322920481182758551622) (lf 104463000387596) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419117745) (lf 8707746005082144538672) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476770955) (lf 7600815242275805528080) (lf 11476770955) (lf 11476770955)) (node (lf 16040583311) (lf 954863182198439990) (lf 16040583311) (lf 16040583311)) (node (lf 729111) (lf 8781388847497343172622) (lf 729111) (lf 729111)) (lf 3326223)) (node (node (lf 936845489248256140) (lf 6715389545532692463640) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864792845495894168) (lf 1080973869785677896) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826975) (lf 130853293113386) (lf 1826975) (lf 1826975)) (lf 3359055)) (node (node (lf 1810573) (lf 8264961087021922041886) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 6493893499862860808200) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 855785095276511268) (lf 132506789159081) (lf 132506789159081)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 107215269593152) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 837764093791649836) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434569) (lf 1153012773467504652) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 140750643200068) (lf 2023543) (lf 2023543))) (node (node (lf 11610988683) (lf 7084387473004291375120) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 8855301948771138011194) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023623) (lf 93468420816916) (lf 2023623) (lf 2023623)) (lf 3178789)) (node (node (lf 10268876933) (lf 7822257240352062128152) (lf 10268876933) (lf 10268876933)) (node (lf 12550758555) (lf 1080980466855444564) (lf 12550758555) (lf 12550758555)) (node (lf 1990885) (lf 12752191550) (lf 1990885) (lf 1990885)) (lf 3490135)) (node (node (lf 417827) (lf 864777997927317534) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 828755801064947750) (lf 15772246187) (lf 15772246187)) (lf 878304192119652376))) (node (node (node (lf 7305658333200028598407) (lf 116559172272212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 900814491527741484) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901350691461298454544) (lf 1153019370537369612) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3113052) (lf 1153035866970128452) (lf 3113052) (lf 3113052))) (node (node (lf 13892722831) (lf 7600959357463881646096) (lf 13892722831) (lf 13892722831)) (node (lf 3959873587) (lf 8855446063959214129210) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 134152767832084) (lf 14564368585) (lf 14564368585)) (lf 3227955)) (node (node (lf 12282224791) (lf 900803496411463704) (lf 12282224791) (lf 12282224791)) (node (lf 4228341815) (lf 14966718512) (lf 4228341815) (lf 4228341815)) (node (lf 7047258149) (lf 127557308317776) (lf 7047258149) (lf 7047258149)) (lf 3342697)) (node (node (lf 10847144912192706764834) (lf 8265096195010743402526) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 1153018270757289992) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211023) (lf 828759099868315690) (lf 7584211023) (lf 7584211023)) (lf 1008895937332641822)))) (node (node (node (node (lf 1335429) (lf 878307492667850806) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 7379562412976084877352) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 8707502790911056789516) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192074417) (lf 828760199782613040) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 110512261243017) (lf 6862900443329807499280) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879637135) (lf 837769594302578742) (lf 11879637135) (lf 11879637135)) (node (lf 1744981) (lf 96766553096206) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 10035389090457605750792) (lf 6862900447727854010392) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642742935) (lf 954868682172563520) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 12349390886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227973)) (node (node (lf 3959676955) (lf 756691606870229022) (lf 3959676955) (lf 3959676955)) (node (lf 12953575601) (lf 16376389816) (lf 12953575601) (lf 12953575601)) (node (lf 16577781927) (lf 828755800930730020) (lf 16577781927) (lf 16577781927)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 1080971125435793466) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222793) (lf 92367030419496) (lf 101716705222793) (lf 101716705222793)) (node (lf 12322920480632667160590) (lf 16375709708) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445818464106941382832) (lf 1153051258790969392) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13624270987) (lf 7379472327789397770256) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731369614) (lf 8855364996966898057270) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 974919) (lf 7674611224670521081870) (lf 974919) (lf 974919)) (lf 3195157)) (node (node (lf 3422724115) (lf 774702703892070424) (lf 3422724115) (lf 3422724115)) (node (lf 105565532782744) (lf 113257751363660) (lf 105565532782744) (lf 105565532782744)) (node (lf 193520556802136) (lf 12349472816) (lf 193520556802136) (lf 193520556802136)) (lf 3539279)) (node (node (lf 1288063580369010710) (lf 837756397210255390) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 97926681115943859833552900) (lf 91268592222216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110232232) (lf 134152767963172) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 864780748316999696))) (node (node (node (lf 7231862348606289805445) (lf 1080973874818842696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 837764096744439852) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 8707628891700623392780) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 1071986466035187820) (lf 16577880247) (lf 16577880247))) (node (node (lf 774698310208405636) (lf 7822257235954015617040) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879653521) (lf 8265042167208377647162) (lf 11879653521) (lf 11879653521)) (node (lf 1777753) (lf 107762072190996) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 954846693886673028) (lf 7379562404179991855128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581243) (lf 140752454778892) (lf 1581243) (lf 1581243)) (node (lf 1990887) (lf 15839199340) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 1466531) (lf 8265042151815214858270) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 8707601867903835865096) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 8707655927592038826022) (lf 62129722466349) (lf 62129722466349)) (lf 927848735823216664))) (node (node (node (lf 40133852274697) (lf 123158389522528) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218155) (lf 1080958476085723180) (lf 15906218155) (lf 15906218155)) (node (lf 132506252353743) (lf 1062950676525318156) (lf 132506252353743) (lf 132506252353743)) (node (lf 25636552814) (lf 1153049061915164752) (lf 25636552814) (lf 25636552814))) (node (node (lf 13892706439) (lf 900799098364952592) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 7600959383852160712768) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564270233) (lf 91270471270436) (lf 14564270233) (lf 14564270233)) (lf 3424567)) (node (node (lf 1261056275853262868) (lf 1080947480969445400) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405471) (lf 14161576004) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906709733) (lf 17181573200) (lf 15906709733) (lf 15906709733)) (lf 3162479)) (node (node (lf 12282306727) (lf 1008893186003435550) (lf 12282306727) (lf 12282306727)) (node (lf 128107668971721) (lf 140749837500424) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175194343) (lf 1098975077510545450) (lf 16175194343) (lf 16175194343)) (lf 107212987891742)))) (node (node (node (node (lf 1335431) (lf 1008906383028650038) (lf 1335431) (lf 1335431)) (node (lf 101716705222823) (lf 8265006128515753967656) (lf 101716705222823) (lf 101716705222823)) (node (lf 59928551661581) (lf 6493920523659648335884) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 1044936280431722544) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7379454317793297612932) (lf 7600770206279531741200) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819194023) (lf 8265006136212335362102) (lf 12819194023) (lf 12819194023)) (node (lf 134704470204565) (lf 16375726094) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 114908697059469) (lf 7600770210677578252312) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 954873077803089992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 17181229094) (lf 6241820749) (lf 6241820749)) (lf 3408201)) (node (node (lf 1532059) (lf 774706002426953758) (lf 1532059) (lf 1532059)) (node (lf 12953526449) (lf 17181868255) (lf 12953526449) (lf 12953526449)) (node (lf 66528037642281) (lf 1153014974101405732) (lf 66528037642281) (lf 66528037642281)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 927848738507571264) (lf 4630683653) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 7379517379178834346028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125265038) (lf 828752500785184780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 140749837844530) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 6863008529720864587792) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 954863184614424630) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 8707800029585975410702) (lf 1777875) (lf 1777875)) (lf 3490073)) (node (node (lf 7748434236364146507923) (lf 8855211858086892765208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 1080987063388209228) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976714764496) (lf 129754184122416) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829)) (node (node (lf 999886538786652302) (lf 8855274911780210950174) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 104462731952136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960491) (lf 8707800041680603316260) (lf 7449960491) (lf 7449960491)) (lf 1008913528579162128))) (node (node (node (lf 2617368583) (lf 123158389325900) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 828759097855049740) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161192) (lf 17181868216) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9961593097067841052678) (lf 7379562399781945344016) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16174686353) (lf 1008908577555447866) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 16375775252) (lf 5973385241) (lf 5973385241)) (lf 3326247)) (node (node (lf 3691241495) (lf 8265006119719660945432) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 140752454844436) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 129755123646526) (lf 1925283) (lf 1925283)) (lf 3490145)) (node (node (lf 95119098552453) (lf 954849988058906654) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 8560036922513145774088) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057873069) (lf 140749837746214) (lf 132507057873069) (lf 132507057873069)) (lf 107212585238552))) (node (node (node (lf 79791760605869319544422404) (lf 6715299469142098378768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686285) (lf 927836089292013612) (lf 11879686285) (lf 11879686285)) (node (lf 123709085524113) (lf 1153029266142167052) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419248833) (lf 140753864818792) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 9346855575561) (lf 1080943082922934288) (lf 9346855575561) (lf 9346855575561)) (node (lf 20669825044) (lf 900825486644019264) (lf 20669825044) (lf 20669825044)) (node (lf 680011) (lf 12349374500) (lf 680011) (lf 680011)) (lf 3506491)) (node (node (lf 84122774184073) (lf 8855392002071987912728) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325111) (lf 2097363) (lf 12819325111) (lf 12819325111)) (node (lf 16443613413) (lf 17181769832) (lf 16443613413) (lf 16443613413)) (lf 3482023)) (node (node (lf 15503646887) (lf 7084324435803647606824) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 8560226073697495678984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856946281) (lf 1044936280029069354) (lf 62129856946281) (lf 62129856946281)) (lf 1008913530189774888)))) (node (node (node (node (lf 1597579) (lf 107214598504502) (lf 1597579) (lf 1597579)) (node (lf 128105521160359) (lf 7600959370658021179432) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939107644646129676) (lf 91268860657676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419347121) (lf 8560145030894435418160) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2885787659) (lf 711647914015047696) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 8265042165009354391606) (lf 16040583339) (lf 16040583339)) (node (lf 9003002017000365523092) (lf 828752500919402510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 114910844559501) (lf 711652312061558808) (lf 114910844559501) (lf 114910844559501)) (node (lf 106115288719529) (lf 8265069196502723313736) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 107763548586026) (lf 1843421) (lf 1843421)) (lf 3375437)) (node (node (lf 1269909) (lf 8855211861385427648542) (lf 1269909) (lf 1269909)) (node (lf 565315) (lf 828739306377019400) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 8707655926492527198244) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 1008913531800387648) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8855256905078282829868) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1098968478427414540) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443654356) (lf 134153170780222) (lf 16443654356) (lf 16443654356))) (node (node (lf 9887797105876965343236) (lf 7822239221555506102288) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672337) (lf 864793388137316410) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777815) (lf 1099008060980822030) (lf 1777815) (lf 1777815)) (lf 3440927)) (node (node (lf 5704458261) (lf 8855256894083166552088) (lf 5704458261) (lf 5704458261)) (node (lf 16845889723) (lf 8855446074954330406990) (lf 16845889723) (lf 16845889723)) (node (lf 876647) (lf 12349489202) (lf 876647) (lf 876647)) (lf 3359063)) (node (node (lf 8191210140077751713934) (lf 7600923336363444011038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 129751499767816) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 1099008062457217060) (lf 15906726059) (lf 15906726059)) (lf 878288798956634136))) (node (node (node (lf 13355786375) (lf 1008919579315667022) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 900814488574951468) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 8707655913298387664908) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315707) (lf 1099008064202047550) (lf 16846315707) (lf 16846315707))) (node (node (lf 87420906365063) (lf 8265006115321614434320) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607913) (lf 927843785873408058) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901705) (lf 828759098391920660) (lf 8120901705) (lf 8120901705)) (lf 3309867)) (node (node (lf 12282175639) (lf 7600959361861928157208) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 14966636582) (lf 35738356211743) (lf 35738356211743)) (node (lf 8929278100447367282850) (lf 127556503011396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309923)) (node (node (lf 1026913085091496068) (lf 7822347315643144585246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 1153014972222357512) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957302050988) (lf 1153049059096592422) (lf 131957302050988) (lf 131957302050988)) (lf 900827138461597726))) (node (node (node (lf 110511187370119) (lf 684626313297985552) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 8855446056262632734764) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823360086160) (lf 1153035863212032012) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141303352131776)) (node (node (lf 44533509398543) (lf 927820696129224720) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107957927) (lf 1080969471202000960) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 127554355527716) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 119309428007049) (lf 6346436652957855711262) (lf 119309428007049) (lf 119309428007049)) (node (lf 864796144299327646) (lf 134154579902500) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443547813) (lf 17181818990) (lf 16443547813) (lf 16443547813)) (lf 3424633)) (node (node (lf 22542605918217) (lf 7822194198753371848744) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 1153051256106614792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722695761) (lf 8707746001783609655338) (lf 62129722695761) (lf 62129722695761)) (lf 107213927055404))))) (node (node (node (node (node (lf 1106053) (lf 1080971124496269356) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 8264961092519480180776) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197963) (lf 6272532573176966791180) (lf 13893197963) (lf 13893197963)) (node (lf 132507192107241) (lf 1099008062859870250) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 92919001391241) (lf 6198817656675055681552) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879669903) (lf 7822257256844736544822) (lf 11879669903) (lf 11879669903)) (node (lf 1728707) (lf 81373390077966) (lf 1728707) (lf 1728707)) (lf 3195139)) (node (node (lf 10035244958226898321416) (lf 1008885489422041104) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802505339063) (lf 927847084408291392) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 93469628776486) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 972878684850667656) (lf 7822176178857304195102) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223028272) (lf 122607895969840) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 8560036937906308562980) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 872488965) (lf 954870335869190202) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 954855485617045544) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322785372643846045710) (lf 107761535320076) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9445818464107210014896) (lf 1153029268558086192) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13624254603) (lf 7822176171160722800656) (lf 13624254603) (lf 13624254603)) (node (lf 855780697633505422) (lf 1008906378532192310) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 680007) (lf 7674593210272011567118) (lf 680007) (lf 680007)) (lf 3457297)) (node (node (lf 936845489248256136) (lf 6862963498122637312024) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105565532897448) (lf 954876376337989708) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 16375955498) (lf 1843297) (lf 1843297)) (lf 3408207)) (node (node (lf 120956615032972) (lf 8855256897381701435422) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412161093) (lf 81372987424776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110461640) (lf 936849888569327652) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 878288798419763216))) (node (node (node (lf 11074183301) (lf 109964249628744) (lf 11074183301) (lf 11074183301)) (node (lf 12550774955) (lf 7822257251347178405932) (lf 12550774955) (lf 12550774955)) (node (lf 44535523123217) (lf 6494019602851450667020) (lf 44535523123217) (lf 44535523123217)) (node (lf 991351) (lf 1062977067757174888) (lf 991351) (lf 991351))) (node (node (lf 9731940485) (lf 7379535378184181071888) (lf 9731940485) (lf 9731940485)) (node (lf 11879686313) (lf 864793391090106426) (lf 11879686313) (lf 11879686313)) (node (lf 1630359) (lf 96766955749396) (lf 1630359) (lf 1630359)) (lf 3195173)) (node (node (lf 14295441557) (lf 8264979098121896673304) (lf 14295441557) (lf 14295441557)) (node (lf 16845856939) (lf 1080987063925211232) (lf 16845856939) (lf 16845856939)) (node (lf 1876163) (lf 13154844740) (lf 1876163) (lf 1876163)) (lf 3359067)) (node (node (lf 1351843) (lf 900806791993557022) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 6493992579054663139336) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1153014974235623462) (lf 1941613) (lf 1941613)) (lf 864780748853870616))) (node (node (node (lf 1122313) (lf 116561319755860) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 927836086473424940) (lf 11879686315) (lf 11879686315)) (node (lf 123709085573321) (lf 855785093665898508) (lf 123709085573321) (lf 123709085573321)) (node (lf 25502253148) (lf 1099008064604700740) (lf 25502253148) (lf 25502253148))) (node (node (lf 10671480971) (lf 7822320286348798918672) (lf 10671480971) (lf 10671480971)) (node (lf 92487031319406406267060242) (lf 1008908579166224442) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14564368537) (lf 140749837598740) (lf 14564368537) (lf 14564368537)) (lf 3424565)) (node (node (lf 12282159239) (lf 927825091357147160) (lf 12282159239) (lf 12282159239)) (node (lf 4228341791) (lf 14161428530) (lf 4228341791) (lf 4228341791)) (node (lf 7315693637) (lf 129756331606096) (lf 7315693637) (lf 7315693637)) (lf 3178861)) (node (node (lf 10847144904496058220550) (lf 8855392005370522796062) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 855785093397463048) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503521126143666995278) (lf 7010555475006696325162) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1008913529518686238)))) (node (node (node (node (lf 1597573) (lf 107214598144054) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 864783492532666408) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 8781289767206029213708) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363537) (lf 8707664940288851722288) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6198790635083801870468) (lf 7084261372214724771856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468647) (lf 7379562420672666271798) (lf 16040468647) (lf 16040468647)) (node (lf 12544200349672429731908) (lf 114358739402766) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3547567)) (node (node (lf 10035389090457605734408) (lf 7084261376612771282968) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505322663) (lf 8855446067257749012544) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 107763280150566) (lf 6510321749) (lf 6510321749)) (lf 3293509)) (node (node (lf 1302683) (lf 6715389548831227346974) (lf 1302683) (lf 1302683)) (node (lf 17248559295) (lf 17181597880) (lf 17248559295) (lf 17248559295)) (node (lf 15503777959) (lf 7674611236765148987428) (lf 15503777959) (lf 15503777959)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 107214866939962) (lf 2483134469) (lf 2483134469)) (node (lf 128105521225897) (lf 927833890268758056) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125297862) (lf 17181016076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 140753864359984) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 774698305845559312) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731336846) (lf 927841586850152502) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 581655) (lf 8560054940210190172174) (lf 581655) (lf 581655)) (lf 3375385)) (node (node (lf 12013707411) (lf 7600833261072361553944) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1008922871206674508) (lf 1531963) (lf 1531963)) (node (lf 193520556802128) (lf 104465416306736) (lf 193520556802128) (lf 193520556802128)) (lf 3178833)) (node (node (lf 1288063580369010702) (lf 7600896314765679738910) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 117111478853765) (lf 93467615510536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992018976014504) (lf 140749837729828) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 878307490117713936))) (node (node (node (lf 1105927) (lf 109964249989192) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 7379562415175108132908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 1098971776962347020) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 134156257788012) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 8264979093723850162192) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 900822188109135930) (lf 16174686377) (lf 16174686377)) (node (lf 6510288981) (lf 114359142055956) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 1237015) (lf 864774696439644184) (lf 1237015) (lf 1237015)) (node (lf 1532077) (lf 14161182740) (lf 1532077) (lf 1532077)) (node (lf 1892547) (lf 1999032) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 1351717) (lf 8855337962174994251806) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 8781388844198808289288) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693645) (lf 1153018272770555942) (lf 7315693645) (lf 7315693645)) (lf 1008913529116033048))) (node (node (node (lf 40134926016521) (lf 131954482544752) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125901) (lf 94566053675052) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573265) (lf 134152767766540) (lf 123709085573265) (lf 123709085573265)) (node (lf 25636552766) (lf 1153051260938453072) (lf 25636552766) (lf 25636552766))) (node (node (lf 13892837519) (lf 927820693310636048) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376418857106) (lf 7822320312737077985344) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008925627771322520) (lf 93469494558756) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3506487)) (node (node (lf 10330573011789929414664) (lf 83570937397272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575607) (lf 15839420524) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 129757942218856) (lf 16443580645) (lf 16443580645)) (lf 3342703)) (node (node (lf 15503532199) (lf 1080950780041494558) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013001) (lf 1153025967338799112) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175194319) (lf 1153018273038991402) (lf 16175194319) (lf 16175194319)) (lf 774711505823563816)))) (node (node (node (node (lf 1597575) (lf 1008913531129298998) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 8855301938875533361192) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947140) (lf 8707529812508821061644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057856721) (lf 1062950678941237296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7379454317793767399558) (lf 7822131135164449013776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11476983951) (lf 8855301946572114755638) (lf 11476983951) (lf 11476983951)) (node (lf 9003002018649834406084) (lf 17181032462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 114908697059465) (lf 7822131139562495524888) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076626847213796245654) (lf 1008916274136842312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761941) (lf 96768432144426) (lf 761941) (lf 761941)) (lf 3424585)) (node (node (lf 10671579283) (lf 7600833264370896437278) (lf 10671579283) (lf 10671579283)) (node (lf 17248559289) (lf 76974940848136) (lf 17248559289) (lf 17248559289)) (node (lf 62129453998121) (lf 828759099465662500) (lf 62129453998121) (lf 62129453998121)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 954868685058244672) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 819749695282135084) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092016033906830) (lf 7674584201973245181964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1153025970157371442) (lf 16846315699) (lf 16846315699))) (node (node (lf 42332338626571) (lf 7084369458605781860368) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941055115281) (lf 8855446061760190873654) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827033) (lf 8781587005880947834894) (lf 1827033) (lf 1827033)) (lf 3522841)) (node (node (lf 1220629) (lf 774702706844860440) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 123153356161100) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564942040) (lf 130853695766576) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424597)) (node (node (lf 999903581552459926) (lf 837756400163045406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 107761266884616) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 8707908128071660404772) (lf 16040960235) (lf 16040960235)) (lf 1080971122617221136))) (node (node (node (lf 9597689991) (lf 131954482479180) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 8265006130714777223212) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395921) (lf 7010555458514021908492) (lf 53331750395921) (lf 53331750395921)) (node (lf 206716307161176) (lf 8707800055974254477374) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87420906365067) (lf 864770298393133072) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030833321) (lf 1080966172667117626) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288969) (lf 17181081620) (lf 6510288969) (lf 6510288969)) (lf 3162411)) (node (node (lf 10268893331) (lf 8855301930079440338968) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244535) (lf 14161313828) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990851) (lf 16376119358) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 774711505958748292) (lf 1008893184392658974) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877768) (lf 8781397851398063046664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057823917) (lf 1153029267886997542) (lf 132507057823917) (lf 132507057823917)) (lf 819744752982736926))) (node (node (node (lf 84122371432583) (lf 6862873421732043227152) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906250925) (lf 8265096202707324796972) (lf 15906250925) (lf 15906250925)) (node (lf 132505178546321) (lf 8560226075896518934540) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248944352) (lf 1153052362329145452) (lf 17248944352) (lf 17248944352))) (node (node (lf 26939175854093) (lf 79172890886160) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 927847081589702720) (lf 1499191) (lf 1499191)) (node (lf 679963) (lf 104464611000356) (lf 679963) (lf 679963)) (lf 3522875)) (node (node (lf 101715094462601) (lf 954846691940007960) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911309471) (lf 2097375) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 16376496236) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 8486322021408760414342) (lf 7379472340983537303592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7969930299079227113608) (lf 1153035862943596552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856946257) (lf 1062950678538584106) (lf 62129856946257) (lf 62129856946257)) (lf 107213658980392)))) (node (node (node (node (lf 1335443) (lf 878307492936286266) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 7822320299542938452008) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 93467883945996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419314385) (lf 1098982774494707760) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885804043) (lf 6346436645261274316816) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 8855337975369133785142) (lf 16040419471) (lf 16040419471)) (node (lf 729171) (lf 7674584203072756809742) (lf 729171) (lf 729171)) (lf 3326221)) (node (node (lf 792713258540826760) (lf 6346436649659320827928) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106115288719513) (lf 927851482454802504) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810645) (lf 114360618450986) (lf 1810645) (lf 1810645)) (lf 3391821)) (node (node (lf 1269901) (lf 774706005379743774) (lf 1269901) (lf 1269901)) (node (lf 1614019) (lf 8707493781512778776584) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 1098975077107892260) (lf 132506789404841) (lf 132506789404841)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 1080969474624847936) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380184383522) (lf 819749698234925100) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 62127843434573) (lf 1153011673955860492) (lf 62127843434573) (lf 62127843434573)) (node (lf 134706416615636) (lf 140750240546878) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9887797121270128132100) (lf 8264961079325340647440) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416572945) (lf 7600923351756606799930) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023635) (lf 140753864081422) (lf 2023635) (lf 2023635)) (lf 3473695)) (node (node (lf 10182981044251920580612) (lf 819738703118647320) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824107) (lf 1008919574282502222) (lf 12550824107) (lf 12550824107)) (node (lf 106994141370981130044981282) (lf 127555295051826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215)) (node (node (lf 303139) (lf 7822284265248361283614) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 130851011411976) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 1153051257985663012) (lf 16040943819) (lf 16040943819)) (lf 774708756306296856))) (node (node (node (lf 10134610055) (lf 113262784872526) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 1098975075497279500) (lf 62127843385361) (lf 62127843385361)) (node (lf 138004951548090) (lf 1153051259730493502) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 113809185431687) (lf 8855301925681393827856) (lf 113809185431687) (lf 113809185431687)) (node (lf 132503030800529) (lf 8265096210403906191418) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973286937) (lf 8707655917696434176020) (lf 5973286937) (lf 5973286937)) (lf 3326251)) (node (node (lf 10671546515) (lf 7822320290746845429784) (lf 10671546515) (lf 10671546515)) (node (lf 4362592311) (lf 14161362986) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 129755526299716) (lf 1876069) (lf 1876069)) (lf 3178857)) (node (node (lf 1026915284114751620) (lf 8265069173412979130398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 7010555456314998652936) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 1153051258119880742) (lf 130307833233580) (lf 130307833233580)) (lf 107212987531294))) (node (node (node (lf 84122371432581) (lf 7600743184681767469072) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218125) (lf 1008900882584829996) (lf 15906218125) (lf 15906218125)) (node (lf 1080987069898670224) (lf 1153049057351761932) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 141303352131776)) (node (node (lf 26939175837705) (lf 8265096187314162008080) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957911) (lf 105561169952832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 129753378816036) (lf 1810635) (lf 1810635)) (lf 3440961)) (node (node (lf 828746454143238280) (lf 6862945487022662680606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 134155385208868) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 2097396) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 57727112241189) (lf 8264916056523206393896) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 140753864032264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722695729) (lf 1153029268155433002) (lf 62129722695729) (lf 62129722695729)) (lf 954857689941966892))))))
set_option maxRecDepth 524288 in
private def p22831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43a7d5ca03026e051c7d54fc58eaa14847c582f88eab27d450189ff09b2144c296874d0eaa1e6c3ab87990e063f144be8fcb86c20e0a7e2c2f902ca14947e28e869f93191c1ad8f4c9f8f3d7c0d649f794063ae423c89f70b5a28044fc85dd0b2617246b74f1d9e3a0e127e2ca0306aa3f0e323866e9f83147428f89ff13fa280c7dfce8909b23ef63aa87570f063eee32386569ed7140427e8f6a9f7302247564fb78a4219d47cb4fb589261cd439d878f0eae1dec3ce87950ca619b42fa86609f433abc0d34ef79d521dea03bc07f00ee008a4f8c525031e06d42d780d7022e3d040c047ef8c8e3cc217cca030fde27c43248fa1069a27cc1728fb313fe3bdc4be815506c6063417c4ef79f4a0cac6a78ef71a793ece26c8f278a263c9a76fc4851dbd3ec60b68f171d153ebe26c85130a5a1d543ab87830dd7192432b42f985f20cd437586f38f1e1bca7d6c483074e123a7d5c9fd1f53120c269851709251ba63cd86e89f4f1cd43c7877b0cad3e9628e852502b213ac743838f0a6d3e8e7ac87788e7b1e6c39e84b29ee30d7478f8f709dbb121476e4f338a1e3cca7d0c9f11e9627d27cfc67b1aa11c1638387049f3b1e84395c7750e553e6e03681709f3319247474f5b8cde3d6c2964f9788f214e27cac0ff1a753e4e26e85930cb13e462908f8a9ecb0d9c0c68f649f1f063c1b84f8d88ba01b45dc4f8b82ca0dec7434f8980da2ec27c3c0e700453a4623884349ab70e9c6ad436d8a4a0db47484f859e9e05443ac81ad0d871c1c36146ed85f21dfc3764f838ea21ace3bf86b29f03147424d4f67870606347b386fa9ea30b0c0688f509eff052c07380eb0286008a7becf1f03593dee3c7878d0ccd3d2e1af8f4b1ead3c7678e87989ef31bec1c04f778a4a0de47484f758a4a3dce1bc8f1a9d33054c1b184db031a3a640d64f5f8d823d7c1c2449b890a126a7b8c1551e71125e24284969edf1d5c3aa4f6d825e0ba274cce9902d902660a88f38812f025c003809886e314941b88f6b82ca06da7b4c52d0e9a3d9e3cd8f658d721e6479545af82c616ba0ccc19901ae06d2796c4d509063cb27b1c3831ec31d547afc7570e053d767aa8f5b8e9a3d663cd87989eaf192c1af866e9eab192c1b4866e9ea70ddc0b28e909ea327ec2368a009e9f136c2964f4d8cde3d2e3cc879b1e931bec1c14f4786c2144c3328f310f1a128c3c7874f0a593d160c6815505ca0d8c19a86f30f1e1aec0d64f438c960d7c7984f41828a05040114f3f87760ff279ec78f0f193cee26a84830a2e04f47964f3986b206340d64f378e761d5c3ca86648e2b1cd43c787149e6b19947538e888e6f1dfc39b4f338906133c2498eab1d113cc6332866f1e5f1e343c7879c9e5b124c0b686b18e6a1e3c3584f2b9d4206b2794c15903053c9e332852d1d4f3a9c3c64f258eae1b02791c6571e431d543ab87829e3f0e0c35c8f1d8f361bea78dc1591d21178629085e083a700dc0e94f1989ca147c24c458d8b1e163426540638392163c0314f178f063c563ab86b49e2715bc2d44eb38ae23acc2d54f1183960294135824e9e1f06fc198825b1de109be2de80a504de093a786c5750bbd02be057850c8c3315442ed42198c3215b42c582190b513c2e2bd863a9e1316d404f82409e0f0e7420a83ac9e0b073431a82ec8e1f1d2c3874f038d9a1b12780c5750c753bfe2c3855c9dfb0ef40114efb8ade3bb277cc4e50995018e03181f6892b012424a4ef78c6a0baa77ac3c31dc939fe30485da8d071a0c00246878d0e0012372c5fb0b351ade0e38e7e8d1f05c434786b68db71b943bb86da83bb071c2b981dc9de7071c0ee43b7873e0eda3b5c0630995075e0e3804304f2075a3b3c5b30d0b070c34246d78afa07660e381d88d0b027420a85d30ece1a1436b82408d1b1a343b546cd8f0e1b32368c1c7009615fc0ee468b8d161b42778c5b3047d16e62dc85bb0a193bbe0d1850c8dc31b343c386e09ddb18d431d46d98f121b62775c57d1dd3071c77441df838e077a774c04303bd3b9e77086989dcb0e7c025857f076907960e081e49dc7071c2b981d89dc31e1c36b469d8e961a7276fc4e51dbb147c24d4edb8d361c363bb870c9db318d41774ed7813a097405f4ed5838e075a769c1c7009615fc0ed46c98eee1b22768c5c50162093a767c699017d178628d84e30a6917762ee85430bc13b360e1805503cd3b2e3cd86b89d9315c42d34ec78c6a18fa762c0530b06079a761c4b7096a064c058850c9d8315bc31c4ebf8efa1dfc37f4ebd85b203240924ebb8f021c663ba87189d73148427484750a6916be06e8eb68b5b16bc2a085ac9797080c0fd8bca9d6f063c0da4eb58a463a72759c3eb07ba132a1ffc19900450fe61ff84b907f112561cf84950af60eda758c1c70afe077a757c1910326008a756c4ed030d3aae3a78ea98f1e1cd2753c78f0e9d106620184189d4b33e41108d309d47306c1108c209d4312c43374e9f8a42119c74ec3bb08693a6e0b88e998d721e6c3574e97831a06bc0c4c66f0d821d5c3d1417f831212f40bf4345868a02bc1274e958b0216d42f34e938ade169a748c19b036d3a3e17282f89d1b02341fd4e8b89c2195a744c4cf0a1e14b2743c18f036d3a160aa81ac8a53136c29440a381463a0e053850c9d0315542a18e7f808e077a73ec1bf03a5) (q (ReplayFast.packedGroup 6 0x1ca48015041a07a3c5c80a503f807203340088090a0670e9c819503d82a605c2519cf59146540ee32386c0a0730ee42134a41807e0eca519c37b06f228cc7e28a40a06f15d42ed50358a3a3ae23c3c1670f0d40ce2878e891d573aac24747218e421ce27eecfdd1d6d12462488ea90e9e14aa749c56f1d2640c62a6863a9f4314747d04ffd9ffa2942817c15f00453ff652c85dd0d023ff2816c5c90c0540ae28f90298932126c77bc57b0769190e77b848e8c7b190c2a2863ca04f147429a502586c606221e2c64909aa120c28b90150ef21dec39e8ea9078a123a811c5651cf94086287852b1d56124a7efc15f02693f760678426878f0f1c39e4f3583da0aba783c74b1e0d3ac60258eb09e0f164c32d4ef18e2e1d2c2c98ec587a612b432c4e9788061092748c04907692f2e070879893ff17942124005800a1a6a3cdc43114a51e3e01d803f09311e2602e84ca8f0f0584011471d8e4a1c723bfc5131fb91df62898f348eef13b47ef4775831a27fa3b3c25d0ecd1dbe0218eb08edb0d9c74b47698a463a420e9c56b03a51d962b38f068ebb08045e54757840a3b12383c1c31de1078e0e081e285cf071417341e78382079a0f5c1c103d509060e182408487070c121423f838608fa122c1c304890ea61ce83a887570e741d543ad873a0eb2247c483091d1bde38386f68e7f1d5c39f46a98eae1aa238dc7570e3500163bb80048e8b1e243a246878f121a1a385c7890e151ab63c486ac8d8f1e24363475b8f121da2390c7750e411d063bf87408e971dfc3be46e78efe1b9a3a1c78f0e851c7e3c7871e89f71e6c27d46f18f361bc237cc6f90edd1d2637c87648e231be438846a38e961a8a34ac74b0d291a0e3c386828e8f1e1c3b646a18f0e1a8229fc75d0a7d1d163ad853e89f71d1c27d47438e9213ea259c74309651d063a084b28e7f1d1425946898e7e12ca002c689000925f60c6897ca03f160c0f4c1c103d140762b7863aa037006417742ff8c6a04c417f82eca033063c80bc159036d40563248e8a9fa713b47e94fd188d23f427b6c1cd1ed93c662428f189e13070c78445af8a4a16ba75bc5251d6d3b660e68ed887630e7c1d8434583960d1209ac48b0269076e0e381da83ef07240fb45398a4214e229bc5210a6d14d629085348a671484299449d890a127224cc485093110261d1840887670e7c1d943b5873e0ed2218c523086114ee290853a87830e841e0424f8396093a219c523086510be291842e886b148c21a44378a4610da177c1cd05dd0bb60e682ec85d3073417442eb839a0baa0ddc525037506d629281b4836f14940db479986ee1e62137c1cb04dd3b460e58ed0a027031c061815780463d040ab8180a02314747cb500f8a3a148427484730a6927ee32389faa01b063c805c16506f606f629281bc9f1714947c54e878a4a3a1a804c5dd0b923532803c5250b5e030c088802302be3ada802c4550b9239ba801c1ab200313e42134fff877611ac1fe4ffd8b9235e27fdc01302993fe67d883d48d1f1a3c3ac4ff781c23fd60cd8379037314940dc4ff39f46195a7f8c039011d3fbe2a685a89fdb04f47964feb8a3e031c0a581a69fd3030c0114fe78a460eec26541998a4a06627f2c3a507ed3f8e3ca87238eae1c8a7f0c73b0f291ad635a87570f06196a06ec0d701ba008a7efc4770112060426383fc9fbb13643c649ff82a227fa78dc5211e351e363c686649fb71dec32941ad82a206b275fcebf07013f6635981708e2f1dfc38b4fd79f0605aa7eac4a31e993f4e0ac808903013f462f78e9c9f9f03840934fcd8cb21de417cc79b05f13f161b28fc18c9619ba7b4cf69094a128c0c44f978a423e5a7dac6490cb13ec639287129d3b14940778e9c8923120c2484fab87720f5a500c3610c8e05442708a0105f13dce0a8816c9ecb01ac0b84f5b86d23a127a9c6450c92132c0ae8a3297af05fc0c0815d064d1cee3ab873a8d571c1c3554bcf97f22f3c0ff8bd68e4b1e6c39248ad80d601bc4954173915a01c4439416b82e612940b54f518a423dca78fc6b30dfd35563ac8a038e0a0e223b9c7750ee528063cd86fb0ef21abc1c38659041a05c24ffc64712f91e3632b831386261e3239ac35902a21cd24fec38313ef19944f9cf3d0df925f61b38188913f13847d847998a4a05940cd81bc8d83144c7ad42f98f3219ba087c89f021e0d344f98a0305f23e3c4be818d13ee191c1b38f650cde35643cd87a30cea0e643bc878b0eae280469786630d8217fc0d684a50ca527e628b89f893f73c5c32b43138f1e1dea188c31109920c4a4fcc6470906134c7da49f794063ecc4ff49f58e9e247e3c7878d0cc906260c481ac8eab051c3aa489f821e0dbc17c475582ba139c0c144938906124a35cc5251ea5043e4fa8fc512fa043c48f81510d7227cc1ac87359e3e3ce235ccfc512fa043c48f81510eaa1ae42718f3b13f91ae64fa8fc512fa0d847e087550a4214d44fb889f13ea3f144be810f123e054417c8f490f361ae40d880d113f60dd423689f90bba28042e48d54821f3f144be89f51406043c4f9835907061bec37f879b0efe1ae43be8f390e031294353c4b10cad043e4fa8fc512fa3f2c7e087550a4213ac29a89f7113e065421c82f902ba3f144be89f50dfa1c043c787750e6a1a9c7d581a7030202d403381091ea2) (ReplayFast.packedGroup 6 0x1262877c6571f4619b2876c407004516ee2dd8408a1d70104022849881bb436c06e83ffa1b606ec0dc816307fd43a628f8e8721b6063c25e81630372069c24c80a1008a008a040c1930322020403c802284fb010c13e50e788fe35b2803c125024e031c80346cb8b3a1d2436550bb811642ea872c3551fe5438e32586c09fd3031c7f450e185ca26da86fc47702513f7e0cb8fdea1bb195c334c3130cd1251e1a68946a1b7057c74350d98b3a01cc34a87629f33100c21446ef9f321bbc742502f82c640ba4ffc45108060ee44ff50d781c206e286ac4d309ba257a869c4e908e614ea868c0ef03713e9e7d3848e9f3305547cc50cfa196195a866cfb5219741143bc50b78c9242da377cf250ddd296e52d81b2a19314643c650c78c7a43161cb8d7e9e5b04f40a885171e59430e31e8d7ea183145c79bcf370925428632490a0a17f1b2434d50bd8ba2199a85dc5a508ee0fe285cc4bd0a6d42de1b28ff29ff7001c7fd50b5808e42ce2be81de92e7136426984e112e50fb628a849287c30fb41f084ca8b1316242c384ca9fe33fc4295427d8af209f40ef50b182a605b2097c12f029941a628a90689fe73fcc33750af9ede14aa790c6571e4214aa856c4f3031142ae28b8519166542a628e8536a14f0e5c29b50a589aa428e28b8f3720a14286269851720d141f61d38d60a0cf13a429b50659f463f12371cfc50c960d9437150619f8a0d940a982e50c961b8a82bc1530ddb19247e2836505ca1b8e376879e8db31b643714c0198022e8c07f8c8ca04b11842974ead811a0c840ae8eac875f0ebc0a58f189ffb1a342e94ff185f21d327b4c00901213ae6077843694b741242154a5980b63fc252ac3a30a19294e3238f230a592946287852a949f06341b38f688e1f07b411b453f8a7e1c3c1d44a3381a241f42144991831a419a494c64902a617a220fc7110d9501ee494841f028e24a403d841f0a3613ac24c849b0af61214290906520ae3ae41d787fb819a427405147f98782132a38ec1552049107e494841f1322056452a8a510a2a01ec27587f90ff614740c78eb70a6a27c438e813714b624a420f8991203228cc399471d8302069c01c9054883f294452a841f026e1454494807b09d6147429a871d14a6119c2368a4f14b213442e48cbda0c2124a38ec5150e3a296e24984d314b522ae83d87218f16198238ec403125201ec275851d0a6a10e4399872520c2172452c847908e622ac527842181a240e220fca5514a21454494807b09d6147482b8535016a107c25084d1149e119c38e8a52883f24a403d84eb0a3a14d421c9057016a295452885150842294c233846d149e29641d385c9091e1c8420f4421925201ec275851d0a6a10e482b80b514aa06a452884210c7a3ff41d38a4f1d7211cc4558a590bba03442e48cbd0142033400380f09ffb145420c8721091d1c76201843900f63ae423988ab14b203442e484270e3a106a7a9c7230f451e6e3a586588def0cd437b879680f724a47a98a570f363ff44948f530ff21fec03d509f9ede14b203dc08d0b4a139c0a3851f1e32126c03d8777030215ec1d78eaf098641b484ec6330c751e6e3cd8f531252295e273814714ad426e5bb84caa057051c273902a94af147c24d84990af641923cdcf531252147c27381470932295c28987f90ff60ebc528909b02fe060c847806700fa0fa41ef815911563abc4c88457034e19943cd86ab0f2d426e7a9892909ce051c528851f09320ebc52b87f90ff6426c044807d07d20f7c0bb88ab1d5e115c0d380cd014e02840da84311322294c0688c8ea1373d4c49484e7028e2f5a84cc74b0cad425e0ae8186a12b0eec217407b80f6056c0c050938b921982848cf6f0a5d423e044817ea11b100c27d508b808a0eca844c0d1035d421e1dc8e968923143c267844f074e1242842c0e701d6008a841c5991f693d4e7a98a4f14ae295428784cf14a23aae22783a71d5614aa3b4c5ef0ed141d6043817ea0e705640cc85af1e8141660ac8eb68f3722ac05a80cd0212029c050879a9ea724a452b8f53011222ac52a850f099e294422b9058a0e31cac3a9479b81a21e6a7a9ca550a1e133c5288f5320e23aa43bd8a5b125213b4267907308ae10f432d88ab14a616447ff4f53925213b47a9843920e93d4e28784cf14b624a427681810982130c2638f5307ee195c1d286429d0b0d8c0c68e84a10303340d3415782b6055a83fc5e5085610a4257907d89f206aa83dcf590e4a41e62f290778cda12b42155075a0e6296a7ccc3631f3127c60ac89f0a0e7143c26789290a5640843a881370e96060426084c3098e3d4c32b5071826e124a837c05b046d41b62428499034e0114823506b8e561e8433950699f4e124a833c3670359419682b849920c701141da50619fc2198239fc1530c961cfc3d1866ca0bf17bc21749299252417c2708a5a884b10947ce866ca0bf296c528905d8a32416e323878ca0b314ac3a8874b1f76296a82bc1a7032a0d4a82ac0a10199414e0b2837b036d414628b813d0925413e1978352a04b0634812504d80ae0242358c6470d61412e3cf81530e81412639586be8d4f1a9c0b646b18bca19b20b5c6b102d5411e05180cca08b3d647aa45e9827a227a202c55d080a17a421750438c8e19b20dec19b0379400e01d80908e2b1c5424746bd8d7a))) (q (ReplayFast.packedGroup 6 0xd9c7ac8fc2a37313647dd51b78a32136452951b58a321992205c40b0cc146ce79e91b18a3242f28d7cee5093923ae22788eaa35b124c5704f8389ce46021dec3bd07f93dce7b98f831e9d46ae0a3902b0f1e06028d4c3130ca925f60a8897ca34341a425891a09e7f13a42338f3ea34f100c06881ab2092109a8ced09313e60e228cdc647233a3d648cd51a585760e228d1c3611e993f1e0c683591f8d468628a8feca33f050c0a58022a33b13843bc865685f3191c1b0838705f21bea8cdc3611f8546661ad8f1d22dd19a63348652a32f100c1dc917aa2e711b42f78535097210d272dc24f0a86077a712c3a1090e132a321c4d30c85055e25e81569bfb3914728841518e1364e6c98dfd04c2094c7034dfd9c56096c6f64de99bd2098c12a8dfc9bd3389412e8de897df2fbc72d820b1b61101e0c98407016545a632391729827305c6098261182912fe25f848905de0c5a1fdc08922d20fea1fec3fd07ee15c41db51958a3e139c8c1519389da06040c1808d064d46462698656a31f116422a843f11f10cd63ce86f3066914de29b853508e619e28c6c4830a2a1d0a38ac71507a5195632a84a30cb5462e2f790949f3b191c28c8f308ce717943398f9d1f31190e321865aa313063427d5187978e46040a48ef6a30b05740438321030d1f662698cbc8faf1f5c3ec802280fb056c03e8180a3072f1c0a391810af6069c87583b4a2e713748b95181828e3b728bcc35b22f142e60dc81bb0a0242e28bfc64706c23cc28becf3d22cd45ee32385e5084945e632385151e6145de27484670a6945d62e485d1133945ce28c83a71f4d41a6270813d20d144d60dd81b9097a140429a4ebba2ba0e9432d8ebb07a544862378535097212f4218850b0369424e28c90929ecb13847b2504189c24102819c4d7206544761af9134a1c3095488e50d5840e44823bbc4b90eed3ed62708fb4a07b138481e4a59842e2962828c03d21c1135627090d483a7135482841bf837e074a3b2c0310ec945c60ac836ca2bb138c8ae516f86b63f0a88bc31f02ba445a8b6c5e50ce13d7e7af81aea1db10d421983bf21d93be62428ef8a2d705640c3819900ed40861cf85570a8e147c81050d7831e435a88dc18f2235022e1cf83a10a9e151c272808aa2d3153c2a385ab178a16a28b3c5190cc1201e8b385c90ba2201a8b3c8570b961ff27a9c43f1ea52f1e28f8bc6a2cb138c28d84969b130e8c1d0846f01ca10c25f0c39f0742153c2a384e908ea022e1fa83f7011616a25e7cbe1179e08141058d88a2170e7c2ab854709ce408631d84969bb7197c2864d8789a21374433486393ea443a248c4d910c6215c8108491087245844264bf98c8e3fc25f0cbf91bb607f46dc4bd5a21621a25e2c47722c11d765e28be10eba361c1038bd487f70e7c1d084ed07f53cae1b38f2aa2c742246fb82611bc94226129825b1c2d3a36276839f07421694746485186ce4222424c851087a113c424485190a2110c4234bc789ce2f1a8b0c39f0742022427683f68b4313b42d04dcb98aa31b412b8c489b3711dc0474be1978a2f846cd81fd1b95454e11291528933147c24c515f90660e9c41c40db81b6101c2184cbd8a2e32f2816c4592059457628d8498a2b70af42e58602a2b31474891515789b24082832c4e120ca3ed22f6c45315e117ae2f685eb0ab945560f683168eaf07043ab4a59823229625b2cb5916ca094c5b051538ae6010c0ed4b7196b22dc41308b64a2a32e1412c8b4ca29f2e1c1318b8a8d970f0c365514d8412097c087514b9e06078a0d6c18d035945262b9822b007a076a89ec21f2279451e1b0914586b626b236cc2550db1450e2c581f6a283016c02b82aaa27f26fc1d389b895070d9c54147678ace1d9a89ec58b00b607da89dc5b3048144e62d885d2a26f108c74a49a186c20d7c1ad89a0a17f42fc05d513586d20d944d551338b6644720f4c05303d116d62da8240a26301542c281e6a25f02840784a518a5e14c427884a1084d133e2678a50a25b3d64338512b83ce44a62ce91278e921b52892c05701e1448e2758536817b00c41d48edb0179448612980291cf91b2e2c086ca8db3027436c46cb8aca1b2c88fc02f1cf91b662da82c50db2090234bc0730e221a5a88ec09d0481446e1b990d6a2330ee42218426a22f13ac0c1479981de1e62718cdab05e238c288ac5b70bb1444e02c81751a7d1dde26383e50301168604487770302168426383b707ed444626b84430a55443e26b85309de31374778510d8bca27fc325906a8293139c03f8149030136060a3851f09ce126424d857b1fd6069c06183b50112055c0c04bd38c8e43ba5e3c14709311d4e3b98752978b2f1c1048203041a2f125e3cbc7041607fc5e94bc79b022f1a69fc03b012933ce6798d0b03fe34fa885c86d0b26212a6cfc6ab0eb117062e08f109b27364c6de82571b3d30f661e8dbd04c6367a884c2cb0735441e12d8cd09b0308146c050e184463b5271cd0e11351368e7088da304c238e2882c57903b1440e28d84e30a6d440621484f10a5543fe25e83731d0d43f6288852aa1f7144422a852aa1f3011c0258498a15b147c24b4f5da15a3d7429650f78e9640521ecc3a507b143d67bd879c9ea7100c2f2841b1ea619b2879c6351e013e1e86d90e91d0e063c0dc814b02c63e1a878c63b0af6) (q (ReplayFast.packedGroup 6 0xc6a2a0c54120611bde8e68ac288171bdc33243118a8e155c31d40778fb201dc8ac8397069a0c421f8c58d03ed0c4656f81470622456433a863d026e0d441c7894908160fc44fc454b8a82152a56fc51d09d614d40bf8adf07d22f1c8044adfa2b2480c80446518a9e155c3288e249513155c2a983a31bb52a1e2a3854f0b4d282e2c485a693f32a1c3aec5c91cb90c461a6831087e3134c2e48cbc862313ac8ac851d0a6a19d488b8145028204dc18f87550c7a05740c3835107320e3c4a481a1062207b476a840b0eba0fa41f889f91c8e31ac20a8e4093f3165408785cd1b7a38aa3aec137081618f42d68d730b2616544fc8a1e8a9b07446d24319886e183c2184077863201dc8614319871e0e5c03b863d069a14643ec854d063204dc8e68adf09a63cda18cc15d0a324762188c31906221934177454d951238f2261c08921bd01de03b84c30cee282a03bc7d9178e051c261867709ce46042bd851f221618ec2ac8d810322064c03b818102ae0ebc2a644c38fb2051c1a6875d0986282e3ec84e7028e153403e83af011a2f1c8c0857b069a147c885835123d21b4431d85590c6a3abc8368b8116aa0bc45c4454d8a321f640468bc709ce46042bd8147069a147c8158ee5235618ec01f815d0a9a05fc54491c70b560e2c5f78a0a8987051c2739203075e01f45e384e7230215ec0a3834d0a3e442c1a8839723d218ec0c1855909863abc8365203828e2f1c815803f072e05fa046c147178e0c8c0bf808d007e40aa491c92300de2202900c3b307623b9401f8571047547fe0368bc2a3fb191c1b38fcca3f70fc42d651f98a86151432f51f789c63e0477b915ca3eb0d9c6a251df87d21e3c1da4e499c9e38642ff8e48a29b0af405c8c5ca14f3b442864eab8b7a093a544c36706d22a22543c36706d22a1a3ecc7d91d55402631e8d4e928f0d442ee8e4e8927134c24947d9a3be147c4a384e3214e1f641a885f3201136f6640914d1b7925261a885dc8a97152c2ec47d98fb2252486351e58eea25d23eccd4f129218f218ac4bb097a0c52205c5190fb21744525818d08151f663ec8ae106ce4792319c6330cbd46362a185510c7525260d4918d220619d409b834d129147ae0688426929314648e489489e03478c78051c982a247228f4c6330cbe150c84e51dfa3d647a48ef83510bba47ce2e48d76a3d347a41a691df0a32252432391cd20d22b828f8c64721b9102e1b3840b14f147be7238dab04162fa2726ce171c8e17ec72651ed857a38aa8f5d1e90c790ede2bd8045076d47a628f894709c6429c8f4494997f225228f4c34d23be0d448f485c90ba2473452551e989c63e048ae91df1a9a15ec8f1863aa3cf46243904e539c36394c2fd8e4aa3cb43d47e144b7896e14328f1c5450aa217628f0ce3119c5477e0d4918d0cea476e88190c28ebb476c3ae86ef15be0da48eec4d31fe51d765e384e7230215ec28f910b05ee0b8431d854d0ab236040c88193033e01dc0c0817f0252056c0ab832308ee43e40fb85ab0eba282e3778a0aa3b7476c28c91c6a3b7146418f815d23b3060c266905a81b3015c06c919ea3af138486450fd887a43f28eac57903bd474e0728eb4a3a3029406642f585ea46c28e7c0e502490bd60e887910dce0bd28e6c51917f1472e2be8ef2a393191c44f51c797f22a228e2c4e11fe7191c7f951c1872a35428dfc51f235f3b7c8d751b78c7a39528c6d1b7128e46328d6c51f0a19463685789189fcb091c1564947a36e42bc28c8bf9128d3c2e24284e51dbe3c641d78fe51e15462e29183bb1df1455e12382a8a1e3147c76ed0f11db927ee4fd8170a15f14648df50738c8e4392321c5990a2a0e9c32140ed81da008a7dec44f08ae21ea556caad04752a167de852a916b2a1403688b493eb27d4295506f8cca1e5421e90ae9fcb19342ac91c48817102c3ce8fc297f346ec33243ed827a0fb22aec5d50ab92ab68378090953f0d9c7e1483f8ba202e420d446988d2462a1fec3fd155a2a7c41f8b0f10822fe409b814720e62c2c7f288de97f3144480c8bf9089e115c5798fd311bd2a7e54f864922e240641aa915715ca1bb42528ff2a2af2a7c80c83550c9213647f94a9f9f1e40641aa8ab71032206c28884d90c8e3fc42278457153e230480ad0731fa52ab61fe8aad236e2c3a582c43d16092fe626c835517f12ab67d989791f1e2adc5569014a19f136429687510e961acc3534eab8c7a226e8638d4e87fb0ff47d98b0e89231d2c37543fd8a3247041fe89eb09b22ab424889a7063e05743aa89e71d56273c2768fb90306226c09b8fe588ae455a556c77b1e7a46d2248c64909b2195a1fec3fd063e1d5431e86771ca90ff61fe8ab702aa1bb41a68ae487fb146426c834d236a1e547b7873b21fa10e422b843d07fa191c86788c087fb2ab409b8141028e051424891ad0dde0ff2556c4d9236a1e547b790fd087a10e43c8874b0e762ab45e3851f09ce4604885857b0c7615646c081910326067c03b8129072a05fa556c4d90a321bac559918d155a123c276808907763f921fed18d155a0ff41dd80da87fb20648c68aad00ee13b41dd83fca31b2acc7558a9e88173cf4754851909a6123c205918c94a7138452951c587763f9c06d8786a38715f431d51c18a3246dc4bc91bf89c2416a8dec433086e0eec24051bb8f16) (ReplayFast.packedGroup 6 0x1b0c0d540df9ef63ecc16380db01be11bc23a84391ef63ecc0c282e109c205443c18aeb15ee164c1dc8ebb026e1ad40b642c79e5a0b1a170c07715f90b1e03b8af8830b036c23c80df9ef6036c2f0815101be3cec57c40df82d20b1a06dc0df1ef63ecc0c280db10a6103c6d882e1211e3ee409b815d1f4d0b864298db1063e3e9c09b82e11435103e7bd8fb3030a036c58b840f007e2cbc28b84dd0cca3cdc3c881370e9641d47af8a28881f037c7bd8fb3030a036c18f8323154e28a4865904881bf3dec7d980de85c30b8423b84c3018e168217ac6650b3246a206dc6f7069a3dec06d80df830a2bea06dc6f7069a294c37b8f7b081e253c09b80db12a63ea439b87912362190a06dc1370f921f1c28984d9032a3fac0a1834f00f646c43ca87911ede1d2c29586eb0872113c21e8939129a25441dd80db01be0bd4490440f8f92144c26c834f00f6253c8d887950f223dbc39d874b0a5610e422a844f087a0ff44a689510dd624e4785863d12a6123c1d2840f21760cb449081d118de075c6d646f7a1322fe437b896a97f3426437b851317f2250a84cca530dee426285ec5c71b9609741318de4a133138456a83671fe5294e2898a52a10f1d2c2708fbaa1070e541cc8d50a0b7146422a852b0e9e3cf484946f79f661bda7c2c5131f091ce632387389f4f2a9c8508b2e8e733e9c39c840d21b93dce2898f72a093137484150318a8e008a428c18d10a13fee15d83849fcf10ec8434f8189b2280a7afc5990ca93c8615f83889de3086c18d4e839ff6400a5f7c3750651124e32a851709ba1dec3c08ea90e32124c7d5813700ce060250dcaa7166a2cbc32486ef09a6145c56a90dd069e172c53543138caa0c4c33145958b2a2c642cc8a2a8b2b16542c98a1a95bf0b0c0688f5e957711d42f04a8f844e075a501c5130a5927f6289873989b23c82380ca030f09194e1c186ff0e961c044fe84f31ef9119e69d8bc3040e341220dc24705010f662c9865282af19ec6bf407788ce1ce427583d9028e2f1c28e85351f0215ec8ef818102ba0e9456f843900ee055c8c1818b032a106c5f78abb1d061bbc5474abb95763a0e8498ef10f212fbe54b86ef1589106e23686470a3219943c587910e96195c24f84dd09f6100c576415789d6051c5e3851d0a6a3e042bd91df073e12141d784eb0302056c28e852102ad0f6656f83d900ee106c5f74b0189ba19a62c991fc883701dc56f83d908ce1ce4275851d0a6a1464334847508de11e41a78aef16022c2c03d84dd0b26172420d91b08cd32b7c1ec807711b6119c39c84eb0a3a14d48ac853715de19e42368b010c8e19a229bc4eb0a6d055e84e863b0ab23abc0ab8e831f4100fe5e3902b028e00fc0bf4ec58cf24562712c4dd1fe52a0e1b48a8299d30e9c2474b0989a6416a247c4d30a2a123a3c9c37503da0b3c157473995be061232dc0d108061e4a0c2c077030a2a5428c8f55123e1e720c2c077030a2c241ecc4d320b9061603b8ce9030a119c276815d239a2b0c2428bc7230215ec31d86311fce2c0c06884410806146482d84a1084e196c393418599d201dc57884dd08ce0f6450a8185152a1924377865715861dec32dd1b30c870d3c03d43d988a6137403785990c86196c5848781178e1c641ec418580ee33a4578845309ba14642338321030a2c2431e83a7091e1ce439b85930f222c3c8d8807b05ae480433d8e68830b147c273814720561e3c0c243b18aee0ec239cc4dd0e7106160ae8321030936c62768147075e01f45e3839f1b6136f616c84c29b633abc6c04ce995be01dc33d8467107620f446e91cd158606546c090c296ab147c27391aa91570df471b8ce905e236c2233c07708ce2d5243cc1ed04711e4e0d890490e3519a626e86688e73123c39c8ea90e321dec76247738b2a19522e2c5c508111db616183888e6703442018519031a0d640d78e250d7612ac3a146538e96137432d453388da1782233cadf0f06146416388790e66255c22c85c908ce254406888aa88cf1474399865309d2119c33c85328e67403c329471b8882109a329c783239a25041a786528cd3108484c87288ca71e0c329894c8843114c20184208ca701ec26e90308c0b191c3b642c78f06146481a894d058e255c2e485930ca5106e1dc840308a21e2c3ca87930e4a1c8c38d8773084e106c7d58605019e02d403382b3023d194e81a894d09ba191c33442c78f0640d44a684dd0a3211e46de864712a60e9c24787331d521cdc7ac877b0f2219b43298661217a178c2c885990b8e01ec31482c7124145ce2718f809dfb0e8477e47839ef61e0a885c4e321d647da877c4e90a6f147429b47838f060d3c03d864721bf138432b91b30ef540c628c85d123e13dee32391a29ecb08bc1964f1581ca45ca720c0c50f0d1e0e8cd87829c4b100c0688441234e06ac2538ddb8e861aea3c1c35302a213848d08bef1b7a376c2e385c9239a231432390ef0cae178c3c18f1502e23d940368a0915762b1416484730b4a18a26edc51909c247c26ded1030bc232f623c867897df47345604b898a3217441c18f7b0df9037e06f802296ab01dc857895515bf14648bf43bf86ea0aba0f8c1ed059a0a9a06fc78703e201e406f83bf00c927e61b3836115851bde03b86f68fb315242ac863a8def14648bf86f682cf004c0f881671db2)))) (q (q (ReplayFast.packedGroup 6 0x3f72351cfc91205102e172840a8d1b13ac813463f85220a9431645f79ef6240a2d4c4a30cdd0dde1bb90188b130594743416b86f605aa29fc373203113263238f4c88c7136c7e68382843b0d8410cd12d1ef101f61ce853e80c7018c453807100d6239a031c92312bd013e20683cb0751011e10e84c9008e013c03e80630b160e54196832702ba0bf45b48d410ade08642d5407d80fa342a1f0cee10e0d01f68e6807c843313b43bb84ca80fb2d6c5ae8d130b5a15bc17f86350b521624272863e80c72d9c17e908e809f0874264804700c601f46608cc3009e086466840618bee118a027c04f0606332c2b48b4f16a2162c0308283051e3314669825b1e1e1b7c3468b4f16a20f847598ccf199a103489c404f851a321c5a78b510b16018489e9143174e0a0c147804f198a334c1f0825b199e03ec21186a280fb0874023806300fa161c2c5856f0b5218841788d0488c7108c23143e18c460f842d64061897a0c24030458785e2340a0fbcd431a0901f6023821d00c60bc467640638ae609c40ec4047843a342403e806305fa011c69540638b1615cc0fb80071de5011e2b980471de5018603181f700c2132a03eccc719e2342410e807d05fa0bc4695407d8b1607dc195807d0b5615bc69c44c9843a12ec264858706163c240c0832a8b0f087468491cd0b0e16a42b78d12a39b188468a421d845e087468445ed8bda23728e3c0110012024a8d5c0110012023a1c8c30704660e4419351398bee44e2784c30b22790fce0be83f3012d1a8e04f8f0901a61a8c36e51a98daa1b7c0f3800304813e6e26f8f9aa1a30dcc86851a7826e445a8b5c4790cea14ea0ddc35b0ce1061e0ac818722d6045c0cbc197036905ae0b280ef037504f609e816b03a510a62378428a3373e0c5e3857b028e147c273817f23be17828c3c4e71b62461a8c1c37b203119ce21f8672a3030e2c1944ce799ce0bc471a4d4399ae0bc46a151218af6418a75dc43f1d75367e224845513a5042e22b80b9098e367c085458d8b1a33d2880c7951ede133a818c1c720623bca83bc63505d541ae0c6815506c606ca794c5630eae0ea438586ce8d0f15ac38586869d9f112c8614c8d8b86093a52ac525031e29525f7c4d90a6128ce3928f5920ed1d5618f87548ff340641c58f288f4709a419f917f05de006472d46d3807a0772348cd971b52080c6c141b9831e06e22c6cd2d0412352a297c58d0ff113e61b58bee898f144422b852e895f12142448640895b12b4336442981c6448427f85010862090e26381b4836315b42d541af8cde1e7c3d187411e4a13dc0d9416d889628cc3a6842902d902de0d881af095e12c427c906b0859012e2b785410b55011e0258d31073a010c610803d1762011c6638025038a04b46968d390afa02dc68b809d0d220764128827b1a6a16cc7678ee10d06090c02880530662323468482a11a5d1a460218c21008e331c6968d390afa02dc68b809d009634c401e8bb1004a07e41148211220234cc68486910e120f3c2b1805300ea1a1e09e83aa816f011c663812d038a012c6988043184200f45d8802504d207640fc8229042234cc68483cf0ac6160c02981e700e70e7436786d30e161a1c34a83a9016e01ca8bfc00b00120cfc134824f222315441775101809634c41ce803d1762011c6638025038a04b469686830422014c6844ecf882a3b3a86ecd51073234b2866c35f1e3a3d5a812c357070535561618d552049432e79b84a31e613e8e7d18f56a12306341ac81ae9e173d647659090957f0d9c1b08abe94671c947658a3288571afc785872b094210aa0b6c52f0a6213c40b650c38a2614ba03ec4ed00f942ee26e879aa0db147c83646a789c21a9a1e2c15307893b3e0188ece9e5706347ac8ecb1e5505b6252816c885313cc297416d81a205b42144a1fa08a287a84cc44b2001424675081b0943f1d3429748a7914e01b450f508f8916122417646af8d5e05c27aec4db02a20da43258f5c9ee7136c7b95075a1221e8a800c7251d9603440d881af095e4002824c15103613f9626d8a029f9b3d842984fb9897a0c6a52ac48714a93ea628986669f4f36546df825d187d3d7e2a385570c7d3a9e2898a031d4e199a783c2c3057628f2370c2bb057e043a0fac1f505510fd62d283f481db13643708f070ea103a607480ec9467034451984af08553cd6298874f1e7a3cb62898664835706ac51984f30e4a1d342944f0b8d7e3b2c395874d2201037e1dd80de9dbf41c48884dd997ea36cc0fe8dd894a7294c3ce46598b32196275dc5e520d63a5a582c4551609123e05a848e9d33033c79a4bf98a1e04f48674a538de60cda514c1371d31286e76a86d10296127249cc43d1ad91da636681e6877f07b41df473784ca34d2370c45b0a610b161948d4483c70b1437081e28e5b1be436a46f78bc61ad61ba8fe48c87191c7e645a1808e3b52261c32d1a89124e0e681c90635123e08f8129019e10e421342e1a33e3b7a163c0472395037e072876881b7037c7bd80db05c20b1c4a78af909a640d4575847515fa164c24790cd1521123e57e859309d6057481384eb087211bc2498af688eb13ac23c9026881f0ee421d83d485c3036c06f8f7b0bc210e423a847908de0b1c57e894f15d62bdc2c984dd0772051c75d42c781b6149c03b41858aee15d424b416d8e5a) (q (ReplayFast.packedGroup 6 0x4fe306813e872300e468b811904a20e4406643b780b205dc04743918786345c116811904a20e5417185f316c22d7c00880a12356322c0bb817902fa33141a18f1d00ca341c1f882fd16dd0d0e30683e5008e132c0f0813f87220ac2032c1ff0b06015489540619ef2098412d8d170b8e0e540e780651a3a099460f8251027e08bc1db82e300c204741e58d1e80c300a42b482e301e6044c08e83431916347c0fe804f081a341c386828f0e62018469243b78c4234a209fc25b027e349a1a1c0f3022604746458d1f00a21a5c027413f84c2096c68b839500ca099460f813f0be634a431e86810342457209fc5c71e3a019412d8265183e098468b8569039e34741e7820b00520684662813f042a341c2c180530d0e167209fc395065a028e5e3863c80cb096c1328c1f04c2345c2b485c716be0944051806502d2069468d83951a4e15ec7b28f1d027e0ca419682f7042a341c2c18053203e1b543a4859d0786418a09fc57b008a2d842fe8d1f023a1fea051c1a11a41019612d8265183e3c3c12d8265183e011401482611a2e2d842e38b5f04a20bc47bc8d191a4e0e541a181a500ca028c0288c8b02260332032c39506860bfc0e68045073e019c0d280a322420edc06683c3091a044c03a86930d5a04fc0958f051fd23bf417e806486870d0c1a94d21841607f469080471a35347668e8cf89f0b33d47bcc25b1a353cee12886d70afa3ba479d8ead0442353412e8d1a9e773a841108c229e731c2c3a483a90b9a16725b7c2f11a312d7e5af825b16dd34766af825b1a3933168838cc49e6f0e9c5db4f1d9a42096c6b746878ec21d8c343869500e9166e2c1859a9e3708b40bc832c9e1f068466246418aa215d41a986410a3e06542dc4f098d9a1d5a5b1c2211a35010e128804316c635dc7818f0904aa349c2bc8f069e132d8c6bb8f03008615e41288c2d1e0f46342ef4f039e06307c1298c1a9e07097c12a8cee9aef2d8c0218d771a2d3ace2a885de9aef308412c8cf104a215e42ef85510c7634e25b1c04304a235dc5b28eb316c606940cf8f030b72177a5b1cb6304a62d5a781c5751a7215d41298d029d6735dc5b2825100862d7c0d2819f0b72177c2ba8d269aef09f4021c2511d5a3a847598f031a46094c67f8043216635da781c25104c2095c6778ee3808642cc6934637868618dc1774eb384a23ab47508d171a6a096c6788043216634e2756cead04c6097468b4ead9a46095469a4ea1984230ac12b8c1e83e707cc2974e978b5e3fa26ecc6792151362e25e893c89570d848964189895612a40c446bf8d861e9435f872b01a241e235dc79d0d763a8479c441f883e06fa6c2c51f034d350e03584b102e3128c0b84d0ba006024401c81a6999b0384806448f86c23cac7bc44198772100c2478418956f199c7978670907f100c41f4ab388862acc88c872b0f423f0a559c4d90c8e13c47f84aa9828e139c3fc4a978a4a3e2c3284a8b82b203bc75b4a3d81c20374875878f023d27c60488bb8821b0afc08649a7888e40e249ec0e11d6d23060ac8eb70522406240ccccd1032350c4608a97156e342c3ac870513e22a2c8d2834f1479206e28b84d11e6d20664f88a8b069e269c6a188c113e22a2c6668a971032206c55483551e363a1c49e814f1f0e3cec5594aa9947a3c1c1c286fd1e7a46c455449a7999a269c54b4d43999a2a5c4d389f11fee2a2a55cc5750bb1269e55c89a68b7f16fc2044d13874e17446af4ab99ef62ae2685c4c7155127c64f88ab71f662ae24f8cd0b134e333454b8819103627c449e8d130f2a1e5c39d870503a60e0c5598d2b86aa3e1a689d1b5155127c628e818f199a2a5c40c881b02b23adc80c868d09d6033c1aa843913e2230407380eb1e82069c0c080b500ce0e0c08486a98d521c0a685cccd152e334e1ac8f6699a306347c24ccd999e33344d34ccf90362064667893d157213843238ff30f1a0d5428b8f871565333e666853f134d33365548ccd0a4e0dfc1fe8ab8999b01dc55c4ccb999636141028dd89997073c1058dd88b37079c893859a8adb15b42ec4cc79e3a3f0a643cfd70a592e9e75686eb131d09061ae8359151902fe2d9809d017e3b9c1204b6982aa3f1a5b3c48905dd2d7609b8f368b5b16b4117823102fd102e1b1840a8cc717e43314b5b81920a0246dc8db11652d467bd888a969f223c03b88d694f3308407a8bb092bf155420449239db602fa05ec3cf0179240e0ad8788815302a40c780f091e323c467848ff84ba362a478cd1704b23082473c1c903960aaa46dcf7b111123362759184844b089477148bd805207a47818e7c914f09c48284897867e0bba440c56904ca447a3bbc5e5089a40b43b884ad8e4a3d642568e968dc717442e48a78894f1b8c253834d11b51b8e371889712063ecc481807711e11b8e37184a71f1e236a19ac36506691b8e3718777112e129c29f88da8eef22f446686ef12051b8e45e888102a6233417286e2866b0b9419a8fc48d47136481d45f78946427a253c5f70eee23fc28984a71102136c29687510e963eec48144a7a0320de435188cc885b1aec35f87430e56129c21647778eee17de2fb88968eef1ddc45388e68eef1ddc28e906712030dfc33c48a792063e4445e8777120219247d18f928eef240c7c888bd201e239c26e870786be3fca36fc3b90806) (ReplayFast.packedGroup 6 0x87210cd0350a3a45dc10c807b058617cc2ee85c91a6a0b8c0fc821d05ee07b46888d4d045e08841168d6f19fe2ef42c18565117908761948d4c8433299c03d82c30bca08744ca821906aa0d7c7438165146d0a4e122900f126a29b41498f8b133a1e0c540429380f624d440c8a81051f43dc3cf8f56848b09141478f8f052629bc51b892d02a60d343768a4485270a3c28e900f206a45dc14942b186e606e2149c51905262a0432382b112690a4e28c8f8f0b920a4c4598a3f14ea1ddc1a6864b149a3d4c1b280f70ce50a4e28c8647052624bc158c4e10f190a4e2e4851905250a3e14789950a3a403c28c9177133e26748ba8997052743d4358428f89d20a3c28e9035201e45dc29a8a6f115e29b4533843905610a3e149828e8563034435886bf0f421cac83f429389d2149c28e9035201e01dc8bb853511662a0453a84390d7e26441a68a4c851f149c4968077126d09164958a65048a264c7c7834d146a415c521424594ca149c10bc07714b908562078067083107ce27b874083d743e485941e1802a006c07888e682e71dac297413f89a20e9c21d83b90e2904e61b7839a823b37441048dc8822700ec0a6404980920eca069c3731f0d029e7928e84813f0c2403ec30b03e5017636b8a1a809f22b40b9404786720baa01ac035008e3e1201ac047006a1a4c6a34047806a1a1c12e825700ba0944023804f184e3a8c769404f9dd2075c2bf8ea4808f011c2b08cf1183633e41ca804501a6013c67d80cd034a068405380a100fa17340fc821519da160c3ab86d50e92027c1e1859d0be619e4682409f87663bdc8b99029090211ec25c8613086d01f667d8bab07d201f2027c0d3008a2d645ab804f175608b41db809f19da016c52c809302fa0f7c265830b07e1027e11683950d5a322417185fd00aa160c04f81eb0daa1be489b81391a01027e116839505ee0c9a027c5fd0ac20f440278c89013e0a34676811305263402089c5810b3a3c243af409f840a085a027c067019e027c02880fb009d034e2b080f30232044c08e8bab191233ec04f80510bfa013e0278d0108463a5409f80d2809f2eac64483d1009e0a3c67641398c223412027c583040a16748938ecc808f04e40278c1b19fa011c67c413f8df21a92023ccf1072a08bc2d98047027e0b8a023ccf1072a08bc1a18cfb00ce03cc0898c89013e01440f085f30c1a340421180d30d4a1be42f385850342011a0f0c1e1045e0e540d085ad07d62f5a0f0c3951ec9013e1228d310ede308201ac68704ba095c02e8251006a0784158804f048a30841c88d32848b088411281d71851013e01585670b6633c460d8cfd072a08bc1a18cfb009e1c24770813f05c6044c644809f209e09121a1c623023a0b8a158cf85006a352c343825d0b8e094411882251d4108c6128839083c300d4343825d04ae09440f0823117622e5c8a98bba846309448a488a71a65078602e8bab00ba00d467e82510d0e095c678825d183608c408c82b103c20b8a158c03500ba33f4343825719e204fe3108d0482730ac45ab8b5919e2306c5d58cfd072a08b401c8119076e0fcc17186ad0272025c049805b027e240a09cc3951e360d0a01ac68704ba095c02e8251006a0f0c1e783c9027201f603e82b18562075c76a803d172d0ac61108227176101f66788c1b175601f41168039238e033209ccf85006a0f3c34382571a5a229c5d9407d823204745dc40358d0e097412b805d027200d467881d7184100d609c803503ae1a1c01a825d0b8e3cec61640358d0e097402e8c1b00fa33b401a828d1912027c2b385b305160a3c67b8d010bea0ac42068cfb03721a0c3848ee1048a34141ad8367073218944e14683806a0eac246863d1a0517361ca82e30c4a3412158c567075217d438487471d2a341421183990cf2189467d41e18732341203ec05d00fa2eac095c2050b9901f634b858300ba1a1c12e8c1b027216441288cf502320e543568c8905c600e41db81e116b22d5c2b385b3034a068475b8cc100fa1034066904719f6471c30983ef07c60ac42658307067a0df203ec055013e07841ce81c300fa0ea431787090d9a1a0c76681eb025604b467982f705d91ab601c811920a91a5e02e868704ba306c01ac035183d04e6343825d00ba04e4015803519161ab412b82230d2d1ab612b86ad176104e6343825700ba04e42c18b6f0272160c5af805d0272160c2c08b6082731a1c12b805d0e622dbc3988b5f00ba04e43988c89042f0a34676413983f21fec2b3839d0d0e097412b81c300ba027c7668b630ebe1d843b1870b0d2a0eac5d7821700a201d43418139183a083c645cc1b183f06846604c1d983a06846614baf8d0e095c6bb4b6383f2159c2ce85f516c62dbe6788d09042234b25b1cb5f16c333b41478d0096bf08841078d0c842f085c5d6820f1755085e10b822319d91fee2b386cf1e721b52398c1f90b9a1a1c12b805d0d2e1ab4111822d1f091ab667882271a591a5e5d58bb104422eca2e6c583079e00ac2b38f290eae1734894469384a23ac2343c05d19de1a1c5b1805d19de094436b8d268d0f094402e8cef0b8e3ab47718ea0872315cc774406184a200f476a405d8b8e2d7c130856904b609945b08d17183e01845d7803902323de41ca822d076e0e44049809700ba05e40be84cb198a0bc419383011a31))) (q (q (ReplayFast.packedGroup 6 0xd64160902086b3026433b90c706e64422160d0ff013104fe29f809981321814177813f0582034484886c30f4a45ba160c2c10e260d647c583c78fbe1fa42a985570a8e1afc31c85d923e50d6616083f70e3504fe16083f70e26026409f82ef0aa6153c3948359092217c433f83c689232f847c887a686b301dc42a8be10f650b061fb8713013204fc30282ef05820d6403b885517c23dc43d4435986b21bbc40c4359831a0d6456f42c187ee1c4c09f86050582206440b8be10f520b0c8ce880e85830fdc3898099027e1814324835709221fa443484e90db21f447a486e905811246302813f01321c4c1fb857f06ae192438a86ff0e9643bc2489191099a1b522bfc729204a1bf479e857f17c2424c42a47298f6e2f84434471585860e1a1fdc4ed230a0fea389c0991f661c4c04c813f0e2a184c3e7864712fa1c6e7c587e68e2b026409f8605201e3a345e287f50f6a0afc8cc4713813204fc30283f70e2613b48078e8d178a205c3fa87b5057e1b645b487e68db3149436c47138c26205c3e784e10923409424886fe8c2740d410c43f79f6602621fac4e5215908661cf800f0742005c27483f508e60fda04cc09910da0bbc10c843d10b1086604c886d027e1c2420c886681330bbc302813f01321f5481a900f0f7621bc30682190fd90266302813f0c261e2c3cb8ecb0e0a02643f68f8b204a2072309d00f0c2621ba222c7e707af01dc42a4215a1f641c47f3413f827e0f5c34082ef088a213410a8868888b0bbc222886d109e1124887874f1e7a184e8498858888b2a1c1888e751f662f521ebc521065e121c28e83d7084f063c54443d78a4e04fc1eb87e910de01dc42b43d78c0a0bbc1eb884f0c261e8439589ff10b10f5e17783d70fba11148cb87de87af154c09f854f0be22a1c1eb82ef0b2617946b843d78a4e0f5a0c4cdbf19060964704413f8c0a0bbc09f8189084d1b7e0368bfe884f1474177832f0aa6155c35f865f14aa109c42c87bb0e661fb2213c51d0aae0cbc2a9865f14aa3dec36f87de831311e4290832f090e109c201851d151217840c5818f0e26219c0c487ec8e27036c36fd1790fc5109e1978521090e1474544885901b6063c3ef43d780ee211a09fc13f10963ecc427413f85de085409f43d5819e2aca10ac4430a26218a09fc85510da0bbc1dc8605073e10ec10a87b508f61c5409f83d5079e0f5c07c82cf1c450f5e3da82ef080621b4213871a87ab0bbc436847b08761ed4007801713e210ec20183b907aa47ac1eb87e687ab13741cf87290e2e0f541d38bc710c10f5e0ac843b0dbd04fe21d84dd077204fc1eb87131eb245ba09fc7b5073e01b43e78bc710c2145409f47158f6a21b4007854f0a8e005c2d587f5012616640378bf4842b153c2a387150b561fd44368215084f1cac3d0916e842b21b42cc843b08060ee421380cf00ee1f9c75b8d751aca189410a471585be21b403b87e7127a085643684dd097a053c0b288170c92085436ad02110c10fde04783f68c0b1b5442282ef0c0a20f432384d90f5e190e2258f2317dd181632186d50f5e211417787db01a2181236ac8450e2a20f432186d48e2b211417787390daa1cc438a4739887a20ca398c51110651c56422864709b23fc41b28ccd10191c2627290208df3136479a46d982b2194236ac0db0fb51b4e8ae90b522c91afe27190208d5b199479e8fda87eb0e7c1d084e908e60fd2352cf8f199d1a5e07f86d88d1306747774687a0ea3f12341c373202d19ce773913a831314540c44643865e188e2a985570cbe147452a461386b645b20c4c35b0d7606243a1457f8f6e424c3d942ef85de1f342bf90a510b5173626d8f2685df0bbc41a885f0b9a3dec3f045cd8b9a2174306c4eb0bfb056454b45cd90be0bbc41a8f7b0fc240641aa86a28b5b144c26c873885df0d34177885b0aff155c2a3863b10be0e7c8b28fb310b90bbe010855705de20942468f5f0afe204417290c71c6515fe42f84d30042155c17785170afe2d742468f5f001e151c2d4835103bd16a67198ce505e236b22bfc85f09a60c7c85187cc845708ac369455d88724584424452f986a312412d8c6c89ef09c436b44b38bae1572250c269067e396a21bc2272395106628991010cc9103e07b8b96881b315461a825318910fce8458049034d0fae1dc83a70806103c7d8842687bf16a450143c98cea404210ac43b0772120c28a83a70d121cf4259871f0e261cac10a43c78bca35f21dbd11b00f50ece2c9864287233c7c7cd434380ee1ff2184c1530c923ed41e3903c85c711e42f042c182a63a3a149c31f212d09162758675215108be0718eb68433113411742178432085c122830906a50916184868d087214748bb903522b2149c14982e306860b0412286bf10a2291403b8a4c848b09145334343871e4062160d03505c60a4c34684390a3a45dc4ca8997133e100c2f2877722f612b416084a10ef22e9c08742e38a4e0b8c7d2888886130c24185c34d00f50c261bf8536845f0d8411742e3915e01dc45942938a4e403c5408a6d00ee3e944ce42458a4e29d47d28077132d087607081b4842f299410c8527043a01ec7d28217132508be2f286bf01a202da10cc24500f6086410eca650a4e297403b89931e9628d435c8fc9148508661498245206a17cc2ee8219115e172403d88db1f16) (ReplayFast.packedGroup 6 0x1282023c2fb008d0f16318901c877f362401043ad807a10da058c0b10b890e1e26e865886ef130425f43598a2e19921a0c51b221505261b08a82806f00dc1d6400382b2052406e4001800600048a58e7c82670d040998ed8868707445e48da9040a360a195c26104c6306a177c2f11b8107fe6d582631869047608e81ff0d21047608e8d8283ff07ec0ff8e1485db149428684c1036d0ade2de8f0c856310f447d421983b23b542a18009049d02ae1a882b10156093c2a881cb01de008406990c70a86086215acfbd1106114c4b0416d888220fa086c5451fdd02661278034804300841a6809880430084086816d056a01dc419416d856a0434010816d03360bbc28980db0f5e3e04225874f0e3e20fc419416d821a149c01085530a8e05b434082b51082036c2ec883308fe40120cdcf7b00f505b608684d90a4e026401081a905de007400b80db01e20bb4298874d056e03440b687ae81330264086819b0656191c1a186750efe20aa1a1c5530132066c177854f105a19dc2f885e50d7e155c2a386391af50cae04c881f056b00847bd810c83370ad4010810d01b6066a15ac19b056a0264195882b05de0d0c41084771272208a1a1c10d01320cac415802105de0d0c3e2839f1ac6208c1d38bc7104d0d0e41181510772136487e875116e6191c3a0432b8aae151c88186391afd0b0627490a8856b154c2a383510bbe201c6bc419b804206a404c82ef003a005c07887ab01a2325a010c09900420ad41608623105505362438a8880430d3401082c1021a0cac3e784e1107a05343838816829b1ae415a4021856a1ae41a184bd004242a41a686788043008408682b506560d0c25e819b073e155c2a380170a3a42a430990210a6a19d44188639107211e43e4880d22be342c1e28bf080430ad41958343097a066c007802106b21474810853508f20534007801d069e42021acc37f068612f46ec43439eee0ad2195c2b51eea0ad416080990c1a20aa184c79f0d610bb6225843d0f650b0615a810d01320bbc16082ed0f8a0c2408684d90132144c29687510e9614941d086eb1d16202c32281651df22fe441343098f8a2084221910f0ea21acc3a5874d09b20e7c184880b02ca3a1c75b835507a90c2681e8fb506120f3c5b542ed81320ad4160810d05de056480c8eb706aa033c1768ab310410bb615a84ed0bf90b06160810d05de4084272837921ae191c17687b1088627f2176c4d908963cd2160c10d0c8e0bbc160837921ae129c22589fc85833efc08642b5856a0bbc08687e70a2613641e38a84856b1afc08687e3042b145c58441f38a2e3d0a0edc0f1055d05b6164904509561bdc3d441558bca192c336413f8b2e3eaa086c10d013220bc42c813f02da21b42ae85111eea1fb40aa884f07f6287c40e415582da0bbc09f810d10b20264417886d09ae055443785e50429055616a84d707720f0c20190fd0e9a1d443ac8ecb0e4a1c1488c8fe7019e178c0ed881d02aa192c0f98f5a83b7003c2a785470f261ad43fb85ab1012076c2c6831f108a0d8415a838682db04fc42c810d013220bc177839f0a9e151c0b68f75109e1fb421d82c1103a23343fb85ab05da11e42f08d5b10cd0bb617785530a9e21bc2f885e50b2e35c2160c16d109e0da4886847510dd05b65e28be0827f0bbc04c882f021a04fc4368859001e151c1a781df087a1f5426d90fd0ea21acc1a685570faa136c010816d103a0bb419490b1035734f41788cf482db211435c87ed06c2118a09fc859073e154c2a3834f206a1afc40485df109e344c433410d821a04fc3ea86bf214a219a086c099105e05b43f6810d019e3fd2086c16d0fda04fc1778099105e1f5443687bb089606ac1bc85130a521d343ac8f590e0a1aac83d886f06563d5c40e82c10fee01ac08642c183da0b3c8ab91a5101106ae2f185130a521d343928f9910b105b609f82ef013220bc00e8017035203c43dd87d510da06ac2f180d102da0ade33d8c9683570544068844b085606aa0b6c7bb02da1eec3ea80d10bca21bc1b582d3055a091c40482b7077e3d7440e42b78faa1eec00780170fee023c03582b7174904fe3dd8099105e0bbc1cf813f0fda0b04436844b178e219c267874d21320d84195c34d10890b0617787bb027e1fb40688017003a03c42ab85470d7e18e464a413f813220bc09f8f5110d904fe04c882f22e221140ac8525027e2074328835f099a438a09fc09906ee20ba04cc13f01320bbc160886d0a260cac3f68f8f103a446c3dd844b0d0d0cae09f82c110da144c527413f81320cbc09f832b1f660d6435f83c90aae151c31c800f0aa600741a8824f0bbe077c6c98342879319d48e043599f660d62195c2c106563ecc434432b85de0cac160835987ae04fa160c0990d7e3d7c44d42198c72353a09fc09905de0b0409f8219048a1f9c1ac83c7887a1f7a1acc39f178e1f8c12284190fcd0866160813f0f7a138404c82ef001e155c2a3801706b21e9c1e387e704321afc33a87dd012218e436f43c78c8e138432143598fbe14641e4906f0fcd04fe1608099027e0d647c7818f0a4a0cbc2438a890a3e25cc1e390b7102d0f1e7f98365102616b44074359813219d487f90a885830cbc24382c10a42147421383c705830bbc16087e70fd20cae22486f8858304fc04c8f8f05820cac33b8d508583)) (q (ReplayFast.packedGroup 6 0x3dec59942db9f922cca149cbcb13aa0be459941bd86b60d845698bcb13a906be0c2835506b60d7c1b081af15a62a944ea8b2702ca06f40678f91165e112c767874d146619ac4fe8b32835f0d6c1af836115a62a943cc89d4830b1324599417389b605567b18a02827f05b47f191b0811b0c341878172807f42ec1844003a2060e5c55d803f0a363edc09f800316722aec0c2910309c602343028a3106a22a042e881d1072e36aa046c51b1f6e04fc55d815505b602343258819063a1c3c77283510da5023616d813f0a363edc55d8003164a25ec26f85e108de2d041dc8b390806061c1df8439084a178c06989ef02a20d34574906106ce20640d7836f1d31000e55d851b1f6e04fc001829309ba1384046896285272aec271851b1f6e0efc0c3813f0006417458c84dd05b63fcc1aa8a3d13b20d9c1a68ad68007191c09f8abb0a363edc2f0846f0872000c5158b191656165426e83b9070e1e0438c8fab07a601c41d28bc712d9000e1498abb09c6440c2f0851b1f6e0efc0c3813f0c0a05540c2852705ea01dc1a889cf14c6000c2d78613012a17441cb91ee85eb0a4c28c82f4858f166435642939576138c28d8fb7077e061c09f8527144213747f9835505a228f403b898a827f2aec28d8293058e04fc7db8155030a1784237843922060dac2ca83971c8d0dae28c84ad0cc21e443a583d90ee62872149c2c7027e191c55d851b1f6e05540c285e108de10e488182db05260c8c1c9831d06d6146425686610f221d2c1ec8e8b12b90dae323849709c23a2c5e987790bca3d6455190d71eaa274a163cabb09c61784237851b1f6e055409f85c906d613d42e582c70b2617d454d821717a61294376834b159113d616d9185063a125c2708bd30bf213c62fa8e14892f191c4b3895b063f13742c9831e86d717242ca82c6863f1e6c18442c78b92172c32a87791eb21ac41a88a6685273924726918d0a8217c20aac51b09c63a4c2b885d2827f2aec0c3851b1f6e06141df85e108de440c271813f0006055458f8b2d13c614642e482c7155e0c7c149918523f628bc2cb8e46858f43d47aa41558bc22aec21c85e5095a2c6c1dc82c71556192c0aa84250f3a13c448f42c78bc210e42568abb09c6146c7db813f05a20c7c88b8293230a0b1c8fd858d145904fe2f0843915760dac24b84ad163625bc1a68ad9027e33344ed413f877217940a88367031a1cc452d879d0f3e033c1b786f30e2e0cdc09f823d03e228b224bc5e108de2cb41b5851b1f6e2aec0c2910305a233341b789e3069a2b741b3818d21261e2c1cb86f106a2125c53a436b8a363edc55d81850bc211bc21c910309ea25c45578b2d20c2172456e8ff706d6278c1b483971c7513d62f284ad15562c6c4b7864b0772137c21284f50e7d12b62f285190b9212b4390473186ce45b209fc4df00e204fa058c0b10a19181687c82c7239646ba0c3c5490fb2174a001c0030726061a0c2c4e31e0206142e9441f89d6181201bc41f006d1cb62aa85491cfd179e12e8be88a5f136c643450b8bce37dc29782591b55090e2858242877b38bc6e0820717fd031e063808909da404c6d883bc8e57014c2c190d88e5317ac154442f87420e8c21780208def0e841d1802108e2417a215c515085517ae2f780210bd5196637b86588e3f00d46a643ffa10a0ffa32cc6591b2d0ae60e882b91b2d125e24b833680ff3b542d0807e8bfb00d438f85fd1a691c7e01a8d228bfb094c67f432b8bfa0cac67f825f185517f667887371841124624885fc8e37291c1b389988e2b37b462782631c0d1c4e389825504ba337a389cc1504ae305a255d1d50941077e343917f03bd128625584a0892f384c12b8e3a83d707ac24b471184a6097c62846b58d6a36822fec5fd0e22099447f47119866096c62346f7a2c6363412b8daa8dab453c36a8b4a8dd309848f046df99ce36ba36cc26118d91b565c3826117151b0e646850c85e3365c66e82f11c191ad66f7825918c11a7e61f8da104aa36520ffc1ff1b2d1a461318daa8d0f150c2a2901b049d19b617582e90aa200641274659a1123792328c65104c2098c5cc4651979a097c5cf464380da260a03fc07f02fd188e2768ffe8c27063c7f5460d880210ba302c159030117f62488d9d1bd6096462e43df870a1bec3818f591ede0f7a120c24113520d5c4db4345868a429a2fbcead1d41179e297825d04ca36322e9d1651d2245ca2e2c56700620ea22d6c565041639f22d5c0351856348c12c8cfe8b0b15e413d86b68aff39841cb8e3c8ae315c42b784968ad707b418d455d89ce3b7229ec48b16cd14b61ad83831e9a17dc381452987d22902267c5f90b6210542e944c18a7a43820f2c58503c90306388869f0181077611481dc82271214245817902250f261e783c8891312242428ec0896f12d425b41358342008c0cf8134897f1614898872d0bcd12ae85e8dcb04aa37da250d0bd1c2d1246248825f04c609546c84491892230ec1298c4c8923095c1308c30858f3b941638496890f15d4257447588ba118458c4463890a46b221bc3390b5110ae2688fac884f109c22c845511d1109e4718461162d10362c288bc87f7193477f43f7881a0fdc6cb82551b190fde12f82591bc90f5e78188f087ab0f3c1d543c980563ca20b6c51902d90dde2458376806f15ac01b43c7a2fe) (ReplayFast.packedGroup 6 0x14464e80d58d1a0cb2028c05101f6108c476846505f203543974041859218943108675008213dc2d08ed322e60fe416a82c7082203d450c8a13141a137423ec5170b8903d60378aef01ea2bd2208c411141a0f441e78e62882301bc080caef042a2bd2020c2d5008103d628b84d30b89010626882c90cea01ec31286210c3a1844080841100821d1c73540418cea184430e86210c4a0b2426881010be601ec07a8041192110462f9807b01ea0114020840f9cd636cc207825b05063802022cca1197607f412d8ca9050632ba020c0fb084611f446c804500823cfc8ae82c6820319d4308861d0c421894164807b09a2160420887f30fe2228408085650e621cdc65a85b104b632b41418ca700a6079c09586cf196632e43a2857b0c5e18ea39bc3d1141a3a7c5088441141d1cc603d8737141e17446b34101991219d4310862502021342208c20b1912082c080c73719f503d607a810108221cc407d81d111411cc6605826519751046735826518ed04066508db3187236dc07d841111ad03d62c0873f11421ce439882830e86159407a8101196a0994604410187a204042ce8c050ebe014c3b440f591421cdc07a8c790e8f174450747438e86327c0808c028e871cdc07a8c368e731ce412c825b181a1cdc63c473f8416081439c873f0e6e326c1418c988e7f363c141840e8e731ce439b8c0304ba328a39ccc3704ba36d239bc0fb08460f4446c8f3f11a9134616a82c90c4a188430886750e7213dc2d08ed322e60fe416381d70e6e303c0808cb6858f228447084a711aa191c2688517058d1ce61648611192619d4308861d0c42189403d873901f635a239cc8a1179e0a0c39c8e731b721cf612d8e028e73082c6dd85d111ad00a604e80288e6f03ec07a8c7a8e631cc462580fb180d1cc607a810119591c8622a88d68e330ac448247018e02113c21e8aec87ab00ac1ea413182620ba20cbc15f032d0c361d083a306191c5e0088f688e032bc421d8b0288fb1eb446c847d0032033208ac1150c55117e02c8788884f117c21346d3813603d405e46bb879e0302354cabf13791a868178eb681e3229443f807111c9017e02f80f0876b0f0c1da46918b663ff48d4443182f234fa014c029217e10c2341c75321f5116e22d847588ae11d2158c2b111e919862c1859d0e9246a2212c03112460ea2060c03104c6105406084248caf09448ea445b88b6115447540bd8ac2105405e465584a2177222dc8f508b6238a23fc58308fd193e22888f28c9b40047a446438c86244403789088c8701ac321439182a60e441c1424593b609144f44623929e01dc4ac461987fa2d1a302c0771621180e30189c306b626d2301c36106ce2b122fac5eb135a0d6c4dd45eb86c20d9c55e45c9831a376a2dacee70b6915ae2b58a7d0b9229aa2e9c5450c31170e2e1865e8b8b191c35645ad9a4e34e412a8c2c8b2f44fc4dd459589a2293452586470b261ab22c6cac116122b1a2b5c5cb0ba22cd211cc78f047114ee1318c228a73097c348451b8a8a3aca280c5cb0ba225b224dcfe119d10f4e27383d3093513d60b58b0289d313a4450807111a913a6036806b14190c7e323831e89932c4c2e48afe898b1e1c8c544bf9d7e1baa256c6490e02195a24bc35b1f3911fe0fe88bc88fb10bc87643d58ac60f52149c3a1052510c601485ac884b10542e242b784da0ada039c02700e501962b28064883715d4783440f80ce332a202c3670d750fae7bd887087b3300453c80f9081d0efe32783be87a718d42ae43bf898a193420243b3884612fa1c9c57114150e1e75886d286e30b2420d436d9dbe0c3e201830e8527151c2ab829286d7278c1dc89d0869705447be430f887640e2186c431004108762e4821c86130dd42b542f589a210ec1f542db933e278c09f89da85830d6c1b089b6852717ac1d18eb90041035635080d4848b0e9c4e8421d88aa180a083c06b07121aa408341bd8dfe12c47ec40fd98c2304407e8c7c836b46f423f417386b605ca0c2cfaf14f500fe01f8b2f1f662cca01fc03f13aa061457c8fa51f1e0d344b48aa520c22b4a0c2cb33030a2a947ab879f0e960dfc0da8679201e2c5426e86ea836b06f459881b512d2087457c8b3309c2061455282c106be0ecc58a421d836a25a40de8b31007e275410e853b0a722ccc25e84e90a020db458a837115a6164c8328aa4843b06f4598803f13aa10e41b990b9019e038407784a7164e11f483d85e520ce1dc47b5915b154a29a46ac834b06ca2b4a0dac03f13aa448c2808683007e2754891850102b206d407081bd16622be401f89d5224614040ac81b7036a129c16182911a7506f601f89d5037a129c7cb84790a0214ec25e821c837b03cc01f89d521a62c540c7851d22b242a44b484bd00da3adc5e180571a1500fe17a8af9037a25a412281bd12d2456417a8af906a20bd457c8b31007e129c53485dd0b960af431e83991c5500fe17a8af9037a25a4275916b16622ccc0de89690c8e40d43468b1508de164c01f8b26837b0bd457c8b330eea0d3456941af8112188a0c2c18505b62b4a0c2c18512d20c345978f51061106160d784a7037a06120d7c1af05660dd415f82bb144e29a40f68b3322ae13842f18bd2835f06bc14984a6861b0c3c4ea836106190c3e16d8ad3179606bc253430d8d462cca184c9d505eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2db45db8d5d06fa173c04680690b36343a1b5c9db15b200fc2028f3d06b10d2e4e88acf16361ccc58f42df913a23b44698f45118605740c08b55026e0b1e40d84a680df1a3421c851d026a04fc1a9806f0c7a0d4c163819507e50b1e0df82bb051f29ec83e8a6e837f2ec469883cf1a6504d647688fd11ee22cc2018519236217443ca8723082e0e941d38bc7094d0286020834b05be0282082c4bd004204d2050c34b031e403c28e804f008219d41b5810508da183c30d861f00420b1c0508341030e0a3a050c51d07e60284128846500da2ec45db8bbf177a2eec15f85670b021b943b086c70eb606fc2678bab04f22e5a050c13f00da02845db8a7b074e29ba09fc217163604fc58f42c7804223b447e8411094e0d04163834f11a6418420742c78f7222cc1c38353058e1242208c3b909be120c20e840e820b01042f084110c7a0412232d0a5164110460278410883b192c8258f5688233d2c207cf9111850dae4b785191f223d0c49f434ba01e013c020834b0bc210e423c846d0c360d042078411113a276c4e8836b13c60f6426f806d0806033c5de8b97134e10547fc441186820d8420e83d9019e104220ec8f70e6a234c5c4834f1165103e442891d12de25c409f8733126e0d3c4a5434b881e0d2a021c2bb00860cec697440fa01e11e48138129024e12e405a80c9019e103c1f583610823412476586fb1f95103e855891d12ee25bc4b2893706c20e9c8d885d10f161e543928f590e460c3c338841d12e2178c30643f9949a2b648d889f31ff50d2e1e583d106960fae85289e886970d841a58fcb09e627da1e8c91d12ee145c33283610f161e5c795870512963fec1a789368797221485284a681f30d84326404fa01e013c0c780f9203246541aa8343a3ba3e7401f428f834e3dfc1ec41059ad634e40828bc081f3013c80780f908f20b8c02284d520e503e6027900f008219d41a1846d0c3e03e4147834f0d720ca4804838704761b84696434183420d02147c64707963f241478f4d06aa162419488b517650f2e01083d1030e34ac7ce895b128613741e543d189aa0ece32390c9070b085401f40f98c8e0e1435c80f909c2475c38388b881f321f407c8874870b0e1427083b307970d6c7f943b38c8e475c464438590ee125c43e43438c8e178402284d521c90be623c8d8b204d0b7e23c8fce826b0ce419e813512be12da163c33b1f0d028615d8f88809f403c020804f0d1a13ac23c846d0141056e0ad834f052308544d88497007d056e10a803f13ba04fc4cc40719ef6224c03880f98a323d0a050cf4b00e202845aa919502b6067c05483d8814318f45e08d3901fe03e46168c950142068407ac05f030101c65a8821502ba2d54253406f832a4652028c519007d013e0208f7b201e14740288479025217840cf863d07e62f046b58d610796013a028c67500823dec3238f4d1f92403c028861f00de0d3c48691d7228901be7bd8f4b0c8e0d4c0ca806f00e20e1c07a82bb0dc221e44c740f59a5a0cb443c832880e3147431e83f31ae634e45e08d6105760f3c10b406f9ef60fac44490df112501462f0863d1a722f046b5810500e1010633a862500de010434685e1161a42944ac40418082189407a8050851701b45f541719f861e7c3a58e8a80c747744a940518c4a01bc33a805105be40d481385e101b613344c089bf00c611f2083c107137e46844dd410780ee05442f4803e81e3188c487405180de010430e8675050e0b3c164807b01e2403c274805081f703ec5ce40f1859e1894346806f0cea248432385e1201e018c4a984d50a2e1ab2037c0410c4a187433a806f01e203d6148804481e31a3406782b3050e0b3c16a82c901e20e2437d86ff1d961acc07a8361131a22744cf832d00d6041c07dc5e717b503d68248f4d131a350c44e40f1923a0d841c28f0b0df501be33a82b30c421894020828d059e0b2414880450d1a331c1b0832d07121bf437f8f3d06b2421c4858909122e0e1c1a140458a3a3a1c25e853480830b3c31286210c3a1844020804500dd03560a88361070a1bfc35981712345011628e868d0be6403c0228535097a3adc07880d505922ee40878bbf177a2e8c2d8803507660a0c5d640f185922ee45df8bbd1746108c53a89e3006a0d841428bb481ab2ee45df8bbb1746108c2cc895d14022722038c215094d0116022843480df19d4312806f0d1a24842f090a5142501be31286750c42010416a900f0bc22ee45dd806311c22bd42298afe80c716640804051806a2ef2027c2151395011621984b909fe14d2020c6250c42184415982c90082011427b8ed307f20b5402880f5009d014676983f90b421a340289173042a018a028c05100d601bc4b2405191da01c4442404580820b2431286210c3a1844159805105aa0114027c51d201e14d414584bd1d6e035407d8c90808b1474346900f0a6a12e421a804f081e011407d80f108462f3c7398db905061cf2028c0410c4a1844159805105aa403c07ac0f5051714743468535097212f421a8eb701aa190c64780d105f228ba07ac3d11146288c34690cd05f228147c8864281ab22a417c888680a3010431286210c220acc10582d501aa0f440288bcf194a0a2c07d900f11da0be489a889081ab19d4105862501aa369a028c67505aa082c0208625056617cc29383d1201e) (q (ReplayFast.packedGroup 6 0x16433a834d06a20e5c1cc838f0082040403f811b0d4a08540bf906115c1046e10a8ae123ca279a080c67502023e3c0df4107872e466c31e867500b20e3c80c834d020e085457089e706ce355a083c397233618f433a8059071e40641a681711aad01fe2ee82de80b301041c78059008a000c31e903506a20d3433a839700fe041c26a811b0b96251a08dc647042e164c3568517048a291a083c07f00820e3c02c8045000640d41a8834d0cea021c2e589492156199c3c587950e4a1cec08340458372045c02241078b96041c0e9803f16422b8c4f4845113fe0d9c59d846f1cad021e15c893680ff0164001903506a20d3433a839707320e3c0208527010e1a3480c807f08de252408d82c7007e01dc18f411b80060a2c346811b065501661a8834d0cea0e5c1cc838f00820d040a2821500b20f0c10b89490b960b7c31e91ed094d016628e852100b20d1c31e84d5094e0af40c38944857b18f412282bd1c31091610b8669133105161c78399072e19d41a08351069a01044a4814505be25dc571824520c23e3c55a42df8a3a148424284e30bc20e1c16f83c307d2085c24c9165034246348f48345092109165718a7b13d2172c1b382ec828b19d424681451f1e4294122434789c60e1c16f40598a3a063c74380591a15051624690a502890d061a8852720320d044a4919b0c7a0d1c01f86e3094e01dc8f68998868f134c28b83590b8a1e2c2c98f59042e410c2e585fb1c550c7e4ee831f13950d0680c8351069a25248cd834105170a2c53d4341a0320d342e582ed06820da41b38a8d15b2234c88b81a122990d0631e91ed11390bb631e8e5c8517145c24682170516469c40d42df8f1e121404b8091155a01641c942c78a2e134c1ac85c50f16164c7ac86b113922a7c56542bfa14a00fa15cd0a514f5041e31e81070eba25ba145c99f14f6085c2ca8f45147d04060808818828b18f44bd8107028a387a122c63d12f6252c49f814506ca387a11ac4a30d5d082e2c38d4083272ec4699820b19e1058e6978c2501fe2ed20a6c98106ce28220a4d0a5137d050657f80db137501265a788e08083010402441278292049a020c51d0a420e3c1a683970082063c743814d02c60504804410195d241844bd404180820e3c1cc839702020d441a6851d0a42064c24283871a9e46348f49037068a196452591f5133906fe0b88d4483270e5c804417f842a25d20b8cae906ce27ba080c34d0a3a402435f81011d0e058c0a0cd4f0372063c3ec91e921d2467c05682ec82030d341a8817f2012000c1c381410202191c0b884e11d16061c5e9877b231a150478985e31e7a40dc726866309e1061e27086471d1638645e981870ef505c61a6835102fe4024001838702820404242851d0a42353c8c691e9206e0d1432c821712162c044934101820206fa0a0c3870bc2138c242851d0a4205c40c9823a820308d40808141115215344594235933e0ae44c64141820205020dfc1071a89064e2b8916522ba18ec8c691e91d2606842e983450786128410b4107820e24720bfc17f028e4022080d0dd02022eca0c3cf3d0cc505c611d823507ce162c7644145910a0af449b414186ce234a080c2bd0201049e88e89a2820f0d9c4a5410180da085a058c347016103e68be879c81eb3cbc1ac40d18a2e432a050c25106a501be27083ec809f246c03b896c809319e4020c0490cea013c05089c5201e063c57a804112b2107c8ca813710362c32020c049009e19d402080a1138a2bfc8078af5031e147403784790c36238403680d1068203d41a78ac720c23e2c54c40f580f60e1c2e8865117c5034657f8af5161a0fcc79b406f8cea013c024806e8143012433a804f01422564346853708f211b457a8aff11c22c1c28c8421123e1c9a050c0490cea013c0a88aff214a2c342f0843908e611e4236860f15ea238458384df00da03441dc86bd0cb62d245df866b0e8101be85285e11619013e0248675009e1a3429b861b00de063c80c919506aa3894080406f8a6e191c293806f069e02845aa814f02ba03d403b89ab0dda268a07ac9bb157a1c7454840a1870a01dc28c89b9137e126c332406f8a6e295c29385370a3a01ec1a9863d032a0fcc1c280770ba2165c733404f8092010433a804f08f240d409385e101c201a606d89b9137e45a44dd404f8a3a012433a852100d2403c0c7806f01420d3c0a6804f030e191c7c3835502e1013e8e283550b12013c82b858d157a145456040a18cea0124034804100de063c807851d00f6028407a846d0c36008407c834106a60e1c0c381a70922050c0a5833b07fd03e61a9863d0d720ca4145810081eb01141aa91c48143191c86f88d680df403c323894d129e137486440698c8e012433a852700d20d3c07884e100de43244dd406f8c8e01dc4be8abc80d3191c02486750a4e01ec078806921be26ea034c52701e2191c28e852100ee25f455e8195020e138c8e481371dba1974836404f842a2a4a024c04f008219d42f9900f01421a3423c846d0c36187c0108049031e406482c841f232a0d5409b8145028242ac86588652109017e16388ec80931a3421c84eb0a3a1484037834f05be01248ca8b550682064c02f83d880930b7c1a582c106d603e403483f3211601240c980f507b101a60df82bf00d103e61d38b3b01f20912034cd531abe) (ReplayFast.packedGroup 6 0x3e3c8308a3882db061451c411b82c2266482c9019019e0d540b6807b0236129c0b88a7108960e0c37d87030e4a3dbc528417182c22a2c4cc411b82c2266482c80cf10021ffc80a80e314be00fc08d836d14e105b60b0853f1331058653d84d90c8e1b040d4871b06c20c2a0add151170100de20a8036828b09746f741419d6207aa074cd051af2099461740cb88e217bc072862b04fe0492045c46b01150316062845b11d2193c48240c588ea031459184531669013e8c58161075e0504074804f019639020a0c3af098904fe359874b0d4d04d62e481ac825f418454e41278c62132a08dc5110a1e00fa088c9b315ce01dc56a40f788ae03da083c3650dda12947f94105832604145d5820d19f904160c98209040e2eea080c4db02a21a3c7a740f788c22762078c4610e41035601e903081a33ac411d40c7861a401a062c0f3084d030e2ad82928163081439540ada2c2031a054c4870c81025e0fe840c812b03bc0109084810f113c46a40818a3e063c0708613034e030c350407f8d6a1c4434f407d98a209946ca407988ba115c57540719a520e6468b4069806a35e2031c2551c11017e2e88c80809331840248e2c80b7358c20a8d7880a32fcc5d0841517f9012620a8e268007000c8ed404581aa4692021d09d08c5010665f80f71c5d00664d08126800f31cc72c81031c41000e00380410006006402d8043197a1a32021d035129a253c29380f112b20114214835512a20ee421489510c8e3aec4ab82e300c5001e00381010092001c00c80030a4e14dc02f80510cca1e2c3ca8f590e76010c03480770bea3f0a034caff15ea10ac586405fa0320d5402886650f163d647c58fc31f822a62024c01900060d3c03d80070d1a149c762853708da3dd402480510cca1e543c887230e761d2c021805f15fe05b4583405f80ee191c8c8803e8087017c4dd400780b6006400180410a4e03c4003804280b7000c33c805b206a0064001852708f21784038814100d201dc03c407185f2016a034c0691389016e02d804280a3145c028405b82d20064001804100ce149c003804900fa01fc0a8807115fe0204563805b046a25f2040c01900062bfc1a7807b0ba2459c3ca872302da14cc583407f938a42bc4dd407d857e01e403b814880f34294586407182a213844fd405f937e10ac4dc405b80ee3cac56340599e2e1baa003c51d201e001a00cc0190085015e2e585d113b1006602f801900e2000c23c868d0bc202a41b0805900ae0df4162405780e2006423c868d0bc2017c0018041206a147402c8353204e3c548558ebd00ae033c16c80c901520d84033802100fe063403e878b0cce171c02d829b054a0a04115862880b712f425d849300b600ec0978d3f1de20c5202dc1a70102130a02cc07100be006423c868d000617840548361204e14740208521032a0d3c04382d500b60ca402c80c31a8a3c5419e84b7007212d405881050b7e450202cc34f032a069c01d80590676384c633826304be38ec2c28da480b7006400184790d1a178481390350a3a01042908f15032a12f425d84b5012e00e408880c3016201e415381f100b6025203cc039097a12ec082833900b601e4196831681530fac48e4097832a04940d38057007604bc1848d3e80fb3b2c7ac866f096212a40d984fb13c6100c4ed405f8032000c17c8678809f09242034043800619e200cc0030cf201c404b804f201e1a3423681010082010c21c810700be04dc29080030a3a1894307861b003218f427581e100fa02a41be405f8582017c06889e915c62cec399803e815305740c18303055609ac0d3818b058242ac1b58f4d070612c425486fb1efa42344f1407d804213ac28e80030082148415782ad00b609a413582491e82069c7d085090322021403e82e9064e16a203ec15d00fa060a00cc2c12156015c05491250032031412480ad238e069c140817902ea084c154837d06ee143431b91550c8a3cc2083c1070269010e0208071012e013c807868d08da0404294862508720d3c09a863d027e0b6c1b08043051d025e0018679009e1a3482c8041019e01c4033900f08da04047a58f8b156a2aac55082f5155d01fe5718acf15b20bd456e404f80fe025c03880410582013c4a58f671239013e1608067009d041e16082db07f2123c15d8a6f0e6629d204bc003012e19e206ad1b30df9025e04b819500e2147402080670a42403c685811b069e0f2c04382bb07a203541f540978a3a0104003900f120101c600180970d1a040465e807082031a34275851d00823e0c5e3878f07d23bda038c0970d1a040400186790a6e11b47bd815b00e1025e00180970cf211e481385e1099a0eca04bc1070202191c28e8003008219e4807809706a60b5c0a284e30f1e17847a68091209a183c1aa805b055d05163238f4d06c20a42083c51d0006010429081950cf2403c6858107023712142f0862508da183c0589140820f01040ca851d000619e4807834f1d0640fc0d341018006063c080901906aa19e4807919506850406001867905f201fe28e80030082001c807867880b312ac1fb4007831e001c00b8d0a800f063c6858717000e005402b86a0809f3f541c181bd1e99000e02c834d0cea0e3c020810700fe000c022863d0202000c0278ae113ce0d9c2bf404f8a4e4294027410192f642945a2407f820e))) (q (ReplayFast.packedGroup 6 0xe5c4a48d4c81bb383c63182551be1035e001867681931c4c66d40ab869a02aa061c351069a006a005c34d001501662e58818804341dc72a400b8042002c1ca894906a21c7c011402186a2008c00589490bf9002e02c80210a7a25241a880231e22154444b800b23a2006c1688b70817303241328e2b04be032203dc4fd0a0a069a02cc94901ad00864a483510046008402c85aa80bf17442e58ad680b32524010805f00f60e6402c407b86a21964011405f86a2008c1ca85fc8043017c010807b06a20e544a4802316e23c442a18351095e006a03dc021072a01ea010c3510046252405c80c305120a1c7688003004102e61a880dd05120a1c76882d1017103761a8894900460374071c1a1065503761a8802305e22dec06e8e3104c62de400d8c3481bb0d440118cd916a6098c00d8c128187030c0d080cd1c2e099462a40cd84be1b62061c6e905e1017e1a880c300be033403dc94900f503365bf8b7d0035017e1a880231292030c0368397019a03240d0805f1b45033612f82651c550326640826118bd01b62d48e19034201b2061c3950732395205cc003237a06d400a8cfa81173864036c53918dd008616891bd036a00546a4401f8596086200dced1014a067c0d286c2802b006c00a801f0882112c59a401f8e32006e8c7801b08921134479401ba31e23bc2308b28802b2cf415884571655003600680211086008400680150f8e01b40e381cd0fb2144c10590ce802b0084006806d0fb2071c0e68f83106e082c799400d80da007c006801b002a022c05c83551e963ecc2e680c30fae40643e140c38fa6460c3f540b980da3f540aa408b9e8e01b2040c15d063501b60108003107601b41b0835f06b61f9440a86b9105101b64298f9d10d5017e1778cea804300841c7839906a2072c0e4805f0e5a0aa202fc021072e0e641a880230396071c32c405983421b7a010d1c106a215642aa85490c76177c1a880230396071c6c9401d8192008a00bc34f0045003e01080c300be00741cf8bc72042139435f80cd0102144c00787af0fb620c43e4806d0201003e00e839f178e017c35f80b901023e043ac86ab001e005c81084e5012200847bd87bd0fba1e9c02c91fe80bf1bdc010c05f0116033405c801d0042408435f84bd045e020406d87dd01da1fa2045c01d0116008202fc01d073e2f1c00e86bf019a007434080dd00be408202dc05b185d017e00e839f001e153c2a38017099a139404880c50b4e12047368e6517ee10bc5ea83cf0bc61ec4423884d0586017a06ec0cd0d02151c2a985d9003a20f44198841200a1c2424040cd81ba007435f80cd0101037605c8f810e9e3cf400e839f178e03741a8802323621f2a06ec01d0a3e02e41cf80dd0ea20c4424e8137027d03767c080b881af0d44011807b073203a2066c01d0a3e154c2ab834d0cbe295205cc01d0a3e0e7c188849d026e1afc43685132042139442784bd178e1f540108f730a5e1fb4036822f0f750076001801d0aae151c31c815680bf1a0c10e401d80be007488d8080803b017c3da80d706a2008c2ab85470c72003c2a9801d10aa03342ef80b91901035e1a880230ba2215202fc3510aa6151c02f85db0cee201c2ab85470c7239e202fc6f700420e8c234805f01ae129c81987b281af361c289845d13e9017e1a880230aae151c31c800f0aa600743d880cd0bbe211c05c805e808301046424081888a21b203dc3510656008a02cc02107460e8418c80cf001e005c048839f0fba01b422e8f8d02122edc3ef861b082a2ef2011c0230102016403d8513149e3ecc526407b869a01ec7a38058810301647d9899e804701642e680d70236038c309802301023f4c815408181c6035c08d80230f821efc040402381ae046c07185af0c26051c0a187c10f7e008c0cc8165124a03741db40e381e60d4c08780f300f6038c1bc901901e9043e0718059230605ac439892f08961be449b40f59e962492079c0e301ae046c554816081a7063c868802101a5038e2e6805881bb3d5c3ce8f3d1e5a016206bc77d00b1034607180c680b3000c53f80f3021e03d4499817501a2019c09b84e1029e05940b78059147503460878165147605d409b80d12142046a068c1651476200c40280d11162057c74b80f5126605d42d784e10c26467c06e80d706aa047c159838d097e01ea0bac0d11162063c07a893310062014535810f02be059474b8a3b1b0a1924834811a821f3a1c1aa80f5238a24ca07ac0d11162200c402810f031e405482c8d8114d6298406780e3023629cc18787271d5210aa079c0f31335034607a807b01a229247e48a7e81eb05d451d80f5126603448308a4882eb3e3c08740f581a229240ba899b15523e3c08d8a3b01ea3f120bac0d1149229fc3778a3b0eaa046c8dd835882e3063420540d181a224cc0b89171021f043c4cd417194fe05c40cd899a82e303447ba8932821f29fc079c07714d503460b480f314fe0d3403d8171133605d44588a3b1252046c270864902a605a41a683290dd601ec3c29041113e1c14033806b00da04dc256876d021e298478c82b314fa169406841759f1e01ec53f86b91f9229220b8c3611266471453f416d86ce294c7e141618f821efc069411b8236000c53b411b823605844cc86b902d9046e523811b126205c40b9807a82e3046c49881611332) (q (ReplayFast.packedGroup 6 0xc8a08083011202e448c90a513ca049406c8d84816f00340d38439045e01bc04c8111018e066400189cd0876473c127409980de001c21c81870332069c001822f01321c0457880e508a2048c08380e5055610d42c780ad0c5a087c0d8409980de001c21c8003045e0264083843f23a62c0a04cc06f000e10e40d385c7045e026431680ad800619ea04cc0030b220c4c588406f800e10e40d3800d045e031c0378099089e115421e8439015a04444e791d313c102b6227845508722c148e98af2813301bc227843d001a069c21c80c70332171c1178099015a036c8e78b06815b26f406f89b88133003406381110132136c7534099824a04a407289c901122452037c00d034e10e406381990b8e01bc04c8fa90f2a3dbc7f2891303aa04944e380e50886274a04cc22f0222036c57f406f801a069c21c80c7033201bc09289d9045e0394001811104a101be00681a70872031c0cc822f024a0394037811104b501be0068439018e08bc12f4007800e08bc04c806f0332069c00b85ef0bc610e488a80ad15fa473c07840ad8872171c08880ad01ee02da056c5750aee000c21c800d01a203141fa877d007d0266037822f000e000c1258afb02d63d2c553406f800e17bc21c8003015a041c22c84510bde16dc2f1856d222a14642ba8577034e171c0068003045e09a457888dd0cce06bc1fa80c70f2a255458880990e7601ba056c0070bde178c21c8199034e171c117845508ae005c7d4878b1eb2473c0dd40078bc610e40d385c7001a08bc00b8007015a03f422b843d11b2459c063878b0d5244b207ec0ad0872003457b844b11ae3ea4063878b13763d642f58670815b10e4056843d089602de0068fa90f163d64338914706b6031c46440ad816e2b4428980ac816f044421c800d08ae14440568067935e031c4654007802e09942f18199034e171c001822f020e181c304800700ce2c0c56d8519015b0d6c55b400788720034001824b15aa2bec063835b11e619c400387a50c7e1c1407e81030701019e00180170bc610e40cc81a7001a08bc220840304d21c0456188dd0a32031c4e0818d13f2019c067842d016d019e00189c1001a048c056806712aa04d40d68151093e3a6a134c0170b8e044400191670f163d64338835506b6233c86b89b284cb16dc2f9854b0be106ee46f81bb11a1098600182650222098423084491129099e001898902222852132c2651606113446e426588c2112446c4261849e1134124425f9b3e097a12dc00304a2096c12fc24b087e093a12dcb0508922bda128c107160a2bf2127c00313be0444581424b8006275c0888afa8493000c44c811111b9085e19f8216848f000c33f81f6847737d4723825d18d506a60f682cd05550356006848b0a0e142405980d701aa0fdc2d48487029d044666981108243051c2ae411186c204447a3800307061bf479e8653002e46c459b41119e8e06a40018110815b0224056812083eb057c006818703ea042207cc0f91f8908162b08583040a167206ecde301ba097462940c781c2031a09fc23b027d091609f824512ea091c8c189e6848f144c5a28f7b1616293c1a68ae0848b08ec8c187550a4e08d47d98f4713dd08ee7d9897a846b2bf41fe8b128037094400d41df84a2077a011c2510a35003e007802280bb094402e40cb8196008a0a0c251028108be1a88022844b0dc4011421d84a21a1a10cc2511dd5085e128866c842b094475541098212008a106c2510b4102a612880a88413094420d420784a23c320fec251044907c612886d683d7094477441e196b6008a0ecc251216507566de802283a7094488241cd84a242d20e5c25120d9072612886b6838f094476941bf84a23b420dec2511d0106d613d80228357075401141a784ee008a0cdc2710045066613f8022832709e4011419184d6008a0c5c2730045062613a8022830f09b4011418584d2008a0bfc24b004505d6133802282df0924011416d84a207620b0c5d50045057e164802282af09442ef415584a2093a0a7c2810045050e2eb8022827f000c083cb35020e0dfc30c4107829e25e40a18023069e2b9409f91831032041c5a3413f961e050c011834f15ca0d6c09f89ea829f050c011834f15ca2c3c1ad91c5168d050e0a1814f1f1627aa0a7cb471ef62c3a0a1c0a1028627ac40c8b0f06f2435c48282bb2199050e40c8b0f06ba04fe3298b4681c70d440718022809f06340b6400f801e013a09cc00f0d41046e00783be821f003c1fd4109801e12ca080c00f05c1036600780d881e7003c3c340ed801e3e1a06bc00f1e8102e60078eae80fb06247d3825b00f902ae5b285b8814f02e461e409993ca01dc5a1407185d616a202fc2470045016633e86de80af06ac664403587320acc1a88023185e341412c8070803f0ad44b5400b803e035c01a800b063a04e2005c34d003e026407683510016252401181d7043203ca01ac0ed06a2008c01a80a706a2008c0768059069a017c001856b0132002c10c80ab218e0c8c02b91bf14521402053c351004603b41a6805f00b20b9406b801f01320e6c1aa8101047a0ccc1b986f5014e015a080c351004637e412b8e1a81eb14ec69640f38e2a095c12e8c5e803f002c079834d06a2007a079c351004600d40764099801603b41a68351216600241a88023231a0262076c9491af2) (ReplayFast.packedGroup 6 0x37206fc00301b6220c06c88cf0142418445f8f8f11320d9c06ed1c5120d036e00180d909ce051c06d834d0ff2233c44c8f450eaa22fa06dc14709ce09240508525031e406419e81ca81b3000c117801711ba233c7e4890681ab08640c540958d26066a011c0950b7a08bc1a682b70046055c10a85790aee087406a85c30052068c76190ad218d035604a82b71a9d02ae0e081c3038a370a04ac0d5012a08bc05580090b5902ae04a80d507ae08ba04ac0d5012a0d341374095845e025413e819f034a121c055808e812b431404a8d4e81af420c2fe822e81ab08bc1698654819314f4265401b80360642054c0a9000d031e0ef8184814712440a740958412001a047c207000d023612b8690810b080c33040638c6218ea004c009016e470c31a80030cf6018a004c0b7014207c40518211011e07640048693039a0f1c19d8095018a0ca2031c08d0432018c04280dd028a02343498219010a37a40e281f1014608a410881f903b200f40e680c917c63734714812d079e014c2b180730ead018e063826300c5031e62882571905031625d8fb8816f028c10c8397011a02ce6178d7904c634ea051c219011a026607a8d4c812b126431e408f8d26028a046c023238502160f88c5d18aa08a41088c5b010a3102043c22700c102161d68693173604ac62c40838d0235e2026c0ff0175007e00f8886808742fc73e403b85fe18d40998047036d00a61058cd4803f0444450400f8006254c20c8954800f020c003860b0c120212003c01f000e061c0d3800f05fa0bec154400f800e003c1178043045e001c0148635001e000c33d803a80870ce41be403b802e0132014c01f000e020c0a18187034e00341178109008e1ca40fa81ef064d006600c88aa800f001c04180430c3606d40fb4007810e020c0218617001e001c0c381b50332069c11780170076051c046808f10f200a2047c61b08ce01ba046c1790c7a386201dc017010e020c02186170c1617cc0078187036a06640d3822f011a00ec8a0808f03f202540488d33184233c43658d36812b045c15681a906f9023e01d8d9b1a7d02360438043034e34b400b80830c2e003c0c381b50332069c117802910f20cb2014c22f06fa00646cc8bdf18ae379c70e81630051021e11781a7033206d40c3800f0106010c00b808d0c36185c30585f3010d02360ce861b0c2e182c0069141012a0264047847708e2045c69f9113055a0aac06a817b01ae02cc281808d07e1023e04c803b0c36023c0a391b6813300ec21881791b35025601d8095022605e410d82a90556045c82683ef07c60df4182830721350256387801906fa3512043c105178635f46948697185d02160038d6c8107000c11786811e0235fa03cc149121d01be133806f02221064509406f8832261a033c01906fa3982026c0191cc1003e007804d23c6005c7c582ea809b003c0da81a7000608bc02186170c36005c7c5907705d23db409890db032e24f415080ef08f6464c02683251ca9013619482368087001c6b68003045e19ea007c22f015a010c07780e70b76001c0da8199045e019c0b0804d001e005c2928f8b06522e3c037400f81ce03ac00681591f16035c7ef81830302003c04a404d81de039c2dd80eb0a4a003425a84bd1eee3e2c037832902fa035c27384ed1fbe0ec4026809480df1b7c72a86330d11019e07780e10006439a021c22f201a4164194801f845e000c7cf4015a0b20ca2007c085064d001e0c381a7000608bc003806f001e019c03c80830496005c56a801f165200542238161162e021c07580e70812010c01f90a506b225ac3c591831eb23d5c5534043828614940c7800d00860402043c003055a41641bd896b20c22a9a00fc24b000610e474e80ef162e0ab482c835b06f6007c1c88aa68107019c03c806f000623ca03cc067001e04440378079010e020c449408788963ecc596408380ce003c03785c71f521e2c3ca8f591ede3f9443e91831eae22e203cc007087201e40778433048610d203cc067001e04447d989da80cf003c088806f000e10e403c808308ae14440338e9d002e14b44464067810610f422b800f022201bc21c81a70b8e003444a801700ce3ea43ca8f6f1fca21fc8c180f91175020e007806f0b8e000c0418519002e233c333878b1eb245bc4834083802e000c22c81070882003c0418adb06b63e7459f408380f2003c08880031fa226cc1ad8f9d13d901e6007811100de001c0c381a7000601e404184530882273458e801701de2b34156905906f604bc4b0408380de003c0018079000e061c0d3822f049223a421d801711f2233c07782ad20b20dec4419061117d01e60888457087a113c4728891002e03bc463905902e621ea007c06f000608bc03c800f0bda115c043400f80f208bc001800700de020c0a185c7001e23742208b031fa218144e0400f845e000c041843908ae10f428888d91d6a42540678401045e3f44447800d002e23147d4878b1d9646248358483116e129c08d800e80f308bc001800700de020c21c85c715f6235c289807908962bdc84a8fd1080226ec00b8abd1d4e127c8f340838106026446e8459020d026622b845511bd020e57d80f115f901be001822f00de020c57d806f010610e40d3800d0006044406389d68107026403780070872061c0cc81a7016e04a400680c70222)))) (q (q (ReplayFast.packedGroup 6 0x15c03881a1069a3c442a8918d0a8607ac031839b033e170405a802900220bf415781150015018e1c5836f00c501c605480b3071601c2054c34d0c7a4634242851f0152002436a803700f502ce1a680570166068c1cd832b037a07248638155028247e476140b380ae0e6c19591bf218d02be7258e451ca232c463886d317d902b602b80b28107015c6bf404580ae3952010c007001a015c0c2833b053a0a5414d816f0042189c0a5813906fa011402b80371afd00860038057053a189c14d8295030a00841be808305f6091a041c00700ae189c022c70f023a394c041402180ae41641bd918100420112054c1550c6606fc05740a780ae35e200cc00700ae00dc112801f029e189c14f90590031029602b80188147015c0fb409980ae354204acc830bfe31fa02bc0ad072e420c117809500ae16140d08098812b0254056908301c6015a04ac0230159015e0568397210608bc05180951a9e43cc02b40a3815a0e5c841822f012a353c19580570bfa2dc431a88970916030a04ac0091a9d02460458ec6811f18d431e81671dba1394048408b82663612041c98b0222285a040c0c9063501de2898111113a19943ca8f6f098e276a03ac007022203644db8e390cca1e2c3c886f10dce0ccc179823d039e0782036c0a1000d01ae03b824a80372c347d78a92802314f40528011042e170400d82fb05fa414c29181da80c30534088835b12fd004e0098d50805300a40d08c2c802702b4009822f072e0d34841806b00da01d4051808b0daa01840df856f09124274344407580da01ac8418397045e0024038406d845e08c40359083069a0e5c117801300da463478880d680273bec056822f072e0d34841806b0a7a004c06380a7171a006a009c0ad00d6420c1cb822f0cb215cc0f585f680230044009911102a90136013804c80e3393c63782631c31018603082f080d718540054063886e01c2015c5610bfe160c029802b079e08143af87610ec61b34385869503d20ea41d5807502a6104c7f64061819a07fa02dc0a9157100fe08f83d901a500de02c806b065a0ca40f684950c7a000c0d0814b006e16141d681dd0cf6016c01f403780d60164194863d0296068419681ed00c2007c0068037000e15d487980a107ae018c27c824d00e703cc18d403780d6000c02c81a1065a07e4030801f0c7a123424a832b0cf600dc6bc406b80c2007c8c6822f016e0684117808f065501868c68ab9034201841178395016e0caa030c1a1231a2ae402c84950c7a000c340832d0296018407481f90d0212340418037985e358c01b8d0480c30ca40f68681075a07740418c2f1ac6105401f40598c7a12545e340458006016201fcd631aea2f0c1e48d14803f007c001815f05a60b3c030803f03a2285450c8fbf142500fe01f804480c30b3c169815f003e00fc03080030cf636bc0e88a151f662862030c2d3059e0cb47c182cf05a6057c196832700c202845e3857b028e147c0ca837507a642741a44061859e0b4c196814705060a1416782d302be0cb427380a121e20cfc318805c807f00fc030815f059e0b4c00181d703a607c40e385f300d619ec7348c850ece39e2035c0030cf6382a030c15f059e05b42a2820d00c20b4c14282830f46017425d8bd7065901761938081065900fe0af82cf03ae074c0f88061038e07f403982831c9e352c6a38d0d02562eca00fc03f003e057c0e880459a0a0b4c056403f859e057c022801f05aa01740698f210e063dbc74484c7007d017628f805c808b0b4c03582d50492057c022824a80d70b5406982d3059e033c0b4832d059e057c00f80cf00d6074404a818f06f2414c06d835f1b4a01845f340db86f20034001813d01da2ac2067c8c1031e000c15990cd20a624ea00fc003003e0b3c1698267031e0acc8669053140d02560af82d30141007e16a80d3059e025400f80ef019e057c159810b234a3d84861844b1449007e04a80cf02220b540af82d3059e0acc00f810b1309025616782d5012a034c0dc811105660e243818f6f098e261204ac35505660f7a039c50b0476128403988a701f501ce03980950942142c06d80dd04ba371414686d319550376621820f03e231ba06dc07302560256250850b01b6097404a8df281b71284285809518d101ce250850b1bee31b40e188a7012a03ec72183cf0ac6393c27b81cd03f2083c6718dd300a61d5c36780730e1604ec1ea40d981b209044e28363153103661208ac68173117c05c40d381a6036435c80db01bd0366069834d01b203747d988c281bb03647a58fb311c1036e06c8f2d0f221d2c06c80d3069a04448dc88e081a7036406d80dd01a60d9c0c683350a2619943c587951d963d647b7866f0ce212c425184a90bc606cc29884fb019e108c21c8401086622ea069c0db01c2039443a888b01ba036400690a502e6129c06988b681cb036c070888b01b240641aa86a31185038606e8fc5066a1e74279891e81b7037406d80d901c23ecc06c817311c1038606c85131f66293c44291831139036e7c780db094e1d5406c80dd01be0d9c66886a31109037e06c8fb31139037606c8fb311a5036e3be80d98006036406d84a706b21e2c7ac80dd119e02847e288bf1f1e226454f890681bb036c2538003069a237412481f30d7222fa06dc00301b6220c06f834d11ba092435c88bf06be) (q (ReplayFast.packedGroup 6 0x5c00480571afe35e45e18d0503ee15a483b809105ee0bf42b78d1508fe35d2000c0571a0a00e40018057000234a201cc0571a75000604c801d0106001c00b800900ae2f0c0fb846720ee0bdc17e8d151af215a486a86c51dc2000489d4037800e002400180571c162ffc7178c85006239e2019c00300ae37ea018c09d0ce6008604e804c803f31848998e2c803b005c05040158006015c00a401b8d76381200bc0571afe005c0018057041201a2005c2dd0015004e117800300ae01a413e80131aa1005613e80688013015c0048d50801f000c02b8069045d00260048a8f001e08bc009c3950025003e004800f02322a3c00e80138006015c694801b1a09003e0098083002a007c19683010012069402b8a8f1a0a000c6948635008e00e4007822d1a76094c00b808e803f002402b8a8f0026020c00a8d05000634a41929077045a005c00dc2531a7500560048057151e003c0fb40138012020c547800f00ae004c01d81f68027004c193817702fa00245478039001e015c68281f716ea2ddc17e830108be3454265809307860f941dd83e31aea44bc6b68c9704c20192009c00901062a3c007800300ae07e41168233064234a469d8d7519ae34140fb803304a6408c83b80070d8a0cbc1f08d7880130024008c057185d003600180570019003e001805702f20684007832d045e0e54043807e801f000c02b822d044e003603f80108013000c05a8009001e08bc003814f01323c6c00180b5001e001c004814f013208b4041822f001a0cb431e817d090a43c428f878f1b0a01ec31880b8801f015c05a8009000601fc00f80570012000c05a807d02b6002c02d800f04b23412008c007029d003e00180571c1500260088057114e08ac05a803d001e001c00486d11de6157c69d8d791aea358c2d985ff0d09004600180571a51002645380b5044e0022007c6570159002600180571c3637ec12a8007029e39441158e4b0bfe002436887671c89002672885610bfe16cc0fc82131baa160c042808d07863b946fe40038012017c01080032032003c004822f0061003e0108589000700840088009045e000c00a80570c063982001c0110036000c31e848d0b9a091400780030b9a008400d863d0a260034009815d230e355406940138a260444004800702ea015c486866506b63cc43ca8e211cbe128c7b786010a55000e00781110042004400181071366044400189ed06b6004c3f7401580120614003819102ea015c00a8e788037003c088802100ae000c00d89a513660d5c1728e3720ee015c730401b801e3ecc289800902ea08bc03a8076802713cc004800702ea08f402b835b1c42397c19b85f90de61e74338400f806e006c28f84850026003c0088009000e08bc02b80411532010c0228aff0992416c5c884cd09ae136c57a89591f062f1c090815d07b6049a022c4c91cdd010e22a8afe80833ecc00940378022002411780030469006e009801100120614003819102ea08bc02b863d1cf200547d98b12802b37042b48c851c5e17fc2fc86011cea39ec738829f197e010404d801503f247ec1de4013801208bc001801312aa2b0c0078a950022041c11e8b1109c2013c5e989c10bca13d2009c009045e000c0109019162201ac4e0400f804200241178003001e2b0c009895520322c4437789c0801f003c009c16905ee0044004800702ea08bc02b8329002601147288e1b1c9641dc2ff8e3505ca2b12007c2f7001208bc007801b1f5e256200dc0210012061411790190036147c0a383d30149003e17b8021001208bc246800f203218f401b400f8a1e1234008800902ea08bc006813f1282003c0b8843908c2112403c80d301a22542010c0210c7a020a018c32901310086004822f02ea008414d851f00220644009803f04660cb40868120803300c43b28edb0175005601780428023006400a8f83002217cc0048185000e06440ba822f00ae0cb419481f903da0bdc73c8c851b82378402a8881053e1b1473d86cd03c9005600c8011001206140038175045e015c00a804b05ee2e4c7178e791b8215a402e829f052e189c3158e7b1bc210e404b81fb17fe08cc037405d80ae00240c88c85030a370401780071cf215a45ca81751c5e08bc65f80410136034c05d869b0d92447c0fc83bd03f60cb40be80891bc2032c04f4055997e38bc0208de100aa078a025c011002a0064004822f006f015c0334015801208bc0c780372016005201bc525001205fc0038175045e003402b800305360a7c075829701de4064313832d0652168c2d2859f021e059427783c10101006631e8009000e05d402b804b0c4e0a6414e8011006e05bc0c28191045e147c00c808b001a031476e863100ba08e40394019801206140c8822f20ee0064194404b802200dc2b78eed00ae00240c281f6805318f41e2832d00960c9c5e3815d07ba3be2008c013002200240c2800702ea08bc02b8627053e0a6408e82370372018471f40118012001c0ba8057053a004c3134009801200442de8083003e2ae2008c08300ae0044004801f0052018c038833f048d01c602b8009050e1a4c27b80d5044607f411080ae80c7002484180a08053420c004c0830012015c008c0371aa100260418009002200a4050401180460042014c33f014500461a68071016a3c442a1918d03d6004410b80288023) (ReplayFast.packedGroup 4 0x27476b839d00a604b4002401f8336064c003800300ae07e41148031005a009c01f8def0092007c76b403f8006015c07f802b1b8e37746eb809d017900ae003800300ae00ec6ff802b1c0900ee013803a805b001c004800300ae2f745d48051005a02fa018c229035600dc2be819b0012000c02b803117ba2f945ec8bfb0b6615842ff83b5010900c60cd8057006234ea00fc057000637bc00386991dc2007a018c2290006015c01f80311c0900fe07f800300ae15842ff803f0062371a01fc0271dea02c201ec01b003a00040cd8193000e0264004800300ae2e846288c8318c231142d98201007a08a404a8c7f0ac200ac0428ef518e900f600e80010326066c02b8c6100122e8400d8c450402001c6418b4d013200dc368802918ea00ac63f401b8132007400080370326001c001805704220c9c8e182f705fa0c0c317801b18a2320c60c8c7318ca16cc198812d05ce1b6c11f401b81320004108801d006e472c01286d10336064c004803900360a8c01f4039800e0024001805717ba00e45fe401b8132007400080370422472c01286d10336064c003800300ae00f45c28e091bde37fc01480ff003500f604e803b1c5a39dc2da80208077027489d80bf0dba012434e8020806f066c0c980368073014405f4001803a00040c480070132))) (q (q (ReplayFast.packedGroup 3 0xc002801700fa00245ff8bd1092a00bc01c40178012015c5e18057003a066c7ca801d0336001c00081370006015c6bf8d291a76125404e8d63018200641e690c0800f029c002c01700d90006004800300ae007400380010336006c01e800517fa38247168ddf00420804029869b0d321a2c77084c103cd001601e801b0132007400080370336064c003800300ae007c36891cb238600b40128635000a03fc0158b831b8e375c014809d017a3772015c01d000e00040c9819b003600f404c801f0da200b401b91cb004a470c31a80050006015c100803b00562e140144005800602ac02b8def19c201247138dcf1c22) (ReplayFast.packedGroup 2 0x1e0098000800b00d400640018002068402b8c2f0002015c00284951afd001602b8d7f00ae358c02b80010342000c002801700fa001c2b384150012109404e8d288013015c00081a10006005c02c8009004e00340038137079e0f3400c8e051eca37ea00cc4151dae1a6c38690c10ec9002602b80010342)) (q (ReplayFast.packedGroup 1 0x2c007800080170004117800b03a500360038001045e015c01982551c35001e000822f000e00540084009804602b2003c00100ae001c006839518e1) (ReplayFast.packedGroup 0 0x30002001c05a8005000e02d4000822f00160e54004400b801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22831 : (runProg 6 (evenMask 217) (s22831,get4 s22831 0) p22831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s22831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4348,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z995,Z5323,Z995,Z995⟩,⟨Z1890,(R (R Z6885 u16 16) u80 80),Z1890,Z1890⟩,⟨Z2856,Z7618,Z2856,Z2856⟩⟩,⟨⟨Z179,Z4745,Z179,Z179⟩,⟨Z1144,(R Z5503 u124 124),Z1144,Z1144⟩,⟨(R Z2101 u102 102),(R Z7032 u58 58),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z366,Z4890,Z366,Z366⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,⟨(R u109 Z2317 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3617⟩,⟨⟨(R Z613 u80 80),Z5198,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6348 u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),Z7399,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1026,Z5386,Z1026,Z1026⟩,⟨Z1996,(R (R Z6920 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2884,(R Z7666 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z221 65),Z4789,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1191 87),(R Z5677 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2212 43),Z7077,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3382⟩,⟨⟨(R Z401 u80 80),Z4942,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1447,(R Z5804 u124 124),Z1447,Z1447⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7327 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3675⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z5247,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6730 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2666,(R Z7433 u64 64),Z2666,Z2666⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4576,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u23 23),Z5454,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2053,Z6947,Z2053,Z2053⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7749 u28 28),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z273 u14 14),Z4845,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1220,Z5711,Z1220,Z1220⟩,⟨(R u107 Z2234 107),(R (R Z7173 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465⟩,⟨⟨(R u78 Z486 78),Z5002,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u94 Z1498 94),(R Z5847 u124 124),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u113 Z2506 113),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5272,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R (R Z6777 u16 16) u58 58) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R (R Z7488 u58 58) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5476,Z1108,Z1108⟩,⟨Z2069,(R Z6981 u64 64),Z2069,Z2069⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R Z7817 u58 58) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4865 u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1247,Z5739,Z1247,Z1247⟩,⟨(R u43 Z2252 43),(R Z7237 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3545⟩,⟨⟨(R u107 Z554 107),Z5024,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1582 63),(R (R Z6244 u16 16) u80 80),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2523 49),(R (R (R Z7381 u16 16) u58 58) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3794⟩,⟨⟨Z936,Z5294,Z936,Z936⟩,⟨Z1869,Z6824,Z1869,Z1869⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7566 u58 58) u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4360 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,Z5363,Z1002,Z1002⟩,⟨(R Z1939 u102 102),Z6895,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2868,(R Z7629 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z185,Z4769,Z185,Z185⟩,⟨(R u87 Z1178 87),Z5658,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3321⟩,⟨⟨(R Z375 u16 16),Z4921,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1394,Z5774,Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R (R Z7308 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3632⟩,⟨⟨(R Z617 u80 80),Z5203,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6532 u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),Z7408,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4534,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z5392 u102 102),Z1030,Z1030⟩,⟨(R Z2020 u47 47),(R (R Z6927 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2889,Z7678,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z231 65),(R Z4796 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1196 87),(R Z5683 u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2217 43),Z7090,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3397⟩,⟨⟨(R Z405 u80 80),Z4956,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5818 u102 102),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3683⟩,⟨⟨Z724,(R Z5255 u124 124),Z724,Z724⟩,⟨Z1754,(R Z6763 u64 64),Z1754,Z1754⟩,⟨(R Z2676 u124 124),(R Z7448 u28 28),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1071 87),Z5459,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2057,(R Z6961 u28 28),Z2057,Z2057⟩,⟨(R u43 Z3009 43),(R (R Z7761 u28 28) u58 58),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4851 u102 102),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1231 87),(R Z5717 u102 102),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2240 107),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3491⟩,⟨⟨Z500,Z5008,Z500,Z500⟩,⟨Z1518,(R (R Z5965 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u113 Z2510 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5278,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R Z6783 u28 28),Z1849,Z1849⟩,⟨(R u62 Z2748 62),(R Z7502 u28 28),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4084⟩⟩,⟨⟨⟨Z148,Z4696,Z148,Z148⟩,⟨(R u94 Z1126 94),(R Z5482 u102 102),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2081,(R Z6994 u28 28),Z2081,Z2081⟩,⟨(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R (R Z7832 u58 58) u64 64),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u87 Z342 87),Z4871,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1301 u90 90),(R Z5747 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2273 107),(R Z7271 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3572⟩,⟨⟨Z565,(R Z5030 u102 102),Z565,Z565⟩,⟨(R u63 Z1591 63),(R (R Z6252 u16 16) u80 80),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2529 49),(R (R Z7385 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3811⟩,⟨⟨Z960,(R Z5300 u124 124),Z960,Z960⟩,⟨Z1876,(R Z6844 u28 28),Z1876,Z1876⟩,⟨Z2816,Z7571,Z2816,Z2816⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,Z5375,Z1017,Z1017⟩,⟨Z1959,(R Z6900 u64 64),Z1959,Z1959⟩,⟨Z2875,(R Z7642 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z189,Z4775,Z189,Z189⟩,⟨(R u87 Z1182 87),(R Z5664 u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2177,(R (R Z7063 u16 16) u80 80),Z2177,Z2177⟩,Z3351⟩,⟨⟨Z380,Z4928,Z380,Z380⟩,⟨Z1407,(R Z5780 u124 124),Z1407,Z1407⟩,⟨(R u45 Z2331 45),(R (R Z7316 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3641⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5212,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1656,(R Z6700 u64 64),Z1656,Z1656⟩,⟨Z2628,Z7419,Z2628,Z2628⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4556,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1034,(R Z5412 u124 124),Z1034,Z1034⟩,⟨Z2044,Z6933,Z2044,Z2044⟩,⟨(R u113 Z2921 113),(R Z7693 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4808,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1200 87),Z5693,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2224 43),(R (R Z7136 u28 28) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3433⟩,⟨⟨(R u65 Z446 65),Z4960,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1477,(R Z5824 u102 102),Z1477,Z1477⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7336 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3691⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5262,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1778 u102 102),(R (R Z6767 u16 16) u80 80),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2682 49),(R Z7467 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4624 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5465 u102 102),Z1095,Z1095⟩,⟨Z2061,(R Z6970 u64 64),Z2061,Z2061⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7765 u28 28) u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z309,Z4855,Z309,Z309⟩,⟨(R u87 Z1235 87),(R Z5725 u102 102),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2244 43),(R (R Z7184 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3501⟩,⟨⟨(R u43 Z519 43),Z5014,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 (R u78 Z1559 78) 94),(R (R Z6172 u16 16) u80 80),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩,⟨⟨(R u26 Z894 26),(R Z5282 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1856,(R Z6792 u64 64),Z1856,Z1856⟩,⟨(R u62 Z2754 62),(R Z7526 u28 28),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4108⟩⟩,⟨⟨⟨Z161,Z4734,Z161,Z161⟩,⟨(R u94 Z1132 94),Z5488,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2085,(R (R Z7000 u28 28) u64 64),Z2085,Z2085⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7842 u58 58) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z348,(R Z4877 u102 102),Z348,Z348⟩,⟨(R u26 Z1315 26),Z5756,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2299 45),(R (R Z7295 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3589⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5039 u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1604,(R (R Z6280 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u113 Z2551 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3826⟩,⟨⟨Z970,Z5315,Z970,Z970⟩,⟨Z1882,(R Z6867 u58 58),Z1882,Z1882⟩,⟨(R Z2834 u127 127),Z7584,(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z4273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R Z5379 u124 124),Z1022,Z1022⟩,⟨Z1965,(R Z6916 u64 64),Z1965,Z1965⟩,⟨Z2879,(R (R Z7650 u28 28) u58 58),Z2879,Z2879⟩⟩,⟨⟨Z193,Z4779,Z193,Z193⟩,⟨(R u87 Z1187 87),(R Z5669 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2203,Z7068,Z2203,Z2203⟩,Z3372⟩,⟨⟨Z391,Z4932,Z391,Z391⟩,⟨Z1411,(R Z5792 u102 102),Z1411,Z1411⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7321 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3656⟩,⟨⟨(R u109 Z659 109),Z5216,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1666 94),Z6716,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2648,Z7426,Z2648,Z2648⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5448,Z1038,Z1038⟩,⟨Z2049,Z6941,Z2049,Z2049⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7729 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z263,(R Z4841 u102 102),Z263,Z263⟩,⟨Z1214,(R Z5702 u124 124),Z1214,Z1214⟩,⟨(R u107 Z2228 107),(R Z7161 u58 58),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3460⟩,⟨⟨Z463,Z4992,Z463,Z463⟩,⟨(R u94 Z1493 94),(R (R Z5832 u102 102) u124 124),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R Z2485 u80 80),(R (R (R Z7341 u16 16) u58 58) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3712⟩,⟨⟨(R Z774 u80 80),Z5268,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1789 43),(R (R Z6773 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),Z7480,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4038 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4640 u102 102) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,Z5469,Z1101,Z1101⟩,⟨Z2065,Z6975,Z2065,Z2065⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7807 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z4861,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1243,(R (R Z5729 u102 102) u124 124),Z1243,Z1243⟩,⟨(R u43 Z2248 43),Z7198,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3519⟩,⟨⟨(R u107 Z545 107),(R Z5018 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1575,(R (R Z6236 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u113 Z2519 113),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩,⟨⟨(R Z931 u90 90),(R Z5288 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1863,(R Z6805 u64 64),Z1863,Z1863⟩,⟨(R (R Z2781 u102 102) u126 126),Z7552,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4208⟩⟩,⟨⟨⟨Z173,Z4741,Z173,Z173⟩,⟨(R u94 Z1138 94),Z5495,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2095,Z7023,Z2095,Z2095⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7851 u58 58) u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z359,Z4884,Z359,Z359⟩,⟨(R Z1383 u28 28),(R Z5762 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2310 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨(R u87 Z1612 87),(R Z6310 u28 28),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2555 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3858⟩,⟨⟨Z989,(R Z5319 u102 102),Z989,Z989⟩,⟨Z1886,Z6875,Z1886,Z1886⟩,⟨Z2844,(R (R Z7595 u28 28) u58 58),Z2844,Z2844⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4350,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,(R Z5324 u124 124),Z996,Z996⟩,⟨(R u45 Z1892 45),Z6886,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2864 u64 64),Z7624,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z180,Z4746,Z180,Z180⟩,⟨(R u87 Z1175 87),Z5653,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7033 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3317⟩,⟨⟨Z369,(R Z4891 u124 124),Z369,Z369⟩,⟨Z1391,Z5769,Z1391,Z1391⟩,⟨(R u109 Z2319 109),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3618⟩,⟨⟨(R Z614 u80 80),Z5199,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6400 u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7401 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4524 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R Z5387 u124 124),Z1027,Z1027⟩,⟨Z2006,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2006,Z2006⟩,⟨Z2885,Z7667,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z225 65),Z4790,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1193 87),(R Z5680 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2213 43),Z7078,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3388⟩,⟨⟨Z402,Z4946,Z402,Z402⟩,⟨Z1456,Z5807,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7328 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3677⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z5248,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6732 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2667,(R Z7443 u64 64),Z2667,Z2667⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4578 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,Z5455,Z1067,Z1067⟩,⟨Z2054,(R Z6949 u28 28),Z2054,Z2054⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7750 u28 28),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4846 u124 124),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1221,Z5712,Z1221,Z1221⟩,⟨(R u107 Z2237 107),(R (R Z7174 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3467⟩,⟨⟨(R u78 Z492 78),(R Z5004 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u94 Z1499 94),(R Z5854 u124 124),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u113 Z2507 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5273,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2725 113),Z7490,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z5477,Z1111,Z1111⟩,⟨Z2072,Z6988,Z2072,Z2072⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R Z7821 u58 58),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z335,(R Z4868 u102 102),Z335,Z335⟩,⟨Z1253,(R Z5740 u124 124),Z1253,Z1253⟩,⟨(R u107 Z2269 107),(R Z7253 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3546⟩,⟨⟨(R u107 Z556 107),Z5025,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,(R (R Z6246 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3799⟩,⟨⟨(R Z957 u23 23),(R Z5295 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1870,Z6825,Z1870,Z1870⟩,⟨Z2787,Z7567,Z2787,Z2787⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z5368,Z1005,Z1005⟩,⟨Z1949,Z6896,Z1949,Z1949⟩,⟨Z2869,(R (R Z7632 u58 58) u64 64),Z2869,Z2869⟩⟩,⟨⟨Z186,Z4772,Z186,Z186⟩,⟨(R u87 Z1179 87),Z5659,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7055 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3322⟩,⟨⟨(R Z377 u16 16),Z4922,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1395,Z5775,Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R (R Z7309 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3633⟩,⟨⟨Z618,Z5204,Z618,Z618⟩,⟨(R u94 Z1652 94),(R Z6556 u28 28),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2605 113),Z7411,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z5393 u102 102),Z1031,Z1031⟩,⟨(R Z2021 u47 47),(R (R Z6928 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2890,(R Z7683 u58 58),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z232 65),Z4803,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),(R (R Z5684 u102 102) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2218 43),(R Z7097 u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3399⟩,⟨⟨Z406,Z4957,Z406,Z406⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5819 u102 102),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7332 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3684⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5258,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1755,(R (R Z6764 u16 16) u80 80),Z1755,Z1755⟩,⟨(R Z2678 u124 124),(R Z7449 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1072 87),Z5460,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2058,Z6965,Z2058,Z2058⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7762 u28 28) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u78 Z290 78),Z4852,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1232 87),Z5718,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2241 107),(R (R Z7180 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3496⟩,⟨⟨(R u78 Z503 78),(R Z5009 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u94 Z1547 94),Z6044,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u113 Z2511 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5279,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z6788,Z1850,Z1850⟩,⟨(R u62 Z2749 62),Z7507,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z158,(R Z4698 u124 124),Z158,Z158⟩,⟨(R u94 Z1129 94),(R Z5483 u102 102),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2082,(R Z6996 u28 28),Z2082,Z2082⟩,⟨(R u63 Z3229 63),Z7833,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u87 Z343 87),Z4872,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1302 u90 90),(R Z5753 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2275 107),(R (R Z7292 u58 58) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3574⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5031 u102 102),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1600 87),(R (R Z6265 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2532 49),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3817⟩,⟨⟨(R Z962 u23 23),Z5303,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1877,(R (R Z6846 u28 28) u58 58),Z1877,Z1877⟩,⟨(R u87 Z2817 87),Z7574,(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5376,Z1018,Z1018⟩,⟨Z1960,Z6902,Z1960,Z1960⟩,⟨Z2876,(R Z7644 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z190,(R Z4776 u102 102),Z190,Z190⟩,⟨(R u87 Z1184 87),Z5666,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2178 u58 58),(R (R Z7065 u16 16) u80 80),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3352⟩,⟨⟨Z382,(R Z4929 u102 102),Z382,Z382⟩,⟨Z1408,(R Z5783 u124 124),Z1408,Z1408⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7318 u16 16) u58 58) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3652⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5213,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1658,(R (R Z6710 u58 58) u64 64),Z1658,Z1658⟩,⟨Z2645,(R Z7421 u58 58),Z2645,Z2645⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4560 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,Z5444,Z1035,Z1035⟩,⟨Z2046,Z6934,Z2046,Z2046⟩,⟨(R u113 Z2924 113),(R (R Z7695 u28 28) u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z244,(R Z4810 u124 124),Z244,Z244⟩,⟨Z1201,Z5694,Z1201,Z1201⟩,⟨(R (R u43 Z2225 43) u47 47),Z7152,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3434⟩,⟨⟨(R u65 Z449 65),Z4961,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1488 u30 30) u61 61),(R (R Z5825 u102 102) u124 124),(R (R Z1488 u30 30) u61 61),(R (R Z1488 u30 30) u61 61)⟩,⟨Z2482,(R (R Z7338 u16 16) u80 80),Z2482,Z2482⟩,Z3707⟩,⟨⟨(R Z750 u47 47),Z5263,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1779 u102 102),(R (R (R Z6769 u16 16) u28 28) u80 80),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2688 49),Z7474,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4020 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4630 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5466,Z1096,Z1096⟩,⟨Z2062,Z6971,Z2062,Z2062⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7767 u28 28) u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4856 u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1236 87),(R Z5726 u102 102),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2245 43),(R (R Z7185 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3505⟩,⟨⟨(R u43 Z522 43),Z5015,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),Z6174,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u113 Z2516 113),(R (R Z7370 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩,⟨⟨Z906,(R Z5285 u102 102),Z906,Z906⟩,⟨Z1858,Z6794,Z1858,Z1858⟩,⟨Z2757,(R Z7527 u28 28),Z2757,Z2757⟩,(R Z4110 u124 124)⟩⟩,⟨⟨⟨Z164,Z4736,Z164,Z164⟩,⟨Z1133,Z5489,Z1133,Z1133⟩,⟨Z2092,(R Z7015 u64 64),Z2092,Z2092⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7843,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z353,(R Z4878 u102 102),Z353,Z353⟩,⟨(R (R (R (R u26 Z1329 26) u28 28) u30 30) u58 58),Z5757,(R (R (R (R u26 Z1329 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1329 26) u28 28) u30 30) u58 58)⟩,⟨(R u45 Z2301 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3591⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5042,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u87 Z1606 87),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2552 113),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3829⟩,⟨⟨(R u87 Z979 87),Z5316,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1883,(R Z6868 u64 64),Z1883,Z1883⟩,⟨Z2840,(R Z7590 u28 28),Z2840,Z2840⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5382 u102 102),Z1023,Z1023⟩,⟨Z1967,(R (R Z6917 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2880,(R (R Z7651 u28 28) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z195 1),Z4780,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z5672 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2204,Z7069,Z2204,Z2204⟩,Z3375⟩,⟨⟨Z392,Z4933,Z392,Z392⟩,⟨Z1412,(R (R Z5793 u102 102) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3658⟩,⟨⟨(R u109 Z660 109),Z5217,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1676 u80 80),Z6719,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2650,Z7429,Z2650,Z2650⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,Z5449,Z1041,Z1041⟩,⟨Z2050,Z6942,Z2050,Z2050⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7744 u28 28),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4842,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1215,Z5708,Z1215,Z1215⟩,⟨(R u107 Z2229 107),Z7163,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3462⟩,⟨⟨(R u26 Z469 26),Z4997,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u94 Z1494 94),(R Z5840 u124 124),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R Z2486 u80 80),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3713⟩,⟨⟨(R Z775 u80 80),(R Z5269 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1815 107),(R (R Z6774 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),Z7483,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R Z5470 u124 124),Z1102,Z1102⟩,⟨Z2066,Z6977,Z2066,Z2066⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z7811 u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z330,Z4862,Z330,Z330⟩,⟨Z1244,Z5733,Z1244,Z1244⟩,⟨(R u43 Z2249 43),Z7223,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3521⟩,⟨⟨(R u107 Z547 107),(R Z5021 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1576 63),(R (R Z6238 u16 16) u80 80),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2520 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3767⟩,⟨⟨Z932,(R (R Z5289 u102 102) u124 124),Z932,Z932⟩,⟨Z1864,(R Z6808 u28 28),Z1864,Z1864⟩,⟨(R Z2782 u126 126),Z7558,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4216⟩⟩,⟨⟨⟨Z175,Z4742,Z175,Z175⟩,⟨(R u94 Z1139 94),(R Z5496 u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2097 u102 102),Z7024,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7852 u58 58) u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z360,Z4885,Z360,Z360⟩,⟨Z1387,(R Z5763 u102 102),Z1387,Z1387⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z7301 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3614⟩,⟨⟨Z606,(R Z5051 u124 124),Z606,Z606⟩,⟨(R u87 Z1615 87),(R Z6312 u28 28),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2556 113),(R (R (R Z7395 u16 16) u58 58) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3859⟩,⟨⟨Z990,Z5320,Z990,Z990⟩,⟨Z1887,(R Z6877 u64 64),Z1887,Z1887⟩,⟨Z2847,(R (R Z7596 u28 28) u64 64),Z2847,Z2847⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5354,Z999,Z999⟩,⟨(R u109 Z1930 109),Z6887,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2866 u64 64),(R Z7626 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z181,(R Z4748 u124 124),Z181,Z181⟩,⟨(R u87 Z1176 87),Z5654,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7036 u58 58) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3318⟩,⟨⟨Z372,Z4894,Z372,Z372⟩,⟨Z1392,Z5770,Z1392,Z1392⟩,⟨(R u109 Z2321 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3619⟩,⟨⟨Z615,(R Z5200 u102 102),Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6448 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2588 49),Z7405,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3864⟩⟩,⟨⟨⟨Z35,Z4528,Z35,Z35⟩,⟨Z1028,(R Z5390 u102 102),Z1028,Z1028⟩,⟨(R Z2017 u47 47),(R (R Z6924 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2886,Z7669,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z4792,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1194 87),(R Z5681 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2214 43),Z7079,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3390⟩,⟨⟨(R Z403 u80 80),Z4954,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1460 u90 90),(R Z5811 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7329 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3680⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z5253,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1731,Z6736,Z1731,Z1731⟩,⟨Z2673,(R Z7445 u28 28),Z2673,Z2673⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4580 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1068 u23 23),(R Z5456 u102 102),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2055,(R Z6958 u64 64),Z2055,Z2055⟩,⟨Z2999,(R (R Z7753 u28 28) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z281 78),Z4849,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1224 u23 23),Z5713,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2238 107),(R (R Z7175 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3488⟩,⟨⟨(R u78 Z496 78),Z5006,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u94 Z1500 94),(R Z5857 u124 124),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u113 Z2508 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5274 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,Z6779,Z1841,Z1841⟩,⟨(R u113 Z2726 113),(R Z7491 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4080⟩⟩,⟨⟨⟨Z139,(R Z4682 u124 124),Z139,Z139⟩,⟨Z1114,(R Z5478 u124 124),Z1114,Z1114⟩,⟨Z2074,(R Z6991 u64 64),Z2074,Z2074⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R Z7822 u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u87 Z336 87),Z4869,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1255 26),Z5743,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2270 107),(R (R Z7255 u28 28) u58 58),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3557⟩,⟨⟨(R u107 Z557 107),(R Z5026 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u63 Z1585 63),(R (R Z6248 u16 16) u80 80),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2526 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3800⟩,⟨⟨(R Z958 u23 23),Z5298,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1873,(R Z6828 u64 64),Z1873,Z1873⟩,⟨(R u63 Z2795 63),(R Z7568 u28 28),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4476,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z5373,Z1008,Z1008⟩,⟨Z1955,Z6897,Z1955,Z1955⟩,⟨Z2873,(R Z7633 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z187,Z4773,Z187,Z187⟩,⟨(R u87 Z1180 87),(R Z5660 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2155,(R (R Z7056 u16 16) u80 80),Z2155,Z2155⟩,Z3328⟩,⟨⟨(R Z378 u16 16),Z4926,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1403,(R Z5776 u124 124),Z1403,Z1403⟩,⟨(R u109 Z2328 109),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3635⟩,⟨⟨(R u45 Z634 45),(R Z5205 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1653 94),(R (R Z6564 u28 28) u58 58),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2616 113),(R Z7413 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z5394 u102 102) u124 124),Z1032,Z1032⟩,⟨(R Z2022 u47 47),(R (R (R Z6930 u16 16) u58 58) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2891,(R Z7684 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z233 65),Z4804,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1198 87),Z5689,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2222 43),Z7101,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3413⟩,⟨⟨(R u1 Z414 1),(R Z4958 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5820 u102 102) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3688⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5260 u102 102),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1756,(R (R Z6765 u16 16) u80 80),Z1756,Z1756⟩,⟨(R Z2679 u124 124),(R (R Z7451 u28 28) u58 58),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4010⟩⟩,⟨⟨⟨Z87,Z4608,Z87,Z87⟩,⟨(R u87 Z1082 87),(R Z5461 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2059,Z6967,Z2059,Z2059⟩,⟨(R u107 Z3041 107),(R Z7763 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z296 u102 102),Z4853,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1233 87),Z5720,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2242,(R (R Z7181 u16 16) u80 80),Z2242,Z2242⟩,Z3498⟩,⟨⟨(R Z509 u90 90),Z5012,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z6100 u64 64),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u113 Z2512 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1852,Z6789,Z1852,Z1852⟩,⟨Z2750,Z7508,Z2750,Z2750⟩,Z4096⟩⟩,⟨⟨⟨Z159,(R Z4700 u124 124),Z159,Z159⟩,⟨(R u94 Z1130 94),(R Z5484 u102 102),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2083,(R Z6997 u28 28),Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7836 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4873 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1304 u90 90),Z5754,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2277 107),(R (R Z7293 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3575⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5032 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1601,(R (R Z6266 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u113 Z2549 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3818⟩,⟨⟨(R u87 Z967 87),(R Z5304 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1880,(R (R Z6847 u28 28) u64 64),Z1880,Z1880⟩,⟨(R u87 Z2820 87),(R Z7576 u58 58),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4494,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1020,Z5377,Z1020,Z1020⟩,⟨Z1962,Z6905,Z1962,Z1962⟩,⟨Z2877,(R Z7647 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z191,Z4777,Z191,Z191⟩,⟨(R u87 Z1185 87),Z5667,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2201,(R (R (R Z7066 u16 16) u58 58) u80 80),Z2201,Z2201⟩,Z3357⟩,⟨⟨Z383,Z4930,Z383,Z383⟩,⟨Z1409,(R Z5790 u102 102),Z1409,Z1409⟩,⟨(R u45 Z2334 45),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3653⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5214 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u94 Z1662 94),(R (R Z6712 u58 58) u64 64),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨Z2646,(R Z7422 u64 64),Z2646,Z2646⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1036,Z5445,Z1036,Z1036⟩,⟨Z2047,(R Z6936 u28 28),Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R (R Z7696 u28 28) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,Z4838,Z247,Z247⟩,⟨Z1212,(R Z5695 u124 124),Z1212,Z1212⟩,⟨(R u107 Z2226 107),Z7159,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3437⟩,⟨⟨Z455,Z4962,Z455,Z455⟩,⟨(R (R Z1489 u30 30) u61 61),(R Z5828 u102 102),(R (R Z1489 u30 30) u61 61),(R (R Z1489 u30 30) u61 61)⟩,⟨(R Z2483 u80 80),(R (R Z7339 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3708⟩,⟨⟨(R Z772 u80 80),Z5264,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1780 u102 102),(R (R Z6771 u16 16) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2694 49),Z7475,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4632 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z5467,Z1098,Z1098⟩,⟨Z2063,(R Z6972 u28 28),Z2063,Z2063⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z7768 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z325 u23 23),Z4859,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1237 87),(R Z5727 u102 102),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2246 43),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3506⟩,⟨⟨(R u43 Z531 43),Z5016,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,(R Z6232 u64 64),Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩,⟨⟨Z921,(R Z5286 u102 102),Z921,Z921⟩,⟨Z1859,Z6801,Z1859,Z1859⟩,⟨Z2764,(R (R Z7530 u28 28) u64 64),Z2764,Z2764⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z165,Z4739,Z165,Z165⟩,⟨(R u94 Z1135 94),(R Z5491 u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2093,(R Z7021 u64 64),Z2093,Z2093⟩,⟨Z3310,(R (R Z7848 u58 58) u64 64),Z3310,Z3310⟩⟩,⟨⟨Z354,(R Z4879 u102 102),Z354,Z354⟩,⟨(R (R (R (R u26 Z1333 26) u28 28) u30 30) u58 58),(R Z5758 u124 124),(R (R (R (R u26 Z1333 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1333 26) u28 28) u30 30) u58 58)⟩,⟨(R u45 Z2306 45),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3595⟩,⟨⟨Z593,Z5043,Z593,Z593⟩,⟨(R u87 Z1609 87),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2553 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3830⟩,⟨⟨(R u87 Z980 87),Z5317,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1884,Z6869,Z1884,Z1884⟩,⟨Z2841,(R Z7592 u28 28),Z2841,Z2841⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4504 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1024,Z5383,Z1024,Z1024⟩,⟨Z1968,(R (R Z6918 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2881,Z7662,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z200 1),(R Z4781 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),Z5675,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2206,(R Z7072 u28 28),Z2206,Z2206⟩,Z3378⟩,⟨⟨Z395,(R Z4934 u124 124),Z395,Z395⟩,⟨Z1444,Z5797,Z1444,Z1444⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7325 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3671⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z5218,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6721 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2651,Z7430,Z2651,Z2651⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z5450,Z1042,Z1042⟩,⟨Z2051,(R Z6944 u58 58),Z2051,Z2051⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7746 u28 28) u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4843,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1217,(R Z5709 u102 102),Z1217,Z1217⟩,⟨(R u107 Z2230 107),(R Z7168 u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3463⟩,⟨⟨(R u26 Z475 26),Z4998,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1496 94),Z5843,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u49 Z2495 49),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3716⟩,⟨⟨Z776,Z5270,Z776,Z776⟩,⟨(R u107 Z1819 107),(R (R Z6775 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),(R Z7484 u58 58),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z5473 u102 102),Z1105,Z1105⟩,⟨Z2067,Z6978,Z2067,Z2067⟩,⟨(R u109 Z3150 109),(R Z7813 u58 58),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z331,Z4863,Z331,Z331⟩,⟨Z1245,(R Z5735 u124 124),Z1245,Z1245⟩,⟨(R u43 Z2250 43),(R Z7228 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3524⟩,⟨⟨(R u107 Z548 107),Z5022,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,(R (R Z6240 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2521 113),(R (R Z7378 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3773⟩,⟨⟨(R Z933 u90 90),Z5292,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1866,(R Z6817 u64 64),Z1866,Z1866⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7560 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z4220⟩⟩,⟨⟨⟨Z176,(R Z4743 u102 102),Z176,Z176⟩,⟨Z1140,Z5499,Z1140,Z1140⟩,⟨(R Z2098 u102 102),(R Z7026 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z363,(R Z4886 u124 124),Z363,Z363⟩,⟨Z1388,(R Z5764 u102 102),Z1388,Z1388⟩,⟨(R u109 Z2313 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3615⟩,⟨⟨Z611,Z5193,Z611,Z611⟩,⟨(R Z1621 u127 127),(R Z6342 u58 58),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2557 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3860⟩,⟨⟨Z992,Z5321,Z992,Z992⟩,⟨Z1888,(R Z6880 u64 64),Z1888,Z1888⟩,⟨Z2852,Z7614,Z2852,Z2852⟩,(R Z4340 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4356,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z5358,Z1001,Z1001⟩,⟨(R u109 Z1931 109),Z6888,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2867,(R Z7628 u58 58),Z2867,Z2867⟩⟩,⟨⟨Z184,Z4768,Z184,Z184⟩,⟨(R u87 Z1177 87),Z5657,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7037 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3319⟩,⟨⟨(R Z374 u16 16),(R Z4895 u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1393,(R Z5771 u124 124),Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R (R Z7307 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3620⟩,⟨⟨(R Z616 u80 80),Z5202,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6456 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),Z7406,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4532,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z5391 u102 102),Z1029,Z1029⟩,⟨(R Z2018 u47 47),(R (R Z6925 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2888,(R Z7672 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z227 65),Z4793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1195 87),(R Z5682 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2216 43),Z7089,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3395⟩,⟨⟨(R Z404 u80 80),Z4955,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5817 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2435,(R (R (R Z7330 u16 16) u58 58) u80 80),Z2435,Z2435⟩,Z3682⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z5254,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1742,(R (R Z6748 u16 16) u80 80),Z1742,Z1742⟩,⟨(R Z2675 u124 124),(R Z7447 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4592 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1070 87),Z5458,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2056,Z6959,Z2056,Z2056⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7759 u28 28),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u78 Z284 78),Z4850,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1228 87),(R Z5714 u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2239 107),(R (R Z7176 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3489⟩,⟨⟨(R u78 Z498 78),Z5007,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u94 Z1501 94),(R Z5863 u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2509 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,Z6781,Z1847,Z1847⟩,⟨Z2734,(R Z7500 u64 64),Z2734,Z2734⟩,Z4082⟩⟩,⟨⟨⟨Z141,(R Z4684 u124 124),Z141,Z141⟩,⟨(R u94 Z1123 94),(R Z5481 u102 102),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2080,(R Z6993 u28 28),Z2080,Z2080⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z7828 u58 58),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u87 Z340 87),Z4870,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1280,(R Z5744 u124 124),Z1280,Z1280⟩,⟨(R u107 Z2272 107),(R (R Z7256 u28 28) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3566⟩,⟨⟨(R u107 Z558 107),(R Z5029 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1588 63),(R (R Z6250 u16 16) u80 80),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2528 49),(R (R Z7384 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3810⟩,⟨⟨(R Z959 u23 23),Z5299,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1875,(R Z6840 u28 28),Z1875,Z1875⟩,⟨(R Z2810 u23 23),Z7570,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4484 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,(R Z5374 u102 102),Z1016,Z1016⟩,⟨Z1956,Z6898,Z1956,Z1956⟩,⟨Z2874,Z7639,Z2874,Z2874⟩⟩,⟨⟨Z188,Z4774,Z188,Z188⟩,⟨(R u87 Z1181 87),Z5663,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2176 u58 58),(R (R Z7062 u16 16) u80 80),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3339⟩,⟨⟨(R Z379 u16 16),Z4927,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1404,Z5779,Z1404,Z1404⟩,⟨(R u45 Z2330 45),(R (R Z7313 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3639⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5210,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u94 Z1655 94),(R (R Z6566 u28 28) u64 64),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2617 113),Z7417,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4544 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1033,(R Z5400 u124 124),Z1033,Z1033⟩,⟨Z2043,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2043,Z2043⟩,⟨Z2893,(R (R Z7687 u58 58) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z237 65),(R Z4805 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1199 87),(R Z5690 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2223 43),Z7102,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3432⟩,⟨⟨(R u65 Z440 65),Z4959,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,(R Z5823 u102 102),Z1466,Z1466⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7335 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3689⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5261,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1772,(R (R Z6766 u16 16) u80 80),Z1772,Z1772⟩,⟨(R Z2680 u124 124),(R (R Z7452 u28 28) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4012⟩⟩,⟨⟨⟨Z88,(R Z4612 u124 124),Z88,Z88⟩,⟨Z1093,Z5464,Z1093,Z1093⟩,⟨Z2060,(R Z6969 u58 58),Z2060,Z2060⟩,⟨(R u107 Z3045 107),(R (R Z7764 u28 28) u58 58),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z300,Z4854,Z300,Z300⟩,⟨(R u87 Z1234 87),(R Z5722 u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2243 43),(R (R Z7182 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3500⟩,⟨⟨Z512,(R Z5013 u102 102),Z512,Z512⟩,⟨(R u94 (R u78 Z1553 78) 94),(R (R Z6170 u16 16) u80 80),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨Z883,Z5281,Z883,Z883⟩,⟨Z1853,Z6790,Z1853,Z1853⟩,⟨(R u62 Z2751 62),(R Z7511 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4104⟩⟩,⟨⟨⟨Z160,(R Z4712 u124 124),Z160,Z160⟩,⟨Z1131,(R (R Z5485 u102 102) u124 124),Z1131,Z1131⟩,⟨Z2084,(R (R Z6999 u28 28) u58 58),Z2084,Z2084⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7839 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4876 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1305 u90 90),Z5755,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2294 u124 124),(R (R Z7294 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3578⟩,⟨⟨(R Z589 u28 28),(R (R Z5033 u102 102) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u87 Z1603 87),(R (R Z6278 u16 16) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2550 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3825⟩,⟨⟨(R u87 Z969 87),(R Z5307 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1881,(R Z6862 u64 64),Z1881,Z1881⟩,⟨(R u87 Z2823 87),(R Z7577 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,Z5378,Z1021,Z1021⟩,⟨Z1964,Z6913,Z1964,Z1964⟩,⟨Z2878,(R Z7648 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z192,Z4778,Z192,Z192⟩,⟨(R u87 Z1186 87),Z5668,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2202,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2202,Z2202⟩,Z3359⟩,⟨⟨Z386,Z4931,Z386,Z386⟩,⟨Z1410,(R Z5791 u102 102),Z1410,Z1410⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7320 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3654⟩,⟨⟨(R u109 Z657 109),Z5215,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1664 94),(R (R Z6715 u16 16) u80 80),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2647,(R Z7424 u28 28),Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,(R Z5446 u102 102),Z1037,Z1037⟩,⟨Z2048,Z6940,Z2048,Z2048⟩,⟨(R u113 Z2937 113),(R Z7711 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z251,Z4839,Z251,Z251⟩,⟨Z1213,Z5698,Z1213,Z1213⟩,⟨(R u107 Z2227 107),Z7160,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3439⟩,⟨⟨Z459,(R Z4963 u124 124),Z459,Z459⟩,⟨(R (R Z1490 u30 30) u61 61),(R (R Z5829 u102 102) u124 124),(R (R Z1490 u30 30) u61 61),(R (R Z1490 u30 30) u61 61)⟩,⟨(R Z2484 u80 80),(R (R Z7340 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3710⟩,⟨⟨(R Z773 u80 80),(R Z5265 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1782 u102 102),(R (R Z6772 u16 16) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2708 113),Z7479,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4636 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,Z5468,Z1099,Z1099⟩,⟨Z2064,Z6974,Z2064,Z2064⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z7804,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z328,(R Z4860 u102 102),Z328,Z328⟩,⟨Z1240,(R Z5728 u102 102),Z1240,Z1240⟩,⟨(R u43 Z2247 43),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3517⟩,⟨⟨(R u107 Z542 107),Z5017,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1573,(R (R Z6234 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u113 Z2518 113),(R (R (R Z7375 u16 16) u58 58) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩,⟨⟨(R Z930 u90 90),(R Z5287 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1862,Z6803,Z1862,Z1862⟩,⟨Z2773,(R Z7551 u64 64),Z2773,Z2773⟩,Z4206⟩⟩,⟨⟨⟨Z172,Z4740,Z172,Z172⟩,⟨(R u94 Z1136 94),Z5494,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2094,Z7022,Z2094,Z2094⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7850 u64 64),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z356,(R (R Z4880 u102 102) u124 124),Z356,Z356⟩,⟨Z1360,(R Z5761 u102 102),Z1360,Z1360⟩,⟨(R u45 Z2308 45),(R (R Z7299 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3596⟩,⟨⟨Z599,(R Z5044 u124 124),Z599,Z599⟩,⟨Z1610,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1610,Z1610⟩,⟨(R u113 Z2554 113),(R (R (R Z7393 u16 16) u58 58) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩,⟨⟨Z986,Z5318,Z986,Z986⟩,⟨Z1885,(R Z6873 u64 64),Z1885,Z1885⟩,⟨Z2843,(R Z7593 u28 28),Z2843,Z2843⟩,(R Z4304 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4516,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z5384,Z1025,Z1025⟩,⟨Z1969,(R (R Z6919 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2883,(R Z7665 u58 58),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z206 1),Z4784,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),Z5676,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2210 43),Z7076,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3380⟩,⟨⟨(R Z400 u80 80),Z4937,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1445,(R Z5799 u124 124),Z1445,Z1445⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7326 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3672⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z5219 u124 124),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6727,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2661,(R Z7432 u58 58),Z2661,Z2661⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1064 u23 23),(R Z5451 u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2052,(R Z6945 u64 64),Z2052,Z2052⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7747 u28 28) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z272 u14 14),Z4844,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1218,Z5710,Z1218,Z1218⟩,⟨(R u107 Z2233 107),(R (R Z7172 u58 58) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3464⟩,⟨⟨(R Z481 u14 14),(R Z4999 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u94 Z1497 94),(R Z5844 u124 124),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u49 Z2505 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5271,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z6776 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),(R Z7485 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4664 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z5475,Z1107,Z1107⟩,⟨Z2068,(R Z6980 u58 58),Z2068,Z2068⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7814 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z333,Z4864,Z333,Z333⟩,⟨Z1246,Z5738,Z1246,Z1246⟩,⟨(R u43 Z2251 43),Z7234,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3525⟩,⟨⟨(R u107 Z551 107),Z5023,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 Z1579 63),(R (R Z6242 u16 16) u80 80),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2522,(R (R Z7379 u16 16) u80 80),Z2522,Z2522⟩,Z3793⟩,⟨⟨(R Z934 u90 90),Z5293,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1867,Z6821,Z1867,Z1867⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7563 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R Z4224 u102 102)⟩⟩,⟨⟨⟨Z178,Z4744,Z178,Z178⟩,⟨(R u94 Z1141 94),(R Z5500 u124 124),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2099 u102 102),(R Z7030 u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z365,Z4889,Z365,Z365⟩,⟨Z1389,(R (R Z5765 u102 102) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2315 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3616⟩,⟨⟨(R Z612 u80 80),Z5197,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1625,(R Z6344 u58 58),Z1625,Z1625⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩,⟨⟨Z993,Z5322,Z993,Z993⟩,⟨Z1889,(R (R Z6883 u58 58) u64 64),Z1889,Z1889⟩,⟨Z2853,(R Z7617 u64 64),Z2853,Z2853⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22831 ok22831)
