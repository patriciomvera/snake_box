import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26109 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 221537) (lf 3589) (lf 3589)) (node (lf 31182900360) (lf 27669331998) (lf 31182900360) (lf 31182900360)) (node (lf 28104298121) (lf 16383600024618) (lf 28104298121) (lf 28104298121)) (node (lf 63296201) (lf 8389843368857620) (lf 63296201) (lf 63296201))) (node (node (lf 7048438653193348) (lf 51150906) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32128196239) (lf 8458840408369192) (lf 32128196239) (lf 32128196239)) (node (lf 10892384841) (lf 8174200038640648) (lf 10892384841) (lf 10892384841)) (node (lf 8953355324464302) (lf 14319978842148) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 27955371144) (lf 19359888400) (lf 27955371144) (lf 27955371144)) (node (lf 33201943223) (lf 26868748346) (lf 33201943223) (lf 33201943223)) (node (lf 114393) (lf 13491315428364) (lf 114393) (lf 114393)) (node (lf 61190841) (lf 8175853869497386) (lf 61190841) (lf 61190841))) (node (node (lf 17055249) (lf 14039194304536) (lf 17055249) (lf 17055249)) (node (lf 17062194719) (lf 17483234328660) (lf 17062194719) (lf 17062194719)) (node (lf 12391577405141072) (lf 14312731068430) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 203051) (lf 8176267260102706) (lf 203051) (lf 203051)))) (node (node (node (lf 3412485) (lf 219505) (lf 3412485) (lf 3412485)) (node (lf 8200149547) (lf 16520084232222) (lf 8200149547) (lf 8200149547)) (node (lf 104011) (lf 15972895871026) (lf 104011) (lf 104011)) (node (lf 61707947) (lf 12254897001508) (lf 61707947) (lf 61707947))) (node (node (lf 4830535838627795972) (lf 28505325652) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 15183667729) (lf 7262022529488940) (lf 15183667729) (lf 15183667729)) (node (lf 13040390673) (lf 8175024672367624) (lf 13040390673) (lf 13040390673)) (node (lf 12955628752379952) (lf 8596691411293222) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 40184453) (lf 8458287431325712) (lf 40184453) (lf 40184453)) (node (lf 14970409) (lf 26868748352) (lf 14970409) (lf 14970409)) (node (lf 23374361) (lf 24710766604) (lf 23374361) (lf 23374361)) (node (lf 130687) (lf 12943973445680) (lf 130687) (lf 130687))) (node (node (lf 7394316839) (lf 14588962711576) (lf 7394316839) (lf 7394316839)) (node (lf 17068593) (lf 55336972) (lf 17068593) (lf 17068593)) (node (lf 124611) (lf 8386818906552334) (lf 124611) (lf 124611)) (node (lf 215355) (lf 7331430812122168) (lf 215355) (lf 215355)))) (node (node (node (lf 10231303) (lf 215423) (lf 10231303) (lf 10231303)) (node (lf 14645746213) (lf 34124396574) (lf 14645746213) (lf 14645746213)) (node (lf 5984022775292528652) (lf 16798746208360) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 31869737645) (lf 31165800484) (lf 31869737645) (lf 31869737645))) (node (node (lf 27821153927) (lf 19344145424) (lf 27821153927) (lf 27821153927)) (node (lf 30700083) (lf 23386423342) (lf 30700083) (lf 30700083)) (node (lf 14390073069712) (lf 8600947992350728) (lf 14390073069712) (lf 14390073069712)) (node (lf 64874163) (lf 7331016079339558) (lf 64874163) (lf 64874163))) (node (node (lf 78361) (lf 13764315331608) (lf 78361) (lf 78361)) (node (lf 5660817894048293914) (lf 16521157978176) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113363) (lf 13081412923404) (lf 113363) (lf 113363)) (node (lf 203659) (lf 14319173532720) (lf 203659) (lf 203659))) (node (node (lf 31052353159) (lf 23102248990) (lf 31052353159) (lf 31052353159)) (node (lf 28641168005) (lf 55336996) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 16787446974484) (lf 62245573) (lf 62245573)) (node (lf 213321) (lf 6909218880781372) (lf 213321) (lf 213321)))) (node (node (node (lf 22720877191) (lf 27431573534) (lf 22720877191) (lf 22720877191)) (node (lf 8468585999) (lf 17477328729128) (lf 8468585999) (lf 8468585999)) (node (lf 14918915599) (lf 6624438387743752) (lf 14918915599) (lf 14918915599)) (node (lf 6597710796859939886) (lf 16242520911908) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 6581132809) (lf 11839102539792) (lf 6581132809) (lf 6581132809)) (node (lf 30689813) (lf 17479207780406) (lf 30689813) (lf 30689813)) (node (lf 32940337813) (lf 22828042252) (lf 32940337813) (lf 32940337813)) (node (lf 66973427) (lf 13079533871146) (lf 66973427) (lf 66973427))) (node (node (lf 8140299) (lf 6415533324393496) (lf 8140299) (lf 8140299)) (node (lf 8740697631) (lf 17481623715912) (lf 8740697631) (lf 8740697631)) (node (lf 25475661) (lf 15969252575244) (lf 25475661) (lf 25475661)) (node (lf 213273) (lf 16798721298480) (lf 213273) (lf 213273))) (node (node (lf 14103629321) (lf 14592978742302) (lf 14103629321) (lf 14103629321)) (node (lf 60657287) (lf 32807643172) (lf 60657287) (lf 60657287)) (node (lf 119401) (lf 8315763772384276) (lf 119401) (lf 119401)) (node (lf 218453) (lf 8600955240108094) (lf 218453) (lf 218453))))) (node (node (node (node (lf 4650039322884967428) (lf 199017) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7931189803) (lf 32538654) (lf 7931189803) (lf 7931189803)) (node (lf 31329718981) (lf 29979867184) (lf 31329718981) (lf 31329718981)) (node (lf 120427) (lf 22292745252) (lf 120427) (lf 120427))) (node (node (lf 71179) (lf 27431573568) (lf 71179) (lf 71179)) (node (lf 16380782793870) (lf 23102256172) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040393801) (lf 8385581150655496) (lf 13040393801) (lf 13040393801)) (node (lf 15195757161) (lf 15970863194148) (lf 15195757161) (lf 15195757161))) (node (node (lf 7089683) (lf 14175560040464) (lf 7089683) (lf 7089683)) (node (lf 25683650199) (lf 27405621306) (lf 25683650199) (lf 25683650199)) (node (lf 108231) (lf 16789862894604) (lf 108231) (lf 108231)) (node (lf 32831035) (lf 8177090820087850) (lf 32831035) (lf 32831035))) (node (node (lf 25440785) (lf 16513104904216) (lf 25440785) (lf 25440785)) (node (lf 50162862) (lf 29966223368) (lf 50162862) (lf 50162862)) (node (lf 52803) (lf 7330050785432590) (lf 52803) (lf 52803)) (node (lf 201009) (lf 8599304362041394) (lf 201009) (lf 201009)))) (node (node (node (lf 9705989) (lf 199555) (lf 9705989) (lf 9705989)) (node (lf 6051088909) (lf 27674057758) (lf 6051088909) (lf 6051088909)) (node (lf 61709003) (lf 15352408875064) (lf 61709003) (lf 61709003)) (node (lf 16806894157) (lf 13491852301348) (lf 16806894157) (lf 16806894157))) (node (node (lf 73231) (lf 51181664) (lf 73231) (lf 73231)) (node (lf 91699) (lf 23118004268) (lf 91699) (lf 91699)) (node (lf 6056785156821784592) (lf 8175436989231112) (lf 6056785156821784592) (lf 6056785156821784592)) (node (lf 32409244369) (lf 13078997000230) (lf 32409244369) (lf 32409244369))) (node (node (lf 14588969297028) (lf 14587881629712) (lf 14588969297028) (lf 14588969297028)) (node (lf 17068569) (lf 14183613110336) (lf 17068569) (lf 17068569)) (node (lf 111317) (lf 27938283532) (lf 111317) (lf 111317)) (node (lf 13449173378055230) (lf 15967641956400) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 5299825684777029154) (lf 11842310131742) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101059) (lf 29980392460) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 8601361114520590) (lf 27576901) (lf 27576901)) (node (lf 197951) (lf 8598068216757304) (lf 197951) (lf 197951)))) (node (node (node (lf 43848327) (lf 26210238480) (lf 43848327) (lf 43848327)) (node (lf 49371818) (lf 11979754331176) (lf 49371818) (lf 49371818)) (node (lf 31863445189) (lf 11700575672328) (lf 31863445189) (lf 31863445189)) (node (lf 16317982808236) (lf 12668289180708) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 11976553862278) (lf 14587878456336) (lf 11976553862278) (lf 11976553862278)) (node (lf 13388309) (lf 23386439726) (lf 13388309) (lf 13388309)) (node (lf 43603) (lf 12251138890764) (lf 43603) (lf 43603)) (node (lf 32827989) (lf 6909215927991334) (lf 32827989) (lf 32827989))) (node (node (lf 24870465161) (lf 20426275864) (lf 24870465161) (lf 24870465161)) (node (lf 16794286651) (lf 32555072) (lf 16794286651) (lf 16794286651)) (node (lf 114379) (lf 16792278822924) (lf 114379) (lf 114379)) (node (lf 198921) (lf 16793084132400) (lf 198921) (lf 198921))) (node (node (lf 15829951401606) (lf 12530312829982) (lf 15829951401606) (lf 15829951401606)) (node (lf 7473132551373956) (lf 28368203812) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 6696732888421396) (lf 27577895) (lf 27577895)) (node (lf 212301) (lf 7331843665856572) (lf 212301) (lf 212301)))) (node (node (node (lf 27022135943) (lf 32263430174) (lf 27022135943) (lf 27022135943)) (node (lf 14914706987) (lf 14591099699240) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485730830) (lf 7328538151626760) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409243311) (lf 13494268229668) (lf 32409243311) (lf 32409243311))) (node (node (lf 4463113) (lf 11976541494288) (lf 4463113) (lf 4463113)) (node (lf 10844766130423828) (lf 16517131452470) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 7755433910044820) (lf 25248679948) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64868023) (lf 16790399770666) (lf 64868023) (lf 64868023))) (node (node (lf 49624725) (lf 11977615236120) (lf 49624725) (lf 49624725)) (node (lf 17062723127) (lf 8951014136257612) (lf 17062723127) (lf 17062723127)) (node (lf 32815693) (lf 16245742149644) (lf 32815693) (lf 32815693)) (node (lf 218399) (lf 6697698987634738) (lf 218399) (lf 218399))) (node (node (lf 7661177353) (lf 17479207775262) (lf 7661177353) (lf 7661177353)) (node (lf 14114132549) (lf 15349182918694) (lf 14114132549) (lf 14114132549)) (node (lf 6489131342348980264) (lf 7331013663420436) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 218455) (lf 8319482677219408) (lf 218455) (lf 218455))))) (node (node (node (node (lf 99973) (lf 209257) (lf 99973) (lf 99973)) (node (lf 31586604683) (lf 14595394670622) (lf 31586604683) (lf 31586604683)) (node (lf 29180138121) (lf 31730751536) (lf 29180138121) (lf 29180138121)) (node (lf 62773995) (lf 13078996995108) (lf 62773995) (lf 62773995))) (node (node (lf 44899979) (lf 25200192) (lf 44899979) (lf 44899979)) (node (lf 15179472425) (lf 14179318136876) (lf 15179472425) (lf 15179472425)) (node (lf 15187877393) (lf 13074970468360) (lf 15187877393) (lf 15187877393)) (node (lf 15195755057) (lf 16386402865188) (lf 15195755057) (lf 15195755057))) (node (node (lf 47003283) (lf 19359891472) (lf 47003283) (lf 47003283)) (node (lf 6697699689188502) (lf 17482429013050) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126687) (lf 12942094390284) (lf 126687) (lf 126687)) (node (lf 66975467) (lf 12943168136240) (lf 66975467) (lf 66975467))) (node (node (lf 20003) (lf 7261744967225368) (lf 20003) (lf 20003)) (node (lf 34141465774) (lf 15349175054344) (lf 34141465774) (lf 34141465774)) (node (lf 120549) (lf 14312731074574) (lf 120549) (lf 120549)) (node (lf 212277) (lf 8390122273298482) (lf 212277) (lf 212277)))) (node (node (node (lf 18106885) (lf 213919) (lf 18106885) (lf 18106885)) (node (lf 14641550861) (lf 28479367198) (lf 14641550861) (lf 14641550861)) (node (lf 8247326714725514) (lf 16797531170872) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6561611630829422668) (lf 16378081334308) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 10611334667) (lf 10464703033360) (lf 10611334667) (lf 10611334667)) (node (lf 47802002) (lf 23370691630) (lf 47802002) (lf 47802002)) (node (lf 32401366729) (lf 7331286930716680) (lf 32401366729) (lf 32401366729)) (node (lf 63298257) (lf 16240104988710) (lf 63298257) (lf 63298257))) (node (node (lf 14433815) (lf 16512034332688) (lf 14433815) (lf 14433815)) (node (lf 48590489) (lf 27412961344) (lf 48590489) (lf 48590489)) (node (lf 111257) (lf 32779558924) (lf 111257) (lf 111257)) (node (lf 66975423) (lf 13081949796400) (lf 66975423) (lf 66975423))) (node (node (lf 23532490375) (lf 22565376030) (lf 23532490375) (lf 23532490375)) (node (lf 11428729413) (lf 29969369108) (lf 11428729413) (lf 11428729413)) (node (lf 28625445) (lf 12251944208404) (lf 28625445) (lf 28625445)) (node (lf 219457) (lf 8388198933241912) (lf 219457) (lf 219457)))) (node (node (node (lf 52240007) (lf 26212352024) (lf 52240007) (lf 52240007)) (node (lf 89647) (lf 8948810281147432) (lf 89647) (lf 89647)) (node (lf 15146256012484) (lf 12937530972168) (lf 15146256012484) (lf 15146256012484)) (node (lf 17075330607) (lf 14317562913828) (lf 17075330607) (lf 17075330607))) (node (node (lf 14179603914374) (lf 17474107489296) (lf 14179603914374) (lf 14179603914374)) (node (lf 16019989) (lf 24460162102) (lf 16019989) (lf 16019989)) (node (lf 124627) (lf 14312731057164) (lf 124627) (lf 124627)) (node (lf 32946899156) (lf 8387371883595814) (lf 32946899156) (lf 32946899156))) (node (node (lf 12664958429320) (lf 6415121007530008) (lf 12664958429320) (lf 12664958429320)) (node (lf 17070637) (lf 7262026287585352) (lf 17070637) (lf 17070637)) (node (lf 128723) (lf 15968178829324) (lf 128723) (lf 128723)) (node (lf 199949) (lf 16381571008560) (lf 199949) (lf 199949))) (node (node (lf 7661178405) (lf 23379074078) (lf 7661178405) (lf 7661178405)) (node (lf 101959) (lf 29980392484) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 13488899514388) (lf 62771943) (lf 62771943)) (node (lf 216399) (lf 8599305704218684) (lf 216399) (lf 216399)))) (node (node (node (lf 22722974341) (lf 26217578540) (lf 22722974341) (lf 22722974341)) (node (lf 25681548967) (lf 17477328732200) (lf 25681548967) (lf 25681548967)) (node (lf 32132931215) (lf 12937530984456) (lf 32132931215) (lf 32132931215)) (node (lf 34288293583) (lf 16380497262628) (lf 34288293583) (lf 34288293583))) (node (node (lf 21242381) (lf 12526288923664) (lf 21242381) (lf 21242381)) (node (lf 5588619561984091158) (lf 27400372282) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 61017) (lf 31165794316) (lf 61017) (lf 61017)) (node (lf 125673) (lf 8175029235770410) (lf 125673) (lf 125673))) (node (node (lf 29577262228) (lf 12527362665496) (lf 29577262228) (lf 29577262228)) (node (lf 8471211567) (lf 17482160586828) (lf 8471211567) (lf 8471211567)) (node (lf 49759) (lf 16386939738124) (lf 49759) (lf 49759)) (node (lf 207141) (lf 8597655094587442) (lf 207141) (lf 207141))) (node (node (lf 14107828777) (lf 27669328926) (lf 14107828777) (lf 14107828777)) (node (lf 5912387943877872708) (lf 28364529706) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407670473) (lf 6697969839011860) (lf 32407670473) (lf 32407670473)) (node (lf 218459) (lf 8390129521055848) (lf 218459) (lf 218459))))) (node (node (node (node (lf 75403) (lf 209263) (lf 75403) (lf 75403)) (node (lf 31452124810) (lf 17481623703582) (lf 31452124810) (lf 31452124810)) (node (lf 8177095005538440) (lf 15349186064434) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65920747) (lf 16240104983588) (lf 65920747) (lf 65920747))) (node (node (lf 13904191757451) (lf 14045667956808) (lf 13904191757451) (lf 13904191757451)) (node (lf 8737020457) (lf 23117987884) (lf 8737020457) (lf 8737020457)) (node (lf 15192072781) (lf 16236078456840) (lf 15192072781) (lf 15192072781)) (node (lf 15195218481) (lf 16799526607908) (lf 15195218481) (lf 15195218481))) (node (node (lf 22292997) (lf 8458012553416720) (lf 22292997) (lf 22292997)) (node (lf 8668436978551958) (lf 34124382266) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126615) (lf 15965762901004) (lf 126615) (lf 126615)) (node (lf 13378667733366844) (lf 15966836646960) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 10766853) (lf 14039199553560) (lf 10766853) (lf 10766853)) (node (lf 17071665) (lf 15972884860936) (lf 17071665) (lf 17071665)) (node (lf 124647) (lf 7331012858114062) (lf 124647) (lf 124647)) (node (lf 213303) (lf 7331293373167672) (lf 213303) (lf 213303)))) (node (node (node (lf 26345541765) (lf 221565) (lf 26345541765) (lf 26345541765)) (node (lf 8200149517) (lf 32241664030) (lf 8200149517) (lf 8200149517)) (node (lf 10891856397) (lf 15972899016766) (lf 10891856397) (lf 10891856397)) (node (lf 31871310509) (lf 25248686116) (lf 31871310509) (lf 31871310509))) (node (node (lf 4866635143709728262) (lf 11839088901136) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 32528492178) (lf 14042147094574) (lf 32528492178) (lf 32528492178)) (node (lf 28105347729) (lf 8386955540200456) (lf 28105347729) (lf 28105347729)) (node (lf 6669628066400871474) (lf 6697285060158502) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 48050839) (lf 11977602120728) (lf 48050839) (lf 48050839)) (node (lf 8471737899) (lf 16520352668736) (lf 8471737899) (lf 8471737899)) (node (lf 63051) (lf 15966836646924) (lf 63051) (lf 63051)) (node (lf 8989227831901374) (lf 16243057784880) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 31048683143) (lf 16515252375582) (lf 31048683143) (lf 31048683143)) (node (lf 28642218693) (lf 29974088740) (lf 28642218693) (lf 28642218693)) (node (lf 62247653) (lf 13488899508244) (lf 62247653) (lf 62247653)) (node (lf 202053) (lf 8600954434801720) (lf 202053) (lf 202053)))) (node (node (node (lf 9808646663) (lf 26220194846) (lf 9808646663) (lf 9808646663)) (node (lf 14911036971) (lf 8949360036965416) (lf 14911036971) (lf 14911036971)) (node (lf 16247379040964) (lf 16785836349448) (lf 16247379040964) (lf 16247379040964)) (node (lf 17074789935) (lf 12943973445668) (lf 17074789935) (lf 17074789935))) (node (node (lf 4464141) (lf 11564224630800) (lf 4464141) (lf 4464141)) (node (lf 30700053) (lf 14592978747446) (lf 30700053) (lf 30700053)) (node (lf 6128983214411523140) (lf 13488899500044) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 126707) (lf 8601364335746086) (lf 126707) (lf 126707))) (node (node (lf 14868143221896) (lf 11565298372632) (lf 14868143221896) (lf 14868143221896)) (node (lf 96940) (lf 8458432386473032) (lf 96940) (lf 96940)) (node (lf 128667) (lf 15968447265804) (lf 128667) (lf 128667)) (node (lf 200975) (lf 16383181627440) (lf 200975) (lf 200975))) (node (node (lf 6587436553) (lf 24444431390) (lf 6587436553) (lf 6587436553)) (node (lf 60658375) (lf 31197024292) (lf 60658375) (lf 60658375)) (node (lf 62770887) (lf 16787446980628) (lf 62770887) (lf 62770887)) (node (lf 211285) (lf 8177093504442430) (lf 211285) (lf 211285)))) (node (node (node (lf 27022140041) (lf 26220199990) (lf 27022140041) (lf 27022140041)) (node (lf 32128196267) (lf 8950596987555880) (lf 32128196267) (lf 32128196267)) (node (lf 8389164252632206) (lf 16373517928456) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288279215) (lf 15968447265828) (lf 34288279215) (lf 34288279215))) (node (node (lf 10884489737) (lf 8949356815739920) (lf 10884489737) (lf 10884489737)) (node (lf 24878343831) (lf 32241647674) (lf 24878343831) (lf 24878343831)) (node (lf 60999) (lf 22292745228) (lf 60999) (lf 60999)) (node (lf 64336569) (lf 8175441552633898) (lf 64336569) (lf 64336569))) (node (node (lf 5155429569463331854) (lf 14588952212504) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196783) (lf 17482429022286) (lf 17062196783) (lf 17062196783)) (node (lf 114383) (lf 12663457335310) (lf 114383) (lf 114383)) (node (lf 207143) (lf 7331430006815794) (lf 207143) (lf 207143))) (node (node (lf 31321313959) (lf 32535582) (lf 31321313959) (lf 31321313959)) (node (lf 5912387943877871624) (lf 15349989276714) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407669449) (lf 8598063384919060) (lf 32407669449) (lf 32407669449)) (lf 215393))))) (node (node (node (node (node (lf 5637) (lf 200035) (lf 5637) (lf 5637)) (node (lf 15967659052168) (lf 28476211230) (lf 15967659052168) (lf 15967659052168)) (node (lf 31325523593) (lf 16795916888106) (lf 31325523593) (lf 31325523593)) (node (lf 63296169) (lf 8390118246766612) (lf 63296169) (lf 63296169))) (node (node (lf 7048439726935172) (lf 25195555) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 13080233331854) (lf 16515252404264) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040393805) (lf 11700577260552) (lf 13040393805) (lf 13040393805)) (node (lf 8953355323415726) (lf 15969252575268) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 27955371144) (lf 17474107503632) (lf 27955371144) (lf 27955371144)) (node (lf 24878337687) (lf 16519547359290) (lf 24878337687) (lf 24878337687)) (node (lf 111303) (lf 15965226028044) (lf 111303) (lf 111303)) (node (lf 16937801330872) (lf 8386960103603242) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 25443857) (lf 14176633782296) (lf 25443857) (lf 25443857)) (node (lf 17062190623) (lf 32244818016) (lf 17062190623) (lf 17062190623)) (node (lf 52837) (lf 16236883757070) (lf 52837) (lf 52837)) (node (lf 207147) (lf 8387373494208562) (lf 207147) (lf 207147)))) (node (node (node (lf 9703941) (lf 214387) (lf 9703941) (lf 9703941)) (node (lf 6588487181) (lf 27412961310) (lf 6588487181) (lf 6588487181)) (node (lf 20748875) (lf 16795918985266) (lf 20748875) (lf 20748875)) (node (lf 121453) (lf 12667215434788) (lf 121453) (lf 121453))) (node (node (lf 9434640309819914) (lf 32263430240) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 5478632320136138768) (lf 14041883908140) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 15187874321) (lf 6627324605788168) (lf 15187874321) (lf 15187874321)) (node (lf 63299309) (lf 12254360133670) (lf 63299309) (lf 63299309))) (node (node (lf 55915157) (lf 8950868644239376) (lf 55915157) (lf 55915157)) (node (lf 14970393) (lf 16519547359296) (lf 14970393) (lf 14970393)) (node (lf 25473609) (lf 25248686092) (lf 25473609) (lf 25473609)) (node (lf 13449173917031518) (lf 13081412923440) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 7392742919) (lf 16513104920600) (lf 7392742919) (lf 7392742919)) (node (lf 11263474171670576) (lf 58482700) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 16661580728514) (lf 6909212706765838) (lf 16661580728514) (lf 16661580728514)) (node (lf 217403) (lf 8175855748545592) (lf 217403) (lf 217403)))) (node (node (node (lf 18619911) (lf 217471) (lf 18619911) (lf 18619911)) (node (lf 14641547789) (lf 11842315376680) (lf 14641547789) (lf 14641547789)) (node (lf 5984585725245949964) (lf 16798749354088) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 16524545476812) (lf 31703719972) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 27829019279) (lf 13763241589776) (lf 27829019279) (lf 27829019279)) (node (lf 16016933) (lf 17478134038574) (lf 16016933) (lf 16016933)) (node (lf 16520780028048) (lf 19068361740) (lf 16520780028048) (lf 16520780028048)) (node (lf 65922739) (lf 8175441015762982) (lf 65922739) (lf 65922739))) (node (node (lf 5047131659050690568) (lf 14039194287128) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5660817894048289818) (lf 28486707264) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113355) (lf 13493731356684) (lf 113355) (lf 113355)) (node (lf 206083) (lf 15968447265840) (lf 206083) (lf 206083))) (node (node (lf 12530342776454) (lf 14591636559902) (lf 12530342776454) (lf 12530342776454)) (node (lf 30791801541) (lf 58482724) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 6485351776406548) (lf 64342725) (lf 64342725)) (node (lf 214345) (lf 7331431348993084) (lf 214345) (lf 214345)))) (node (node (node (lf 27015844487) (lf 27700010014) (lf 27015844487) (lf 27015844487)) (node (lf 14914708015) (lf 13766462832680) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853485732934) (lf 6694807132445704) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409245391) (lf 16379960389668) (lf 32409245391) (lf 32409245391))) (node (node (lf 10876100105) (lf 6415532250651664) (lf 10876100105) (lf 10876100105)) (node (lf 10840917301282836) (lf 13768348176438) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 32941386389) (lf 12601356) (lf 32941386389) (lf 32941386389)) (node (lf 64874167) (lf 14316489170986) (lf 64874167) (lf 64874167))) (node (node (lf 15482395) (lf 11977605274648) (lf 15482395) (lf 15482395)) (node (lf 17062723131) (lf 14183617829964) (lf 17062723131) (lf 17062723131)) (node (lf 32817757) (lf 16381571008524) (lf 32817757) (lf 32817757)) (node (lf 210207) (lf 16386939738160) (lf 210207) (lf 210207))) (node (node (lf 7663276581) (lf 24452819998) (lf 7663276581) (lf 7663276581)) (node (lf 8106588688450694) (lf 14522670142502) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 15194165801) (lf 8597238751192084) (lf 15194165801) (lf 15194165801)) (node (lf 221525) (lf 8390123883911230) (lf 221525) (lf 221525))))) (node (node (node (node (lf 69253) (lf 201065) (lf 69253) (lf 69253)) (node (lf 5372023466279846922) (lf 34124365854) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 29178038921) (lf 29980392496) (lf 29178038921) (lf 29178038921)) (node (lf 29153899) (lf 12254360128548) (lf 29153899) (lf 29153899))) (node (node (lf 3938827) (lf 27700010048) (lf 3938827) (lf 3938827)) (node (lf 16380782791822) (lf 23110644780) (lf 16380782791822) (lf 16380782791822)) (node (lf 15187877449) (lf 12250333601800) (lf 15187877449) (lf 15187877449)) (node (lf 15195757137) (lf 16245742149668) (lf 15195757137) (lf 15195757137))) (node (node (lf 39660179) (lf 14587878473744) (lf 39660179) (lf 39660179)) (node (lf 33201942195) (lf 17482160576570) (lf 33201942195) (lf 33201942195)) (node (lf 126675) (lf 22829618188) (lf 126675) (lf 126675)) (node (lf 33355323) (lf 8389846321647658) (lf 33355323) (lf 33355323))) (node (node (lf 25461273) (lf 20433633304) (lf 25461273) (lf 25461273)) (node (lf 66682550) (lf 15346759126024) (lf 66682550) (lf 66682550)) (node (lf 52771) (lf 12663457341454) (lf 52771) (lf 52771)) (node (lf 203057) (lf 8319478650687538) (lf 203057) (lf 203057)))) (node (node (node (lf 18094597) (lf 201607) (lf 18094597) (lf 18094597)) (node (lf 14641550885) (lf 16520352668702) (lf 14641550885) (lf 14641550885)) (node (lf 53843595) (lf 15972897443896) (lf 53843595) (lf 53843595)) (node (lf 16806894125) (lf 14316489167908) (lf 16806894125) (lf 16806894125))) (node (node (lf 6316368399) (lf 34142485600) (lf 6316368399) (lf 6316368399)) (node (lf 15494707) (lf 12530313882670) (lf 15494707) (lf 15494707)) (node (lf 28105874121) (lf 8597649457442824) (lf 28105874121) (lf 28105874121)) (node (lf 63299281) (lf 13491315433510) (lf 63299281) (lf 63299281))) (node (node (lf 77335) (lf 16512031178768) (lf 77335) (lf 77335)) (node (lf 14963225) (lf 14595931543616) (lf 14963225) (lf 14963225)) (node (lf 56994457) (lf 31165800460) (lf 56994457) (lf 56994457)) (node (lf 6885977045520137278) (lf 16242520911920) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5299825134215644166) (lf 11979749609502) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102083) (lf 14522663851022) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 11427307341844) (lf 27576869) (lf 27576869)) (node (lf 209815) (lf 8176268065409080) (lf 209815) (lf 209815)))) (node (node (node (lf 52236935) (lf 26210254864) (lf 52236935) (lf 52236935)) (node (lf 61954730) (lf 7259960408300584) (lf 61954730) (lf 61954730)) (node (lf 31864494789) (lf 18266200072) (lf 31864494789) (lf 31864494789)) (node (lf 16524543891628) (lf 12943168136228) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 14175577117830) (lf 19352534032) (lf 14175577117830) (lf 14175577117830)) (node (lf 30696997) (lf 17478134054958) (lf 30696997) (lf 30696997)) (node (lf 58963) (lf 12663457324044) (lf 58963) (lf 58963)) (node (lf 30722645) (lf 8175853332626470) (lf 30722645) (lf 30722645))) (node (node (lf 24870464137) (lf 16513104886808) (lf 24870464137) (lf 24870464137)) (node (lf 16021037) (lf 34124382272) (lf 16021037) (lf 16021037)) (node (lf 128735) (lf 13081949796364) (lf 128735) (lf 128735)) (node (lf 200969) (lf 14319978842160) (lf 200969) (lf 200969))) (node (node (lf 15829952974470) (lf 23369112606) (lf 15829952974470) (lf 15829952974470)) (node (lf 8036082504795268) (lf 29978816548) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31252071) (lf 12251944214548) (lf 31252071) (lf 31252071)) (node (lf 216397) (lf 8176268602279996) (lf 216397) (lf 216397)))) (node (node (node (lf 20573393541) (lf 51181598) (lf 20573393541) (lf 20573393541)) (node (lf 14910510607) (lf 22573776936) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853350202382) (lf 11425696729096) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288819919) (lf 14318905096228) (lf 34288819919) (lf 34288819919))) (node (node (lf 6581131785) (lf 8456225847008272) (lf 6581131785) (lf 6581131785)) (node (lf 93751) (lf 24460181558) (lf 93751) (lf 93751)) (node (lf 8600134121530516) (lf 25517639692) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 126709) (lf 6486179362923562) (lf 126709) (lf 126709))) (node (node (lf 58030741) (lf 11977622576152) (lf 58030741) (lf 58030741)) (node (lf 8740691487) (lf 14595934693452) (lf 8740691487) (lf 8740691487)) (node (lf 58043085) (lf 16795500060684) (lf 58043085) (lf 58043085)) (node (lf 198949) (lf 7331017689952306) (lf 198949) (lf 198949))) (node (node (lf 14107824677) (lf 16806942) (lf 14107824677) (lf 14107824677)) (node (lf 10890807817) (lf 15971282112550) (lf 10890807817) (lf 10890807817)) (node (lf 12674084653010984) (lf 8316176089247764) (lf 12674084653010984) (lf 12674084653010984)) (node (lf 210267) (lf 8389851421921360) (lf 210267) (lf 210267))))) (node (node (node (node (lf 71303) (lf 200045) (lf 71303) (lf 71303)) (node (lf 23399061130) (lf 26868748318) (lf 23399061130) (lf 23399061130)) (node (lf 31327621769) (lf 31999188016) (lf 31327621769) (lf 31327621769)) (node (lf 65919723) (lf 13491315428388) (lf 65919723) (lf 65919723))) (node (node (lf 53288587) (lf 51167296) (lf 53288587) (lf 53288587)) (node (lf 8737021457) (lf 14591636570156) (lf 8737021457) (lf 8737021457)) (node (lf 13040392777) (lf 13487288901640) (lf 13040392777) (lf 13040392777)) (node (lf 15195742769) (lf 16798721298468) (lf 15195742769) (lf 15195742769))) (node (node (lf 76309) (lf 17474107506704) (lf 76309) (lf 76309)) (node (lf 8668436978558118) (lf 28479367226) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114327) (lf 13079533868044) (lf 114327) (lf 114327)) (node (lf 34157225194) (lf 13080607614000) (lf 34157225194) (lf 34157225194))) (node (node (lf 22051) (lf 13764321644568) (lf 22051) (lf 22051)) (node (lf 8740698673) (lf 14527762571272) (lf 8740698673) (lf 8740698673)) (node (lf 124645) (lf 16236883763214) (lf 124645) (lf 124645)) (node (lf 214325) (lf 8601228507404338) (lf 214325) (lf 214325)))) (node (node (node (lf 39129733) (lf 215421) (lf 39129733) (lf 39129733)) (node (lf 8200149541) (lf 16521157978142) (lf 8200149541) (lf 8200149541)) (node (lf 105037) (lf 14525360274492) (lf 105037) (lf 105037)) (node (lf 6561189211801688108) (lf 16790399767588) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10615537167) (lf 10464704606224) (lf 10615537167) (lf 10615537167)) (node (lf 63532211) (lf 23379080238) (lf 63532211) (lf 63532211)) (node (lf 28105872017) (lf 8175711867140104) (lf 28105872017) (lf 28105872017)) (node (lf 63296209) (lf 16377544466470) (lf 63296209) (lf 63296209))) (node (node (lf 14429703) (lf 17474107537424) (lf 14429703) (lf 14429703)) (node (lf 48583321) (lf 17482160576576) (lf 48583321) (lf 48583321)) (node (lf 47691) (lf 12668289180684) (lf 47691) (lf 47691)) (node (lf 66973423) (lf 13494268229680) (lf 66973423) (lf 66973423))) (node (node (lf 31050257063) (lf 14178781253662) (lf 31050257063) (lf 31050257063)) (node (lf 11428727301) (lf 14522665423892) (lf 11428727301) (lf 11428727301)) (node (lf 30722629) (lf 12664262641684) (lf 30722629) (lf 30722629)) (node (lf 220481) (lf 8599305167347768) (lf 220481) (lf 220481)))) (node (node (node (lf 43855495) (lf 16518886776856) (lf 43855495) (lf 43855495)) (node (lf 6589011495) (lf 12529510149160) (lf 6589011495) (lf 6589011495)) (node (lf 16245767640260) (lf 13074970449928) (lf 16245767640260) (lf 16245767640260)) (node (lf 15195741743) (lf 15966836646948) (lf 15195741743) (lf 15195741743))) (node (node (lf 14179603649670) (lf 6133644954980368) (lf 14179603649670) (lf 14179603649670)) (node (lf 30702137) (lf 17479207777334) (lf 30702137) (lf 30702137)) (node (lf 108179) (lf 16236883745804) (lf 108179) (lf 108179)) (node (lf 31254071) (lf 8177090283216934) (lf 31254071) (lf 31254071))) (node (node (lf 14863981684872) (lf 11565289984024) (lf 14863981684872) (lf 14863981684872)) (node (lf 32801341) (lf 14045642004552) (lf 32801341) (lf 32801341)) (node (lf 108187) (lf 16243057784844) (lf 108187) (lf 108187)) (node (lf 203021) (lf 16793889441840) (lf 203021) (lf 203021))) (node (node (lf 5513169417) (lf 16516057685022) (lf 5513169417) (lf 5513169417)) (node (lf 20746823) (lf 28374507556) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 15962810114068) (lf 64869095) (lf 64869095)) (node (lf 218447) (lf 8389848737566780) (lf 218447) (lf 218447)))) (node (node (node (lf 27017941637) (lf 26217594924) (lf 27017941637) (lf 27017941637)) (node (lf 23533014671) (lf 7472853348814888) (lf 23533014671) (lf 23533014671)) (node (lf 32132402831) (lf 13487288895496) (lf 32132402831) (lf 32132402831)) (node (lf 34288293551) (lf 16792815695908) (lf 34288293551) (lf 34288293551))) (node (node (lf 10884489741) (lf 7260506942893072) (lf 10884489741) (lf 10884489741)) (node (lf 5588619561984085014) (lf 27669332026) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45591) (lf 31703713804) (lf 45591) (lf 45591)) (node (lf 125657) (lf 8597241703982122) (lf 125657) (lf 125657))) (node (node (lf 57768090) (lf 12527371054104) (lf 57768090) (lf 57768090)) (node (lf 8471211551) (lf 8458845508642894) (lf 8471211551) (lf 8471211551)) (node (lf 48719) (lf 8595176361568270) (lf 48719) (lf 48719)) (node (lf 208165) (lf 6697973865543730) (lf 208165) (lf 208165))) (node (node (lf 14105727497) (lf 28476208158) (lf 14105727497) (lf 14105727497)) (node (lf 5911824443228325896) (lf 14523744937002) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61198025) (lf 7331288541329428) (lf 61198025) (lf 61198025)) (node (lf 207763) (lf 8601373194116200) (lf 207763) (lf 207763))))) (node (node (node (node (lf 99979) (lf 213361) (lf 99979) (lf 99979)) (node (lf 31452649098) (lf 14183613110302) (lf 31452649098) (lf 31452649098)) (node (lf 8177644761352328) (lf 15349991373874) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772939) (lf 16377544461348) (lf 62772939) (lf 62772939))) (node (node (lf 10346570253) (lf 26894712904) (lf 10346570253) (lf 10346570253)) (node (lf 8737018385) (lf 7191378906877996) (lf 8737018385) (lf 8737018385)) (node (lf 13040392721) (lf 16373517934600) (lf 13040392721) (lf 13040392721)) (node (lf 15194169905) (lf 11704603792422) (lf 15194169905) (lf 15194169905))) (node (node (lf 40184467) (lf 8950593766330384) (lf 40184467) (lf 40184467)) (node (lf 8668436843023510) (lf 14045636759616) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8670640303869078) (lf 16240641856524) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13378667731269692) (lf 16241715602480) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 26497573) (lf 14176638508056) (lf 26497573) (lf 26497573)) (node (lf 8740172337) (lf 55330828) (lf 8740172337) (lf 8740172337)) (node (lf 118467) (lf 8175437794537486) (lf 118467) (lf 118467)) (node (lf 214327) (lf 8175718309591096) (lf 214327) (lf 214327)))) (node (node (node (lf 3936775) (lf 210303) (lf 3936775) (lf 3936775)) (node (lf 14645748269) (lf 32555038) (lf 14645748269) (lf 14645748269)) (node (lf 14651005453) (lf 16797532743742) (lf 14651005453) (lf 14651005453)) (node (lf 32408718029) (lf 25517645860) (lf 32408718029) (lf 32408718029))) (node (node (lf 23526186635) (lf 11976528378896) (lf 23526186635) (lf 23526186635)) (node (lf 16020019) (lf 14591905005614) (lf 16020019) (lf 16020019)) (node (lf 32401365649) (lf 8177086256685064) (lf 32401365649) (lf 32401365649)) (node (lf 64875251) (lf 8175028698899494) (lf 64875251) (lf 64875251))) (node (node (lf 48049811) (lf 12527360031768) (lf 48049811) (lf 48049811)) (node (lf 8471209515) (lf 27681397824) (lf 8471209515) (lf 8471209515)) (node (lf 63003) (lf 16241715602444) (lf 63003) (lf 63003)) (node (lf 130801) (lf 16380497262640) (lf 130801) (lf 130801))) (node (node (lf 24607805063) (lf 22581104670) (lf 24607805063) (lf 24607805063)) (node (lf 30789702341) (lf 28364526628) (lf 30789702341) (lf 30789702341)) (node (lf 64344805) (lf 14313536374804) (lf 64344805) (lf 64344805)) (node (lf 206149) (lf 8390123078604856) (lf 206149) (lf 206149)))) (node (node (node (lf 9808646661) (lf 51147806) (lf 9808646661) (lf 9808646661)) (node (lf 8468586023) (lf 22565385256) (lf 8468586023) (lf 8468586023)) (node (lf 106063) (lf 9776428751880) (lf 106063) (lf 106063)) (node (lf 6597710796861000750) (lf 13081412923428) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 6581132813) (lf 8455813530144784) (lf 6581132813) (lf 6581132813)) (node (lf 16009749) (lf 24452825142) (lf 16009749) (lf 16009749)) (node (lf 6128138514200037396) (lf 16237689055244) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 130807) (lf 12254897004586) (lf 130807) (lf 130807))) (node (node (lf 14868143220872) (lf 8455814603886616) (lf 14868143220872) (lf 14868143220872)) (node (lf 97855) (lf 14595397822536) (lf 97855) (lf 97855)) (node (lf 8811378329097370) (lf 16243326221324) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 203023) (lf 16795500060720) (lf 203023) (lf 203023))) (node (node (lf 14105727527) (lf 13768341875742) (lf 14105727527) (lf 14105727527)) (node (lf 52792967) (lf 31999188004) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 6486176410133524) (lf 62770855) (lf 62770855)) (node (lf 212309) (lf 8599305972654142) (lf 212309) (lf 212309)))) (node (node (node (lf 27022144137) (lf 26220216374) (lf 27022144137) (lf 27022144137)) (node (lf 32123999887) (lf 7473265665678376) (lf 32123999887) (lf 32123999887)) (node (lf 8389164252630158) (lf 11425699351560) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355324476622) (lf 16243326221348) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 21258769) (lf 19344159760) (lf 21258769) (lf 21258769)) (node (lf 33200369331) (lf 32538682) (lf 33200369331) (lf 33200369331)) (node (lf 36375) (lf 12254360128524) (lf 36375) (lf 36375)) (node (lf 119513) (lf 8597654020845610) (lf 119513) (lf 119513))) (node (node (lf 8139281) (lf 20426290200) (lf 8139281) (lf 8139281)) (node (lf 17062196767) (lf 16520355831886) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 12938336290830) (lf 130783) (lf 130783)) (node (lf 208167) (lf 8316592432643122) (lf 208167) (lf 208167))) (node (node (lf 31317118601) (lf 34124362782) (lf 31317118601) (lf 31317118601)) (node (lf 31325523653) (lf 14526160865322) (lf 31325523653) (lf 31325523653)) (node (lf 32407669417) (lf 7331838297147412) (lf 32407669417) (lf 32407669417)) (lf 217441))))) (node (node (node (node (node (lf 5639) (lf 207203) (lf 5639) (lf 5639)) (node (lf 31186834056) (lf 25198622) (lf 31186834056) (lf 31186834056)) (node (lf 31327621829) (lf 29978816560) (lf 31327621829) (lf 31327621829)) (node (lf 61182633) (lf 8601224480872468) (lf 61182633) (lf 61182633))) (node (node (lf 7048439728771718) (lf 51167290) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 16380782793894) (lf 22581133352) (lf 16380782793894) (lf 16380782793894)) (node (lf 15187877453) (lf 6696731277808648) (lf 15187877453) (lf 15187877453)) (node (lf 8953285932850350) (lf 16381571008548) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 54600334) (lf 13763241607184) (lf 54600334) (lf 54600334)) (node (lf 33200369319) (lf 26876088378) (lf 33200369319) (lf 33200369319)) (node (lf 126681) (lf 16240104983564) (lf 126681) (lf 126681)) (node (lf 128635) (lf 8598066337709098) (lf 128635) (lf 128635))) (node (node (lf 25461279) (lf 14588952215576) (lf 25461279) (lf 25461279)) (node (lf 5733016363415923758) (lf 34124396640) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 54885) (lf 16374323234830) (lf 54885) (lf 54885)) (node (lf 208171) (lf 8177091893829682) (lf 208171) (lf 208171)))) (node (node (node (lf 18092549) (lf 203659) (lf 18092549) (lf 18092549)) (node (lf 14642600491) (lf 17482160576542) (lf 14642600491) (lf 14642600491)) (node (lf 5948486421909898250) (lf 16797529598002) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 16806894187) (lf 12942094390308) (lf 16806894187) (lf 16806894187))) (node (node (lf 9434640309031940) (lf 32555043) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 5480321169996402704) (lf 14179322862636) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 15192072721) (lf 6697693350490120) (lf 15192072721) (lf 15192072721)) (node (lf 32409246417) (lf 12666678566950) (lf 32409246417) (lf 32409246417))) (node (node (lf 28628560517) (lf 14175564766224) (lf 28628560517) (lf 28628560517)) (node (lf 8739122729) (lf 26876088384) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 25517645836) (lf 25473561) (lf 25473561)) (node (lf 13449173917023294) (lf 13493731356720) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 13838864935) (lf 20433649688) (lf 13838864935) (lf 13838864935)) (node (lf 35395) (lf 28369254412) (lf 35395) (lf 35395)) (node (lf 28627557) (lf 7331425174977550) (lf 28627557) (lf 28627557)) (node (lf 219451) (lf 8316593237949496) (lf 219451) (lf 219451)))) (node (node (node (lf 37556871) (lf 219519) (lf 37556871) (lf 37556871)) (node (lf 14645746189) (lf 11842323765288) (lf 14645746189) (lf 14645746189)) (node (lf 5984586550283110412) (lf 9776422983688) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16524545476780) (lf 31972679716) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 27829018251) (lf 14038120545296) (lf 27829018251) (lf 27829018251)) (node (lf 16016917) (lf 14591908161582) (lf 16016917) (lf 16016917)) (node (lf 16520780026000) (lf 11701380979724) (lf 16520780026000) (lf 16520780026000)) (node (lf 8813030826419378) (lf 8597653483974694) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 20574972553) (lf 14176633764888) (lf 20574972553) (lf 20574972553)) (node (lf 96829) (lf 17483234322496) (lf 96829) (lf 96829)) (node (lf 128733) (lf 14318368223244) (lf 128733) (lf 128733)) (node (lf 209815) (lf 16243326221360) (lf 209815) (lf 209815))) (node (node (lf 15829952975015) (lf 23110637598) (lf 15829952975015) (lf 15829952975015)) (node (lf 28642216581) (lf 28366627876) (lf 28642216581) (lf 28642216581)) (node (lf 118375) (lf 8174201649253396) (lf 118375) (lf 118375)) (node (lf 216393) (lf 8175856285416508) (lf 216393) (lf 216393)))) (node (node (node (lf 22722974343) (lf 28505319454) (lf 22722974343) (lf 22722974343)) (node (lf 6319525391) (lf 14041341788200) (lf 6319525391) (lf 6319525391)) (node (lf 6020121941324106766) (lf 7328125834763272) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409245359) (lf 16792278822948) (lf 32409245359) (lf 32409245359))) (node (node (lf 12853775) (lf 11976531532816) (lf 12853775) (lf 12853775)) (node (lf 10844766130431012) (lf 14043226085430) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 32939281045) (lf 23903881228) (lf 32939281045) (lf 32939281045)) (node (lf 66973415) (lf 15965762904106) (lf 66973415) (lf 66973415))) (node (node (lf 79507) (lf 11977606847512) (lf 79507) (lf 79507)) (node (lf 8740695599) (lf 8458432923343948) (lf 8740695599) (lf 8740695599)) (node (lf 24422989) (lf 16793889441804) (lf 24422989) (lf 24422989)) (node (lf 213279) (lf 16799526607920) (lf 213279) (lf 213279))) (node (node (lf 6587435529) (lf 16517131430942) (lf 6587435529) (lf 6587435529)) (node (lf 102985) (lf 22301925414) (lf 102985) (lf 102985)) (node (lf 12674084653025352) (lf 6627326216400916) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 210263) (lf 8601230118017086) (lf 210263) (lf 210263))))) (node (node (node (node (lf 71301) (lf 202089) (lf 71301) (lf 71301)) (node (lf 23533541003) (lf 14045636759582) (lf 23533541003) (lf 23533541003)) (node (lf 31325522569) (lf 31193878576) (lf 31325522569) (lf 31325522569)) (node (lf 28628523) (lf 12666678561828) (lf 28628523) (lf 28628523))) (node (node (lf 11278859) (lf 28505319488) (lf 11278859) (lf 11278859)) (node (lf 8737021481) (lf 13766999703596) (lf 8737021481) (lf 8737021481)) (node (lf 15192072783) (lf 12662652035080) (lf 15192072783) (lf 15192072783)) (node (lf 15195757105) (lf 16383181627428) (lf 15195757105) (lf 15195757105))) (node (node (lf 47000211) (lf 19352551440) (lf 47000211) (lf 47000211)) (node (lf 25683644055) (lf 27674057786) (lf 25683644055) (lf 25683644055)) (node (lf 108183) (lf 12254897001484) (lf 108183) (lf 108183)) (node (lf 32298555) (lf 8600952555753514) (lf 32298555) (lf 32298555))) (node (node (lf 25461265) (lf 17475181248536) (lf 25461265) (lf 25461265)) (node (lf 66682542) (lf 14522662278152) (lf 66682542) (lf 66682542)) (node (lf 6381115388755739682) (lf 12938336296974) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208177) (lf 8389847395389490) (lf 208177) (lf 208177)))) (node (node (node (lf 9710085) (lf 211325) (lf 9710085) (lf 9710085)) (node (lf 8199099917) (lf 27681397790) (lf 8199099917) (lf 8199099917)) (node (lf 61710027) (lf 16385214307384) (lf 61710027) (lf 61710027)) (node (lf 16805841485) (lf 15965762901028) (lf 16805841485) (lf 16805841485))) (node (node (lf 10611335695) (lf 10464695693328) (lf 10611335695) (lf 10611335695)) (node (lf 30174771) (lf 12530315455534) (lf 30174771) (lf 30174771)) (node (lf 32401366733) (lf 6697968228399112) (lf 32401366733) (lf 32401366733)) (node (lf 63298281) (lf 14315952300070) (lf 63298281) (lf 63298281))) (node (node (lf 8139287) (lf 19359907856) (lf 8139287) (lf 8139287)) (node (lf 24878338713) (lf 27405621312) (lf 24878338713) (lf 24878338713)) (node (lf 111305) (lf 31703719948) (lf 111305) (lf 111305)) (node (lf 66975479) (lf 16379960389680) (lf 66975479) (lf 66975479))) (node (node (lf 5299825683971458054) (lf 12529507520542) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104131) (lf 15349981936654) (lf 104131) (lf 104131)) (node (lf 30726757) (lf 11702186297364) (lf 30726757) (lf 30726757)) (node (lf 211265) (lf 8387374299514936) (lf 211265) (lf 211265)))) (node (node (node (lf 39657095) (lf 26212318232) (lf 39657095) (lf 39657095)) (node (lf 31724755626) (lf 11979762719784) (lf 31724755626) (lf 31724755626)) (node (lf 31867642573) (lf 12250333583368) (lf 31867642573) (lf 31867642573)) (node (lf 122479) (lf 13080607613988) (lf 122479) (lf 122479))) (node (node (lf 7259957204161670) (lf 16512031144976) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 30696981) (lf 24444433462) (lf 30696981) (lf 30696981)) (node (lf 109267) (lf 12938336279564) (lf 109267) (lf 109267)) (node (lf 64349909) (lf 8598065800838182) (lf 64349909) (lf 64349909))) (node (node (lf 29165431433) (lf 20433615896) (lf 29165431433) (lf 29165431433)) (node (lf 32799291) (lf 32244817984) (lf 32799291) (lf 32799291)) (node (lf 114331) (lf 13494268229644) (lf 114331) (lf 114331)) (node (lf 206089) (lf 15969252575280) (lf 206089) (lf 206089))) (node (node (lf 86569) (lf 23370685470) (lf 86569) (lf 86569)) (node (lf 8036632260609156) (lf 28369254436) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29150791) (lf 12664262647828) (lf 29150791) (lf 29150791)) (node (lf 218445) (lf 8177093236006972) (lf 218445) (lf 218445)))) (node (node (node (lf 22720877189) (lf 34142485534) (lf 22720877189) (lf 22720877189)) (node (lf 8468057615) (lf 16515252387880) (lf 8468057615) (lf 8468057615)) (node (lf 32132931271) (lf 18266212360) (lf 32132931271) (lf 32132931271)) (node (lf 34288819887) (lf 15968178829348) (lf 34288819887) (lf 34288819887))) (node (node (lf 10876099081) (lf 8948807059921936) (lf 10876099081) (lf 10876099081)) (node (lf 5586648824694721558) (lf 17479207796790) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600133718083732) (lf 26324518924) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 126697) (lf 6908391831135274) (lf 126697) (lf 126697))) (node (node (lf 49362068) (lf 8948808133663768) (lf 49362068) (lf 49362068)) (node (lf 17062723119) (lf 16520084242508) (lf 17062723119) (lf 17062723119)) (node (lf 113365) (lf 16386402865164) (lf 113365) (lf 113365)) (node (lf 199973) (lf 8175442626375730) (lf 199973) (lf 199973))) (node (node (lf 14103628297) (lf 26862449694) (lf 14103628297) (lf 14103628297)) (node (lf 14112033289) (lf 15972892725286) (lf 14112033289) (lf 14112033289)) (node (lf 12674084652486696) (lf 8386544833949716) (lf 12674084652486696) (lf 12674084652486696)) (node (lf 212315) (lf 8600957656027216) (lf 212315) (lf 212315))))) (node (node (node (node (lf 75399) (lf 207213) (lf 75399) (lf 75399)) (node (lf 31452649643) (lf 16519547359262) (lf 31452649643) (lf 31452649643)) (node (lf 8177645701663940) (lf 32002333744) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248651) (lf 14315952294948) (lf 62248651) (lf 62248651))) (node (node (lf 44906123) (lf 32263430208) (lf 44906123) (lf 44906123)) (node (lf 15183667759) (lf 23110647852) (lf 15183667759) (lf 15183667759)) (node (lf 15187876425) (lf 14311925768200) (lf 15187876425) (lf 15187876425)) (node (lf 15195230801) (lf 16386939738148) (lf 15195230801) (lf 15195230801))) (node (node (lf 22293011) (lf 7191375148781584) (lf 22293011) (lf 22293011)) (node (lf 8668436978558102) (lf 32241664058) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126663) (lf 13491852301324) (lf 126663) (lf 126663)) (node (lf 13378667733375068) (lf 13492926047280) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 26147) (lf 8458013627158552) (lf 26147) (lf 26147)) (node (lf 17071677) (lf 15352396292104) (lf 17071677) (lf 17071677)) (node (lf 117443) (lf 16786641674254) (lf 117443) (lf 117443)) (node (lf 219445) (lf 6697974670850104) (lf 219445) (lf 219445)))) (node (node (node (lf 51712645) (lf 217469) (lf 51712645) (lf 51712645)) (node (lf 6588484109) (lf 28486707230) (lf 6588484109) (lf 6588484109)) (node (lf 14649955909) (lf 15349993995324) (lf 14649955909) (lf 14649955909)) (node (lf 32408721101) (lf 23903887396) (lf 32408721101) (lf 32408721101))) (node (node (lf 4866635141830415366) (lf 10464712994832) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32528492178) (lf 17478134035502) (lf 32528492178) (lf 32528492178)) (node (lf 32401366673) (lf 6909211901459464) (lf 32401366673) (lf 32401366673)) (node (lf 16593399697616) (lf 16789862899750) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 40185491) (lf 11565283687448) (lf 40185491) (lf 40185491)) (node (lf 24878076056) (lf 14596199980096) (lf 24878076056) (lf 24878076056)) (node (lf 63069) (lf 13492926047244) (lf 63069) (lf 63069)) (node (lf 66973375) (lf 14318905096240) (lf 66973375) (lf 66973375))) (node (node (lf 24606232199) (lf 14591099686942) (lf 24606232199) (lf 24606232199)) (node (lf 5840188786643076100) (lf 15349983509524) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 12939141597204) (lf 30722597) (lf 30722597)) (node (lf 222127) (lf 8319479455993912) (lf 222127) (lf 222127)))) (node (node (node (lf 52252295) (lf 26217568286) (lf 52252295) (lf 52252295)) (node (lf 8468586027) (lf 7260510164118568) (lf 8468586027) (lf 8468586027)) (node (lf 16247379040970) (lf 13487288883208) (lf 16247379040970) (lf 16247379040970)) (node (lf 17074804303) (lf 16241715602468) (lf 17074804303) (lf 17074804303))) (node (node (lf 74257) (lf 11564214669328) (lf 74257) (lf 74257)) (node (lf 14961173) (lf 13768341880886) (lf 14961173) (lf 14961173)) (node (lf 109141) (lf 19873671180) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 8388196517322790) (lf 33353271) (lf 33353271))) (node (node (lf 14868143221908) (lf 7048439709847576) (lf 14868143221908) (lf 14868143221908)) (node (lf 16794286637) (lf 8458294947518536) (lf 16794286637) (lf 16794286637)) (node (lf 128715) (lf 16380497262604) (lf 128715) (lf 128715)) (node (lf 206093) (lf 15970863194160) (lf 206093) (lf 206093))) (node (node (lf 14103629349) (lf 17478134029342) (lf 14103629349) (lf 14103629349)) (node (lf 20745735) (lf 29985120292) (lf 20745735) (lf 20745735)) (node (lf 61198023) (lf 16237689069588) (lf 61198023) (lf 61198023)) (node (lf 201041) (lf 7331843934292030) (lf 201041) (lf 201041)))) (node (node (node (lf 22722978441) (lf 26218102830) (lf 22722978441) (lf 22722978441)) (node (lf 32123999911) (lf 13766469128232) (lf 32123999911) (lf 32123999911)) (node (lf 8389164252632262) (lf 14311925762056) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291535) (lf 13494536666148) (lf 34288291535) (lf 34288291535))) (node (node (lf 12853769) (lf 12526297312272) (lf 12853769) (lf 12853769)) (node (lf 25684176563) (lf 28476211258) (lf 25684176563) (lf 25684176563)) (node (lf 42567) (lf 31972673548) (lf 42567) (lf 42567)) (node (lf 125625) (lf 6908804147998762) (lf 125625) (lf 125625))) (node (node (lf 57768084) (lf 12527378394136) (lf 57768084) (lf 57768084)) (node (lf 17062196791) (lf 16520352677966) (lf 17062196791) (lf 17062196791)) (node (lf 65119) (lf 11426502035470) (lf 65119) (lf 65119)) (node (lf 197927) (lf 7331292567861298) (lf 197927) (lf 197927))) (node (node (lf 14107824649) (lf 25195550) (lf 14107824649) (lf 14107824649)) (node (lf 5912387942937561096) (lf 14524550246442) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 61197993) (lf 8597925945964564) (lf 61197993) (lf 61197993)) (lf 211297)))) (node (node (node (node (lf 99987) (lf 216433) (lf 99987) (lf 99987)) (node (lf 88621) (lf 14595931543582) (lf 88621) (lf 88621)) (node (lf 8177645701663880) (lf 14527773581362) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772907) (lf 16789862894628) (lf 62772907) (lf 62772907))) (node (node (lf 9432437527680004) (lf 27431583820) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 15183667753) (lf 7261747651579948) (lf 15183667753) (lf 15183667753)) (node (lf 15187876369) (lf 16785836367880) (lf 15187876369) (lf 15187876369)) (node (lf 12955629021863984) (lf 6274522836128806) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 28628560531) (lf 7262018771392528) (lf 28628560531) (lf 28628560531)) (node (lf 94777) (lf 14183076237376) (lf 94777) (lf 94777)) (node (lf 25473621) (lf 16790399767564) (lf 25473621) (lf 25473621)) (node (lf 6849877879488034876) (lf 16379155080240) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 5263725831013024772) (lf 8458425944022040) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17070649) (lf 58476556) (lf 17070649) (lf 17070649)) (node (lf 124651) (lf 8597650262749198) (lf 124651) (lf 124651)) (node (lf 210235) (lf 8597930777802808) (lf 210235) (lf 210235)))) (node (node (node (lf 10228231) (lf 211867) (lf 10228231) (lf 10228231)) (node (lf 14642600461) (lf 34124382238) (lf 14642600461) (lf 14642600461)) (node (lf 14649952781) (lf 16795926849616) (lf 14649952781) (lf 14649952781)) (node (lf 32408717997) (lf 26324525092) (lf 32408717997) (lf 32408717997))) (node (node (lf 27821153931) (lf 12526286289936) (lf 27821153931) (lf 27821153931)) (node (lf 14968357) (lf 23379083310) (lf 14968357) (lf 14968357)) (node (lf 32401363601) (lf 8388192490790920) (lf 32401363601) (lf 32401363601)) (node (lf 65923827) (lf 8386134933005350) (lf 65923827) (lf 65923827))) (node (node (lf 48049799) (lf 20416314392) (lf 48049799) (lf 48049799)) (node (lf 5658706694147429402) (lf 17482429013056) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 6237280849675981850) (lf 16379155080204) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 130288) (lf 16792815695920) (lf 130288) (lf 130288))) (node (node (lf 31052357287) (lf 17477328719902) (lf 31052357287) (lf 31052357287)) (node (lf 27567426181) (lf 29975139364) (lf 27567426181) (lf 27567426181)) (node (lf 61196997) (lf 16237689063444) (lf 61196997) (lf 61196997)) (node (lf 209221) (lf 8601229312710712) (lf 209221) (lf 209221)))) (node (node (node (lf 4758337232222555140) (lf 51150878) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6589009423) (lf 14178781262888) (lf 6589009423) (lf 6589009423)) (node (lf 14919441991) (lf 5991119685426184) (lf 14919441991) (lf 14919441991)) (node (lf 6597218146260130862) (lf 14318368223268) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10876100109) (lf 11564231970832) (lf 10876100109) (lf 10876100109)) (node (lf 30702117) (lf 16517131436086) (lf 30702117) (lf 30702117)) (node (lf 6128983214411523092) (lf 16787446966284) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126695) (lf 12667215437866) (lf 126695) (lf 126695))) (node (node (lf 79387) (lf 11840167893016) (lf 79387) (lf 79387)) (node (lf 8740697655) (lf 16519547371592) (lf 8740697655) (lf 8740697655)) (node (lf 113245) (lf 16380765699084) (lf 113245) (lf 113245)) (node (lf 206095) (lf 16248963387440) (lf 206095) (lf 206095))) (node (node (lf 7661178377) (lf 14043220831262) (lf 7661178377) (lf 7661178377)) (node (lf 60661447) (lf 32002333732) (lf 60661447) (lf 60661447)) (node (lf 60657319) (lf 6697282644239380) (lf 60657319) (lf 60657319)) (node (lf 214357) (lf 8319480261300286) (lf 214357) (lf 214357)))) (node (node (node (lf 5921439234722948) (lf 16806947) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 25681546895) (lf 14178793331752) (lf 25681546895) (lf 25681546895)) (node (lf 8389164117101710) (lf 6485350165793800) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8953355324476590) (lf 16380765699108) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 28089589385) (lf 19352548368) (lf 28089589385) (lf 28089589385)) (node (lf 25684176551) (lf 34124365882) (lf 25684176551) (lf 25684176551)) (node (lf 60951) (lf 12941557517324) (lf 60951) (lf 60951)) (node (lf 119481) (lf 7331291494119466) (lf 119481) (lf 119481))) (node (node (lf 17055257) (lf 20433630232) (lf 17055257) (lf 17055257)) (node (lf 8470158879) (lf 16521157984340) (lf 8470158879) (lf 8470158879)) (node (lf 25475665) (lf 13075775768590) (lf 25475665) (lf 25475665)) (node (lf 197931) (lf 8386961177345074) (lf 197931) (lf 197931))) (node (node (lf 24740449416) (lf 26862452766) (lf 24740449416) (lf 24740449416)) (node (lf 27030030985) (lf 14527771484202) (lf 27030030985) (lf 27030030985)) (node (lf 61197001) (lf 8599300335509524) (lf 61197001) (lf 61197001)) (lf 218465))))) (node (node (node (node (node (lf 34311) (lf 209251) (lf 34311) (lf 34311)) (node (lf 87595) (lf 32241647646) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 28369254448) (lf 28104297097) (lf 28104297097)) (node (lf 8460291869348008) (lf 11704602217508) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 7048439728771716) (lf 26894700608) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16378768215182) (lf 12530055408684) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892384785) (lf 7330049980126216) (lf 10892384785) (lf 10892384785)) (node (lf 123505) (lf 16793889441828) (lf 123505) (lf 123505))) (node (node (lf 54600328) (lf 14038120562704) (lf 54600328) (lf 54600328)) (node (lf 25683650215) (lf 14183613110330) (lf 25683650215) (lf 25683650215)) (node (lf 111255) (lf 16377544461324) (lf 111255) (lf 111255)) (node (lf 33356411) (lf 8176266186360874) (lf 33356411) (lf 33356411))) (node (node (lf 17052177) (lf 20426293272) (lf 17052177) (lf 17052177)) (node (lf 34275684015) (lf 28355610632) (lf 34275684015) (lf 34275684015)) (node (lf 54887) (lf 6626088460504078) (lf 54887) (lf 54887)) (node (lf 198961) (lf 8388198127935538) (lf 198961) (lf 198961)))) (node (node (node (lf 5511685) (lf 215971) (lf 5511685) (lf 5511685)) (node (lf 8199099941) (lf 14596199980062) (lf 8199099941) (lf 8199099941)) (node (lf 54368971) (lf 15349992946744) (lf 54368971) (lf 54368971)) (node (lf 16806894181) (lf 13079533868068) (lf 16806894181) (lf 16806894181))) (node (node (lf 9434640309819908) (lf 32555075) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 5480322201191206928) (lf 14591639726124) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 6056784125626454032) (lf 7331012052807688) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 63299305) (lf 12941557522470) (lf 63299305) (lf 63299305))) (node (node (lf 55913093) (lf 8458424870280208) (lf 55913093) (lf 55913093)) (node (lf 17068585) (lf 17481623703616) (lf 17068585) (lf 17068585)) (node (lf 56994505) (lf 26324525068) (lf 56994505) (lf 56994505)) (node (lf 13449173914926142) (lf 14318368223280) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 5298136284355380230) (lf 17475181264920) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 38467) (lf 29979867148) (lf 38467) (lf 38467)) (node (lf 30724709) (lf 8599299530203150) (lf 30724709) (lf 30724709)) (node (lf 220475) (lf 8386961982651448) (lf 220475) (lf 220475)))) (node (node (node (lf 39654023) (lf 26210221072) (lf 39654023) (lf 39654023)) (node (lf 31859235499) (lf 6415535471877160) (lf 31859235499) (lf 31859235499)) (node (lf 31864494795) (lf 18263054344) (lf 31864494795) (lf 31864494795)) (node (lf 16524545464492) (lf 32779558948) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 27829018247) (lf 14175560023056) (lf 27829018247) (lf 27829018247)) (node (lf 30702131) (lf 16516057710638) (lf 30702131) (lf 30702131)) (node (lf 16520779501712) (lf 19071507468) (lf 16520779501712) (lf 16520779501712)) (node (lf 125557) (lf 8175715893671974) (lf 125557) (lf 125557))) (node (node (lf 24870465173) (lf 14588952198168) (lf 24870465173) (lf 24870465173)) (node (lf 17070651) (lf 32241664064) (lf 17070651) (lf 17070651)) (node (lf 113307) (lf 15967641956364) (lf 113307) (lf 113307)) (node (lf 220075) (lf 16380765699120) (lf 220075) (lf 220075))) (node (node (lf 15828877659782) (lf 23117977630) (lf 15828877659782) (lf 15828877659782)) (node (lf 8036632798268098) (lf 29977240612) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29151847) (lf 6485626654315540) (lf 29151847) (lf 29151847)) (node (lf 200011) (lf 8598068753628220) (lf 200011) (lf 200011)))) (node (node (node (lf 27017941639) (lf 51167262) (lf 27017941639) (lf 27017941639)) (node (lf 14910510631) (lf 14178781265960) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485732878) (lf 10188748761096) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409243343) (lf 13081949796388) (lf 32409243343) (lf 32409243343))) (node (node (lf 10884489743) (lf 11976533105680) (lf 10884489743) (lf 10884489743)) (node (lf 10844766130430996) (lf 14592981903414) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 8600134121530564) (lf 24710760460) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973367) (lf 16240641859626) (lf 66973367) (lf 66973367))) (node (node (lf 79499) (lf 7471064494922776) (lf 79499) (lf 79499)) (node (lf 8740695583) (lf 14183625169996) (lf 8740695583) (lf 8740695583)) (node (lf 32815701) (lf 15970863194124) (lf 32815701) (lf 32815701)) (node (lf 217375) (lf 6627330242932786) (lf 217375) (lf 217375))) (node (node (lf 14105727525) (lf 24460160030) (lf 14105727525) (lf 14105727525)) (node (lf 10890808841) (lf 29974093862) (lf 10890808841) (lf 10890808841)) (node (lf 12674084653025320) (lf 6697694961102868) (lf 12674084653025320) (lf 12674084653025320)) (node (lf 214359) (lf 8599306777960516) (lf 214359) (lf 214359))))) (node (node (node (node (lf 75397) (lf 207209) (lf 75397) (lf 75397)) (node (lf 31587130027) (lf 14183076237342) (lf 31587130027) (lf 31587130027)) (node (lf 31329723081) (lf 31197024304) (lf 31329723081) (lf 31329723081)) (node (lf 29152811) (lf 12941557517348) (lf 29152811) (lf 29152811))) (node (node (lf 11279883) (lf 25198627) (lf 11279883) (lf 11279883)) (node (lf 6589010449) (lf 14041878659116) (lf 6589010449) (lf 6589010449)) (node (lf 13040393745) (lf 12937530990600) (lf 13040393745) (lf 13040393745)) (node (lf 15195755089) (lf 16795500060708) (lf 15195755089) (lf 15195755089))) (node (node (lf 47001235) (lf 16512031162384) (lf 47001235) (lf 47001235)) (node (lf 33201942183) (lf 16520352668730) (lf 33201942183) (lf 33201942183)) (node (lf 114375) (lf 12667215434764) (lf 114375) (lf 114375)) (node (lf 66975475) (lf 12668289180720) (lf 66975475) (lf 66975475))) (node (node (lf 18979) (lf 7191376222523416) (lf 18979) (lf 18979)) (node (lf 34141465774) (lf 29966229512) (lf 34141465774) (lf 34141465774)) (node (lf 118501) (lf 13075775774734) (lf 118501) (lf 118501)) (node (lf 211253) (lf 8600953629495346) (lf 211253) (lf 211253)))) (node (node (node (lf 18098693) (lf 212349) (lf 18098693) (lf 18098693)) (node (lf 14645746219) (lf 17482429013022) (lf 14645746219) (lf 14645746219)) (node (lf 54367883) (lf 16795920558136) (lf 54367883) (lf 54367883)) (node (lf 16805829165) (lf 16240641856548) (lf 16805829165) (lf 16805829165))) (node (node (lf 10615529999) (lf 6414020422152208) (lf 10615529999) (lf 10615529999)) (node (lf 32662972051) (lf 7260510969424942) (lf 32662972051) (lf 32662972051)) (node (lf 28105874065) (lf 6909074462504968) (lf 28105874065) (lf 28105874065)) (node (lf 32408720081) (lf 15965226033190) (lf 32408720081) (lf 32408720081))) (node (node (lf 14430743) (lf 17474107523088) (lf 14430743) (lf 14430743)) (node (lf 48590505) (lf 16520084232256) (lf 48590505) (lf 48590505)) (node (lf 56988313) (lf 31972679692) (lf 56988313) (lf 56988313)) (node (lf 66975471) (lf 16792278822960) (lf 66975471) (lf 66975471))) (node (node (lf 24607806119) (lf 22563803166) (lf 24607806119) (lf 24607806119)) (node (lf 100933) (lf 28358756372) (lf 100933) (lf 100933)) (node (lf 28625477) (lf 19876825108) (lf 28625477) (lf 28625477)) (node (lf 213313) (lf 8177092699136056) (lf 213313) (lf 213313)))) (node (node (node (lf 43851399) (lf 26212335640) (lf 43851399) (lf 43851399)) (node (lf 61962413) (lf 8456229068233768) (lf 61962413) (lf 61962413)) (node (lf 31867640517) (lf 12662652016648) (lf 31867640517) (lf 31867640517)) (node (lf 17075330639) (lf 13492926047268) (lf 17075330639) (lf 17075330639))) (node (node (lf 14179603914378) (lf 19359874064) (lf 14179603914378) (lf 14179603914378)) (node (lf 16020005) (lf 24452822070) (lf 16020005) (lf 16020005)) (node (lf 108227) (lf 13075775757324) (lf 108227) (lf 108227)) (node (lf 64342741) (lf 8176265649489958) (lf 64342741) (lf 64342741))) (node (node (lf 29173822101) (lf 17475181231128) (lf 29173822101) (lf 29173822101)) (node (lf 16793237037) (lf 34124396608) (lf 16793237037) (lf 16793237037)) (node (lf 108235) (lf 14318905096204) (lf 108235) (lf 108235)) (node (lf 198925) (lf 16244131530800) (lf 198925) (lf 198925))) (node (node (lf 6587436581) (lf 14591904996382) (lf 6587436581) (lf 6587436581)) (node (lf 8036632797480068) (lf 29979867172) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 13076581081108) (lf 29150759) (lf 29150759)) (node (lf 210255) (lf 8388199470112828) (lf 210255) (lf 210255)))) (node (node (node (lf 27015844485) (lf 26216546344) (lf 27015844485) (lf 27015844485)) (node (lf 14910508559) (lf 22581116968) (lf 14910508559) (lf 14910508559)) (node (lf 28105870991) (lf 12662652028936) (lf 28105870991) (lf 28105870991)) (node (lf 32409231023) (lf 16243057784868) (lf 32409231023) (lf 32409231023))) (node (node (lf 12853773) (lf 12526287350800) (lf 12853773) (lf 12853773)) (node (lf 5588619561984091174) (lf 26862452794) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 45639) (lf 27938277388) (lf 45639) (lf 45639)) (node (lf 126649) (lf 7330604299346986) (lf 126649) (lf 126649))) (node (node (lf 57750676) (lf 12527361092632) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 27412971596) (lf 17062723103) (lf 17062723103)) (node (lf 113357) (lf 16798721298444) (lf 113357) (lf 113357)) (node (lf 202021) (lf 8316180115779634) (lf 202021) (lf 202021))) (node (node (lf 7663276553) (lf 27400369182) (lf 7663276553) (lf 7663276553)) (node (lf 14114132489) (lf 22838796330) (lf 14114132489) (lf 14114132489)) (node (lf 63296231) (lf 8597651068055572) (lf 63296231) (lf 63296231)) (node (lf 217435) (lf 8390126299830352) (lf 217435) (lf 217435))))) (node (node (node (node (lf 99975) (lf 201071) (lf 99975) (lf 99975)) (node (lf 16103756617354) (lf 26876088350) (lf 16103756617354) (lf 16103756617354)) (node (lf 7614145052117128) (lf 14524552343602) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248619) (lf 15965226028068) (lf 62248619) (lf 62248619))) (node (node (lf 53302923) (lf 51181632) (lf 53302923) (lf 53302923)) (node (lf 15179472401) (lf 16515789258796) (lf 15179472401) (lf 15179472401)) (node (lf 10891858449) (lf 15961199501320) (lf 10891858449) (lf 10891858449)) (node (lf 15195230769) (lf 16799258171428) (lf 15195230769) (lf 15195230769))) (node (node (lf 22295061) (lf 13763247902736) (lf 22295061) (lf 22295061)) (node (lf 8668024526163094) (lf 32555066) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 102039) (lf 14316489167884) (lf 102039) (lf 102039)) (node (lf 13378667733375036) (lf 14317562913840) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 11817509) (lf 7262019845134360) (lf 11817509) (lf 11817509)) (node (lf 17071673) (lf 15971274248200) (lf 17071673) (lf 17071673)) (node (lf 120551) (lf 8597237945885710) (lf 120551) (lf 120551)) (node (lf 210231) (lf 6909080904955960) (lf 210231) (lf 210231)))) (node (node (node (lf 51718789) (lf 219517) (lf 51718789) (lf 51718789)) (node (lf 14642600485) (lf 17483234322462) (lf 14642600485) (lf 14642600485)) (node (lf 14651005509) (lf 14526166108222) (lf 14651005509) (lf 14651005509)) (node (lf 32408721069) (lf 24710766628) (lf 32408721069) (lf 32408721069))) (node (node (lf 4866635143709728266) (lf 11564209945616) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 63530642) (lf 13767268139054) (lf 63530642) (lf 63530642)) (node (lf 32401365705) (lf 7331424369671176) (lf 32401365705) (lf 32401365705)) (node (lf 30729779) (lf 6486178826052646) (lf 30729779) (lf 30729779))) (node (node (lf 40185479) (lf 11840162642968) (lf 40185479) (lf 40185479)) (node (lf 8471737907) (lf 27674057792) (lf 8471737907) (lf 8471737907)) (node (lf 47643) (lf 14317562913804) (lf 47643) (lf 47643)) (node (lf 66969279) (lf 15968178829360) (lf 66969279) (lf 66969279))) (node (node (lf 31052354215) (lf 22573764638) (lf 31052354215) (lf 31052354215)) (node (lf 5840189336935760900) (lf 15352399437844) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 26511909) (lf 13076581074964) (lf 26511909) (lf 26511909)) (node (lf 200005) (lf 8389848200695864) (lf 200005) (lf 200005)))) (node (node (node (lf 70153) (lf 26218093598) (lf 70153) (lf 70153)) (node (lf 6589011471) (lf 12529518537768) (lf 6589011471) (lf 6589011471)) (node (lf 16247378252996) (lf 14311925749768) (lf 16247378252996) (lf 16247378252996)) (node (lf 17074802255) (lf 16791473513508) (lf 17074802255) (lf 17074802255))) (node (node (lf 2285640201) (lf 11564216242192) (lf 2285640201) (lf 2285640201)) (node (lf 30700069) (lf 14043220836406) (lf 30700069) (lf 30700069)) (node (lf 15725791765) (lf 12664262633484) (lf 15725791765) (lf 15725791765)) (node (lf 31247927) (lf 8600952018882598) (lf 31247927) (lf 31247927))) (node (node (lf 7612489329617032) (lf 7259545943953432) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 32799277) (lf 14183080959048) (lf 32799277) (lf 32799277)) (node (lf 104091) (lf 14319173532684) (lf 104091) (lf 104091)) (node (lf 197903) (lf 16245742149680) (lf 197903) (lf 197903))) (node (node (lf 7663276583) (lf 24442858526) (lf 7663276583) (lf 7663276583)) (node (lf 54366919) (lf 31193878564) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 16375128547348) (lf 61197991) (lf 61197991)) (node (lf 209233) (lf 8387375104821310) (lf 209233) (lf 209233)))) (node (node (node (lf 27017945737) (lf 26218119214) (lf 27017945737) (lf 27017945737)) (node (lf 25681548943) (lf 13766476468264) (lf 25681548943) (lf 25681548943)) (node (lf 7825252091006094) (lf 15961199495176) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288291503) (lf 14319173532708) (lf 34288291503) (lf 34288291503))) (node (node (lf 21242377) (lf 12526304652304) (lf 21242377) (lf 21242377)) (node (lf 24878343847) (lf 25198650) (lf 24878343847) (lf 24878343847)) (node (lf 61011) (lf 32779552780) (lf 61011) (lf 61011)) (node (lf 64344761) (lf 7331016616210474) (lf 64344761) (lf 64344761))) (node (node (lf 16530959) (lf 20417901592) (lf 16530959) (lf 16530959)) (node (lf 8471207455) (lf 27681407054) (lf 8471207455) (lf 8471207455)) (node (lf 48671) (lf 19071518734) (lf 48671) (lf 48671)) (node (lf 202023) (lf 8597929972496434) (lf 202023) (lf 202023))) (node (node (lf 24874667657) (lf 32241644574) (lf 24874667657) (lf 24874667657)) (node (lf 5912387943877872648) (lf 14525355555882) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 63296229) (lf 7331425980283924) (lf 63296229) (lf 63296229)) (lf 213345)))) (node (node (node (node (lf 13351210519684) (lf 218023) (lf 13351210519684) (lf 13351210519684)) (node (lf 6588487205) (lf 27405621278) (lf 6588487205) (lf 6588487205)) (node (lf 8177645701662856) (lf 15971285258290) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65918635) (lf 22829618212) (lf 65918635) (lf 65918635))) (node (node (lf 9434636550935556) (lf 27700019278) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 15179469329) (lf 13767005999148) (lf 15179469329) (lf 15179469329)) (node (lf 15192072777) (lf 7330599735944200) (lf 15192072777) (lf 15192072777)) (node (lf 12955629020815408) (lf 8174478943081510) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 55913107) (lf 14038125811728) (lf 55913107) (lf 55913107)) (node (lf 17068599) (lf 14595394670656) (lf 17068599) (lf 17068599)) (node (lf 23374409) (lf 23903887372) (lf 23374409) (lf 23374409)) (node (lf 13378666925963324) (lf 16791473513520) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 85543) (lf 14588955371544) (lf 85543) (lf 85543)) (node (lf 17070641) (lf 28364526604) (lf 17070641) (lf 17070641)) (node (lf 120515) (lf 7331287736023054) (lf 120515) (lf 120515)) (node (lf 212283) (lf 6909218343910456) (lf 212283) (lf 212283)))) (node (node (node (lf 6036999) (lf 213375) (lf 6036999) (lf 6036999)) (node (lf 8199096845) (lf 32244817950) (lf 8199096845) (lf 8199096845)) (node (lf 5984586550283113540) (lf 16797537462352) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32408705709) (lf 27938283556) (lf 32408705709) (lf 32408705709))) (node (node (lf 23526186631) (lf 19342572560) (lf 23526186631) (lf 23526186631)) (node (lf 14968341) (lf 16516057694254) (lf 14968341) (lf 14968341)) (node (lf 16520780028104) (lf 8599298724896776) (lf 16520780028104) (lf 16520780028104)) (node (lf 64349875) (lf 6697697377021990) (lf 64349875) (lf 64349875))) (node (node (lf 12527385519238) (lf 20417887256) (lf 12527385519238) (lf 12527385519238)) (node (lf 5660817894048293930) (lf 28479367232) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114397) (lf 16791473513484) (lf 114397) (lf 114397)) (node (lf 201987) (lf 13494536666160) (lf 201987) (lf 201987))) (node (node (lf 31050256007) (lf 23100676126) (lf 31050256007) (lf 31050256007)) (node (lf 30791799493) (lf 21782564) (lf 30791799493) (lf 30791799493)) (node (lf 64346853) (lf 16375128541204) (lf 64346853) (lf 64346853)) (node (lf 211273) (lf 8601366751665208) (lf 211273) (lf 211273)))) (node (node (node (lf 20573393543) (lf 26894700574) (lf 20573393543) (lf 20573393543)) (node (lf 14911036967) (lf 22573773864) (lf 14911036967) (lf 14911036967)) (node (lf 14919441935) (lf 9776431897608) (lf 14919441935) (lf 14919441935)) (node (lf 6597710796860988462) (lf 15967641956388) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 4464137) (lf 11839094151184) (lf 4464137) (lf 4464137)) (node (lf 30702101) (lf 24460165174) (lf 30702101) (lf 30702101)) (node (lf 6128983214008076308) (lf 22290122764) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 126647) (lf 12942094393386) (lf 126647) (lf 126647))) (node (node (lf 8140307) (lf 11840176281624) (lf 8140307) (lf 8140307)) (node (lf 8740697647) (lf 26876100680) (lf 8740697647) (lf 8740697647)) (node (lf 25475669) (lf 16793084132364) (lf 25475669) (lf 25475669)) (node (lf 208143) (lf 16386402865200) (lf 208143) (lf 208143))) (node (node (lf 14107824679) (lf 14180660309022) (lf 14107824679) (lf 14107824679)) (node (lf 54365831) (lf 32804497444) (lf 54365831) (lf 54365831)) (node (lf 8671741968485542) (lf 7330601346556948) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 217429) (lf 8389849006002238) (lf 217429) (lf 217429)))) (node (node (node (lf 7047339141565572) (lf 17596474) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 32123997839) (lf 14591102855208) (lf 32123997839) (lf 32123997839)) (node (lf 107089) (lf 7329775102217224) (lf 107089) (lf 107089)) (node (lf 8460704723606702) (lf 16793084132388) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 38083720) (lf 16512031159312) (lf 38083720) (lf 38083720)) (node (lf 25684176535) (lf 14183076237370) (lf 25684176535) (lf 25684176535)) (node (lf 6165082517612825622) (lf 13078996995084) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 111289) (lf 8316453919946794) (lf 111289) (lf 111289))) (node (node (lf 25443865) (lf 13764315349016) (lf 25443865) (lf 25443865)) (node (lf 17062194735) (lf 28486713428) (lf 17062194735) (lf 17062194735)) (node (lf 25473617) (lf 13488094201870) (lf 25473617) (lf 25473617)) (node (lf 199979) (lf 8598067411450930) (lf 199979) (lf 199979))) (node (node (lf 31186834086) (lf 27400372254) (lf 31186834086) (lf 31186834086)) (node (lf 31327621831) (lf 15971283161130) (lf 31327621831) (lf 31327621831)) (node (lf 61196969) (lf 8319474624155668) (lf 61196969) (lf 61196969)) (lf 220075))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54aa1ea4ae620b089a201881c6b20b962032b782dd87ee1fe548883a20d89721d7a1fa54761ff1eb896620e61fb314a1f7211887d87cc066041a1ef00a825187ac2fe4e061e728c82a9878caf21eb8a35877c5b21709cb1201c80628d4f9b3ff8f993e0cfc241b48831e988821f98f823e44fb709c82ad1f8cfb61f861db25e80ee0a98a2e20e61cb244a1c9875e11a1d14f874138f85874c902551507741e8aea41d8e49873ce162ba86ea36a8e493dfcf9e3df49b726489b5872c7a61fb4e870048fe63a161c72dc8b45842ca2e0a94fc33ff8fc13e7d07a3e745e727989e217949cf26689cd803c99a842503b40f9039766c5967895d7375c9d9a1659c210fadd5e0faa00d870d05e3d761bf28b8a2a18a61bb2138ab5189c80228d46231888a3218961b7091827229582a986cc0ee80961af80a82dd86ac0d602f803d869c2c6868605b266a059868c5e23ccc6823cc8f3f4188f3d867c9921d889b1866ce0e5224f2f41e8f2d854e1520a84fcb41e8fca27f61973708dca2d16057266a0553d9cf6a3d961934218fa340f8fa1863ca4624f8b01862c06602fa02a0b9618725a88f5860c5e23cdd04e3cd548736e8db22d153534d49485846e11a41d617f3888e1e2d1617b2688e1e36249d72668ad6275617726689d5273c77227361732b7895e21388a185bcb72322616b26689cd3fecffe3fe410f1ed8a35042c10a005810d339cce633b8b45859ce121a48e31858c5567b9615f29882a9856c64617861571a68e31854c0be853c0d680a611f298a11d852c6a684461473faa14341e907584fcaea36a86d2392548b2ba8daa1c08e494d4d3520c2948984ecdaa1b4a12584dc24208d803d417d0624174fbb3ee8e32413906584cc5561734fb73ed8f834188f8184bc5561a0612b4138fb9849caea383a112392a123417906241f4ec33ed90623b0601f807905d847c2720aa4ed33ff8ed1846d07a3d6611709c8dce18a61133838e310cec0620ce610f2938ada274610b2b587722744eeb02e8eea4148e91841cc3a33e61032d38bcd830cbba83060ff83f860a823ca362eea08d83fc38a82fcdba82f60fb2ce991183dcb2e83cc0920e360ef839994e0d3993e63a859637a997d83ac43a32260e70d3993e15e98e9827e09e3b660e304a8ab5802c27280260932988db6381434f0d3994e63a85aa16ba091837c09a28d60db0868561834c11e1328415831ca5a3028e05823c0aa0e3603f094997b2b682e5643e06a3b558ff35f85693ddcfe63dd58d306a8139632cb7232158af8258ed55cac3aa63f57272e98b45403c7b600f4efb04681490d3d92a63a834e0e798fe0e685ee0f399762eb839202980aa00a97265caa0c615a457300a85710d3c34e17b98d10d3d92a63f834e12884ba80f84be823434f64a98ea0c7834e4148ed6834900e3be8339403d8ea2da997e63a8b564034efb01498ad0d3d8fe64a834e634435304581b604e434f3be8eea63a831e17583520d38b0e2e7800a020997a632a0d2105990e835cc3a13da089834d8ea11a98ad634c56263a821a634856635f85c265f60cf3438c850d4d8ea0c785d617b98fe0e78351832ca4e28d60c73608e0228d60c302a839182fcbba28d4c3701b8c35406d04a40660bb3088c893c0e0a204e4ea34158ea13b1cf023a08ec582dceea4148f0e15160b32e38d222f3489f22788922ad60af0288a351e7c7521e760ab02a8a35829c09e0e360a33a8a09f4158f11826c3860e280262cb8435825d0523ba6093634997265f500f37b99753bbc1de0504e833a08eed3a2cf0a2c68e8a403608f65e98ca30ea08b0488435821c75602888e62ec87c5820cc8681fcc2630a8ab581ec2d62ad607719785653bfd0563bf607381a8e9d81bcc2e10c606b4148ef922cca560ac48a722c8a86229606721588a9818c02a1ed82522978839817d02a3aacfe63aa605b293a0572b689d5814cea63dcd04a3dc4edf4128edd813cc4204b843165cc21a325cd7e15b4c8f3238b223254ec70c980821328355068d07a3b1419f067802606859130b2856d642c07a2e48355641e02a00f821a0b744ab64184aa64884d264d44ab12c84aa65c590764199121319909812c2ce04b8ab5811c122810cc2e10d4d0b2ed8c223424f8b40f8f8980fd8fe64a84a6643603b0ed839e63b60172bca01580dc4ea80c481320487f628d603330e8cfd20fc83e34d8d327da483f7948d2a795483320f8a0620c4c371d489ca2e1879d30ccc3630c8ab580bca5e0ab602b0b282ce00f602729782b1808cfee2f6d0623ed4bd72f68b062f5601f4188fed220c8462204fa721788f9396caf628d8e5a2ad4e8f3a38fa5806caf21eb884e25588ed805c7ae23d6013361856d803d8f664683be64b4d0730e8435340cd062cb8d01802c662801ca620ac42b73748b450a8c2b628382a1800c12a10c5fff13f83957fec63e1ae85561785ff7155868e1735ff308685697fbc31e0ce5feb7fa805201198a97fad9da01098e5) (ReplayFast.packedGroup 6 0xf42db0b68a8e0ba63573848e318d4cbd28d3cfda3b9634b38590758d1ca0e28b88358d0c7be06088ed8cfcb5662bdfee62b83558cec58e17863373de87694bec97a08352eb4ba85564be63332388985233c846233632f1559efd8cac49e81184918c9ce123148e358c8c2ca158624f89382f10b8c2ca0b8631f3f4906d8c6ce2239c4f2b26e8f2a1736317698845277463133b78ea58c3cc5e38d61333caa1318c2c97a20c5dbf8c2a3128c39dbe11f9a158c4c43e11a8466688630f1138452691630b8c29c72671845a70f630b8c299c211c9c498c2c44611099d18c1c43e11a9a398c0c21609f61ef005a1ed8bfc01a00c82518bec1520bc62f701b879d851ce528518b01207caca26e47ff20787fe28d62f32ea8ba628d62ef2af89b98baca3a2908a3e4c962e715591e98b8c32610f833941dd0762c047232bd87218b7c21a09462db1d889b58b5cf8284462d33609ff18b3cade0b94f2b3f08f2984cc69a84c618336aa1824204eff3bf8f118b2c0f6196827280960371e0824e80d507741d8fe98b1ca5a30088298b0cbae0e5487f28f887d8afc12200f624f89388d18aec5a616889b9335ccd623a62b73648f758acc35e0ff61573088b453ddce128554b1b2c68f761da62af13f8cfd8aae0521da4f7b3de8ee5338ccea3388b458a9cb821e562a337a82a18a7c7c628d629b4168e298a5ce123f362631a08f4f3d390714aec85622b496f25b92ba0918ada89862931eb88e98a3c2720ac628b09b82a589dc4f680c618703b82a154cc8463f3552b36c8d89549caae22a55232e1879946fc7a67fd496f25b952a86191be54c551f2af8a3a2498762410551b060803d46fc22654695262af8a3a4aea27626e8bda3fb8b0223f8942244892646f952254782428a1cade85c884e8a0c79a2e088a989dcd925495fff0279ffd861c96e546952a5498abe28e95328a0951e24987622c08fee2f6a185881c66603a82a1861cd9226c552f36aa221544cbfe2d1538321388f925bd52a54492ba25b80ee4e050e328c82b1408cfa23fd496f5498abe28e953225b90228618bda3fb90e225e938346f83064e050e354792ba29795262af8a3a300883a1eb95222418b01408d382408897a54b50234ae8a5e0a98a2e300883925bd2ba438896e2b7a2823008242408a02a8815513544952587ecdb2159552f0c191bd544d52a54ba1fa46f894a2af8a3a54c8b023fb8bda417a1868a0951e314a27638a8e1254462832b7a26189fc26e887627b1eb898589dcd9254c61fb4ae80ee87e88fe08361fb54b95324ae80ee2978abe28e8b023fb8f922f6a1860a982a228b8dfa87e6187089a185886c972886627302483fd89bc9b289acf8238a62674118409898c6b20ba625f2b3822e861625b0db8dd22ef62572938d9e1dfa169894c08a03f624f3e88ecd043c09a043624b3838e45214c8522d162472d1885a33188e9890c06603f623f21588a188ec7a62324fd72f38fd640562372df8c89409c27a409623303c820d88be02226c622b2b7a1ad3e5c0f22968c0a87f487f1d889b621f8f963ef6227234a192393504326d8bda3fb8b011f8caca1d887e226d4e8f3a39041888ce0e392590b6428835877cb861e561db21388e9827cca6234454f7fba09e153618f2b682dd861cd9226e60d330c8cfd3a1ce862c660632de879580ec35e18c5ff721188c5642ca2a381507b01b8795418cca21bf8e51415c88e2ad505336f8e05413c7ae20a504b0419047019806a274503f09e90330258a351e1c78685a502709d803d408c016818500b297a1d9401c63e7fd45bf16fa1dd3ffcaf2861433b2db83393f9c3228344fe30eca0393dac3c264243570c88355105c326105476b1d287691dbc74a1db48cb2b988c926ec99226e49b326489b126fc99226f4b032b88b01392caea39242f32bb82f1393caea3934e472ba8e45395caea39548d72b988d5234cae623448c72b988c5233cae62334f4f3da8f4d3f4cffe3f44e7f3ff8e7d004d04a0044fd74158fd5212d0562124f6f4158f6d3b6d0563b64fdf41590253e5d03e3e54d734138d7127fd04e27f4f274138f253e3d0623e34f934188f913c8d0623c84fcf41e8fcd3ced07a3ce4f573d590313f6cf564084faf3d58fad3decf563de4ebb3f98eb93a6cfe63a64f534148f513abd0523ab4d734118d712c6d00a2c64fd74018b1929ecfde29e4fd33f88a793f3cfd629e4f8f3f68a7927fcfce27f4e7f3f489fd212cf8e212401339f80110d6cb920c88359847cae286349cf2938ad62734e532ba8e51843c6628476037266a10d64fcbb680d4fa72bc8fa51e3c7521e3479b1d48799362c9a236249db26689d9274c99a27448631d688611e4c7521e447971d4879523bcaf223b47c71d587c523ccaf223c48eb2bc88e923dcaf223d48fb2bc88f939ccaf639c434f0d3993d85ecdc285e621f00fa13609a82a5886c0ee083477b1de88a1885c06a22862132968c02381620f25c820d87ac7b228d52bb)) (q (ReplayFast.packedGroup 6 0x418499716ca3f9212c99635c474f1d38849934caf694b64972afa4d119fcb8619f613f383a13d8fac4a2925625f023a3e988fcade88f433b290a25d0c7c31e0ce65373608b3a2cc8cfe3618e713fde11e24f8ff640e8d41832c99a832653302587fa1f1652f26787562988db628d652b1a4a325949c0ea30365231d4875a2b789762284fbb3648fba26e4e3f2b48e3e1a282d9947ca528db5bb72b69bb5946d05e844651725ca501944c4361245fd37f49eaa3469fd5943c97222864fb6d89bde15e9b813f8d8f693e8fe270b83ca640650b8d1a025941da22120a38d939cdce9395bb72959bb5940c7521d580ee297882d335c96a1d6875633564ff25e80f993ed8f664b9c820e99d5d8b1c7521d5a2c593dca5293ccada27464ef29489d193aca62267875636fa4e709c8a35938c30642464df0bf90b97d3c2fa4335efb7d39cfa15e9ef9936d1121d89119935c17a21788ed934ca3a2c0626b2b3a26a26e5513258904d19fc9ca1e6467b19f8a7619e4e2f2fa951129ace2e29a8e3d8f5c12230ea3d5933c92e5904cd30c19165332ccd23328b45932c71a0d7862d931c2fe4c164c3005801a06964bf5a4a4bb50482fe4c54f6b0bf92a50c8c3223da64a302480f95c7d71e92864b78d38bcd92cc30a4afc31649a526f0c5926d288c2fa0c292bd280ca222bd8a0239e8d5a38164af17e871d5e7c5fa5d3cbae0e257475e797465d384665ce579f92b978611c979d92bc46a11f981192ad0de86a64933018e79912c6de1b193dd602ce9a3b85733111a3e15c8c41e106a4a691283915c7d71e5cc83ca5ec571f0f3a4915c4d7225c497860f4971d5c4c3de0f197115c8d80a5e583ca5c864a72cd837e00f64a35e1971e0f6981d927c092022850d916d4061d893f95f4caf691697d2910a43b90e94155f4e45a2bd93b257097cf1bd95995dcd77260297860e897cd5dce49e5dc83c65f4649f0eb839e5e5649b0248391925e43292587061bc93d5925caf650586ee57e647791d9399924c3e65c4648f5a48306504648b2ed838991fc09e0e1643390ca47d921c70657e57175c597ce5c783a65e157175c5839e0ec97115c5d7160f29771920cc16319647f2bda47e55a86de4e5647f2bd86c21b193a991ed39a55ea4770bf92c9913cbae913646f615a46e91e980a0e883d291d646f615839a5e197960eb83de5dca46e5c4647b0e6839e0f183ca5f4a46e5c864770e698565f3a46e5c76473024838591bc09291acbae0e354b352ca46a5dc83ce5f6646b0ed839e5ec54b35e1981e0ea97cd525e46a525537b91b937a1be94b191bc7061bf935991acaf205781564d964671f2897d918ca4658f645b916a45f1b786d21b193ad916caf691695a61b093d1916caf61ae86ce4fd64578c48139914caf639e644f0e3a44b00b8b45538c6f653864471b19379910c7021ba93d590fcaf6558939a1bd9585905c07a905643b1b995f990dcbb60e364332bd86da1b586be4fd642f2bca42b02281a5909cc1e10564233488b8e2f4641f272a2f5906c082137a415530c6de53064172e78355904cd0e8ee640f31c8b45902cb920d564078508e4d525caf24d5815a52564032eda0a58ffc1de8f863f702781a5615e3f6615980a0f397958fec5a216a9ce58fde3f660783d65e163f70f183e25ec5f737329f720f39e5d7f0dcf216b9fc1177c3e20f59c8d176c5de27e85d98fcc3ce0f699198fbca5a29881058fac28a8c063e7015876a814813d8d4cb8e8d463e30468efd8d4cb568d4a3dd8abcc222ed8d4a238a2ad8f7c0527fb63db1e5806a1024eff30784b21528efe10563d713d842d8f4c11a12984158f3ccb239363cb0bf830a4c263c38f09bd272e85927b556b35ac96aa24496c98f1c5aa15f9c698f0e3c26ef85aa72863c315e857e6dd56a324c96a18efc90a24596a55a8c91a24f96a15acc90624996b18eecc2232163b7023828a7124ccf33387ba23a63b32068b7a01a8799642ca5a64263af29189122c063ab291a3a72b18b018e8c96a35a639f4bf89ce4c048c7421908a3e88ffa23189de2c0639b29580d609282a58e5c2468635e736919c721219e718e4cbfe3815dff01a8b7a20687956edc24627458f763d83ce0ed83e663558f76ed83da0ea98f56eddbb66365aa377f9cda6a8846a79b5dff77f9a5611999e177fc47e11c9c81712c0660415a2377f9c4a68884566745c4b1189c4977fdaa6737845277f638f8e3845a11f9c5d8e3da3611399e58e2c3aa0ed9c714add2b60bf93718e1c3aa0ed9c7566cc05a018805266c60037359a9e11a9e69712c4867125bc78008ab56edc3c27045b636ed9bc672b85b26d85bc716b85aa6f15bb77b89bb61709c918e0e382672843e68f6383114844671a637f6869db611a9c417ffcbb67ff637b2b08b018ddcac224c8b018dccac22498b018dbcada85a4ca33289e8d803ca4e803636b30a88610bacada09382e98d9cb72100597b80a99798d8c17605f803d8d7c2ce0b2a35b03680c2) (ReplayFast.packedGroup 6 0x96b66fb9c6a6fa591671b24fa7199daca5227567671c1a3cd935c9669354be32fc8be1566c6ee5664be32f88b459d8c9769a2675f21581319d6cac638d674b9d2920a25296459d5c8ae229884e262675309c865a932674f1a595f59d2c94224f921d9d1cac6844674324695e59cfc186257a73b21388f19cde01e38d67332af89b19a4c84e9a488f99cbc37a14261bb2bca1b9274c78a27465a3062a5a134ecc9a34e4f6f3db90159cac84e255a2919c9c7ae3ff66fb24fa6f965dd97674483a676967238d881fd9c7c17684d671b24696399c5caae0b767131ee8a35973cac2973659709182a1438c9329654a0b28290e19c3d5ea1b995b19c2dffe101670703ca20d9c0c35e0fe66ff24f893258d66fb24496719bdcb821e766f30bf92fd9bbc7624cf66eb2aba28119fc06e19f55571b395559b9cf563bd54c31b094c19b8c9d2877a1758a1c95e8a166df07f820e25981a5569c6de56964170eca41597bc27a97b66db0be93253ffc1863378ffd9b5cc7e12766d31e989021f966cf0278391893cb822dfa1693a3c9161e981663298e8d587c9161e9816689355871bb9585581c2fe4c055ff57f893e244961d57fd5fe2469605104c2c63848411854e15288066cb03a820d885cace3ee4f4f2b78aae885a029315caae0b944131bb84121a78c561a18f4e38d624f1bb8ca6893609f1e9a09d9aac6ae9aa665b2b3a659837c0a283766c71a18f4e38c66c324195e59afc20a0838176022803d9aeca5e25c88399adc97608362838a088a18b0c0ea0ac840a0fe826e8b064cb9328629555c6d655566b325d82099abc84e25788a938fd05e38f66ab3158a6946fc90246f66a7339a65d9a8c35e373870e18c669f1dc9bb59a6c2fa4cc669787ba2418a2e39629582466ed82ce0b2878a00fa1aa8a266932848ab5403c772293900e031882d970e5c2416668f14a87459a2c6b29a1cc7e22a4e8f34f8e8e23465ef373a5ed236c8da28d60878218a355f3c7025f36667211a6659a0c536541667f41182ad99ecb821e36443297824680da4426ed875299e65531eb8966954667b80aa39599dcad285966733a08ea599bc35e100666b3108861999c90e232500f1d5900d998cea23a5665f373870e39c665b08b8fb9995ce0e38495f9994c53a4ac653f211a53d8c3cad28c34eeb14e94ad0c8c32201e8ee9993e64e563853a526664f146852a54155971b786d65654dcb3728e71992c35e4ac656b242816695a6647341888a990c2ce2ad4a7b3e88a7998fe63e57b86de58c663f1b086f65a552e70be92e598ec2fa4bd4a23288896d98dc6ee55e66330be934d898df3a16d9cc93dde2623dd662f0be969198ac496989cd6208366238d182a5987e0be0e465e72c7a5e5986c75a217a1357f0dfc27d16617061897d984c27218c660f18c8622371856d4bec0ee4be660b1e4806e0b6660713ba045980cb222c98e2597fc21a15b65fb1ef8a3597dc3860e280a682f65f37d182ee6cd4a670e380a618a488b04b8435221c8862998889816e05a1bd86e6576605b58c870256749db276a059818c80a81865ef0dd863595fcb8230a8c8530ccab630ca57d97acc2e32165e72cb8c85978ce123ee65df35e8e25976c15a2325f77188863209d856d7dade567da8d227dd4617185861228d629b384a2968a665d73848e0e58c49db2df8b8227665d32c98b3a32162972bba295973c8462418cb22318e51972ccb205788cd971c08a05da56510acc2e10a65c306882f196fc186805551b05e951996ec18608265b7358820996ce5b21bd870655965b358c86ee56565af1ef88f9816e05a1e589d996acada2ad65a7337818623c60cb2bc87ae83265a3063803d89ce272102659f1ec8bbd8c3ce128c3659b31b8b4589ce27203f630f1a7a30d965c90659c627b20da27a20c65933839075963d68e50382fe4c4658b2e0a2f5935c7ae935622f249876288b8b01961c8f223e87ae26365832dfa31b8eea31a321657f33c886148cc92648c657b363a43f295a43d95dd0460a955a71b386c2569645f91793d24fd65731d1a1c229a656f329a56a3a38d3995acca6233656708f824e00f65630b382e5957cd663589eb9956dbb6295a1de90f627f283a27d879ca0a87965572a28ab20b7610b0b3885e04c5e630828d5614449af6f89f8226b9f8d1cbca06842472b1ca873a1cb8742798472b1ca9e461cf9f291cac7321ca9e414f4c6c24f4655320e882e953cb7a1e7654b0c2a5470c6919d494c302496519346483020c69461464d1920c29251950c93a24c890a4924f3f41f8f3e1a0653f2648aca3e36193394a19223362970b1a2958e6dbb690fa39a877653b09c80ea19682b180ec70e3738272196a03994bc18a3e9644309b80ce0a9643f091a05523dc18633c88f58b6caca8b653d31ae86c64f463fb8fe83020c291698fed2920c691598c9cad28c947e328f87e18fcc6d291063eb8faa43d8f4c4468f456b35a896b18efc91a8ef50630f5a3f135ccdaa))) (q (q (ReplayFast.packedGroup 6 0x32f8b0e330659b2ca8b3e321655b31ea5997bbcc1695642b735f9ce63259f7600e82b5306cc1a8f45a1f2b19eee8ad4f7f69099ce10f9a1d232c7a61d888469b48f7e23268c3364a2eda2fcd923ca425f1ba8daa09768bb4218fa246f68b70e89e51856c972082425f87390823cd825e155a159a2cc31a25b538f4e3896d8c7ca5281549f727d82f17ffe31e8c95b37416a52912bddf279484a612b9d867ff9b358a7e0aa8a75d8b36f8a3575bdd8a706859675b4f330988f31a2bdc1a1649d6d554cace55468ab09b82b1760e8aa7939d820e79cb9a2ae8aa71f83ae70a68ab0e883c675668a764698fa0e798dda28c2260b6689f3cb9ff99f6c1169f6689b2cc8dd215b8629370cdc21596133364822e0ce864684c689776183ce752555328f89b94e3d38e55448831d888814e3c30a4e361d30f39c21868c0660944f3315582c61a6a1a13b0cf3217642873b08285858c6ba85861a736a82621b3868e3859537155a1a53dbcf6e244a1d13dbd53e24195352f2cb521f48d1e1da8f6e2f2655b3458b9e22f816a32e8f563af40ff203a55a03f689397f99120b7688f1f280fda22c0ea221655b95687913decf7a0c7688789082dda1ee87a8b64887298a88504dc1363178885179c5e626e61238488e4d889ccb2889688719982b1a20cbda95f687f36f862da1ecfb23e791bda1dc0a609f687336da0c5a1be2f230355d33668d9e33955bb1d89e953eecace28f8fb94f2d5d256e830a4f2686b38489928c7a2b5a19ca5a8784ecf2b089063b3686389f82b1910e28a910a5591decaae2a389721de685f2968839a16cade31588ada15d1a652683064d567db0748139133cb9e30784ce9f668537fa9c2a0f099757fac3da65d404b0129fe9372c38a9228dc9924e4923815bc78138c2e6f1684f1a386a64fc67ff1b9a7fda12c50e39b8505a11d3ee15593c9a10cd929ff683f09082dda0ecd126086837314a571555d556a0c93ae1af9391a0cc6ba1b293957a2de867a38d127a2414b8148149a0bc1be06c9895939caf6939682b42ea029a09c26e40c55571b09555a08c3920a4a0bda07c46270f681b20080961f1626362f81d26636063558939a1b9955930ccaf63978c312e9c97681848132e9a2f22049cb329487996f2c2460b645bf6f285be8985c9316e9c91163c58e15d5c9772c858216b9c9572cdcb21659ecd331ccc68a460ff97d860683f68172d884868f7681312f8cb9a03c27218a680b2c78bae3688e058dee01e8de52174649215a01d97284368030e380928024f3f1558f3e8734ecf32c8846231a3cd27aceca3b38f8e3e889ea2354f773848f759ffce12155869a3dd67f714683429fd87459fec66683167f73d68f2e17667f31a9863e1d1602709b80ce8094c7731d8b453f9d0469b84b1b1d28b193b1cec63f960a71398bae82967ef2de87999facb2e30367e72eba4cd9f8cc7e22964cf83083920298a358e3e4ce4865a23009801a040448b0a582d9117da228e3848a11799c19f7cd16920580b012980a02e67db0d5800a105500f25ca036803877288f823e403a565978cace97867d7314852a95b639b295a4428a2a3999f4c5ea158627b483918a0c2923d55fd57e89e898d8b9e2e647e4cd38fe927e334930d9f3c7b220d557f296898d475d1d614d853e55f51d7475853a47367cb158a0da08782a5981c69a9e16577246893250d580b602831d5c7e5f60e28bae5c75f3b10283fe02483957bbd06e3fea495109c1221095ee3295824a95d5ce735f856572bc2c609886e60bc495b2b7884e256a685120c49e981849111dc48211d457715d9cae7bb859e7b8457715d9ce615e9f3915dc5761619cc99e2c2420b65e73041866a36f8dfe40f5cdf0f3a3dd66cc08212e8355017d9b273799aa01799d9737c04e0159b716d9dc6e72f83b67065aa76d9859a73244831209cde119846a6a95cdf1209a5a11f9e71120c482121846e69144777378476671848a79c447711da789737dc866798472737629f82fa29d9f1cd7a9808da1413c956413507736a90759f0c99a2688da19efcdce39c67bb337a73d9edc01e005856a2cc83919ecc09a0288a360a78a5287b67af158856600a8b320e55bdf06aa74a59089465a35bcb6f29bde16e9b659eacace9e9cd929e8cfba278a125299c6222cc8dc6299671b063a719806e01a9ca84fe14086319a9e17e9a967332fe8be685f562358886f61b09679588d5e61b79621917c09a8c047873678a521e155a7569a45d8bbca3a8bb657f28ea73190cc89295f62db28fa2d98fae4328fa488b310888992ac0ea92a597b0ba9979220c902220652b2b4a5299e7c6e684b679b35f8da19e5e3b201a879a2e18e059e4cd6635688a5839cbe61ec8829653e0e6653678f1978e053fdcbc63fd678b11e99d19aacd929aa67872b18a3a3ee651b9468fed9e0c03a00882519dfce2e102677b2df8da19ddce2a1698e356c8ce0e38d59a366881d66c8677326989a215a676f3838e4d9c6c84e) (ReplayFast.packedGroup 6 0x5f18b062c4d7fe0848dfa5fa4b075f8846210e973e125a2ae6008d228d4474f118874e1254aff0028139254c496118494f12fa4151fac3ca34d87de2f5474f26687ca1f697f6225a679137c46210e82125fa9fee2da8b566018dee5ff447b26689a611bc296868446308497ea1188dea60144635f8846211a973d118d7e208497ea26889a637e97fe0f39352197856a16597e5115c9a22678b72855444b3088cfd0facaa62a082dd0e9c07607080b9084c9a216a857a5d9a5fe5f9413f2a98a820b9408726889a615b407f3598d5a353843a68d83ea01f9a5a7b19eae6c981ba22f80867a7813e7219dce813816b2b788a904fc1161289dfe64c807605a8eb63a09c8677384e275883a690640873538d5a3599a360fa807e6c99eae7b188be69681ba10e875e21ca7927219dce81388f2082923901fc3ea359807e694848671f407f0fa8d5a68d807e66384866bb407f0fa8d4e343807e6978486722407f128844a01f99f2138845501fc8be30584a22f086b6118848621d811606e80863ad8eb23af846e3f7874e3eb8f5641f9082254894e11e8cba32f8f862b88b062c48b162e68b963188ac6383813e27f8f8e01f8212004805601087e904fd7ca13897dd021c1ba045887622f816a05b8002021807e5df84de04f902d137c8763058cba32f8b062e584de11e8faa04fcea204f44df2bb8e7e42288768888c6240a8eaa04f447b2bf895111bcc163ac8ebe3f78f5632e8cbe2c18b968888c61112c8be3058b9e11281ba137444b67183a237e9a410facd4e3568d6668d84a2343843a11284e211e8c1211b83ea66199ea66f81ce30588be8138b9e23ca19d2e7cb9e906a6e632e4c136b49ae268299a607388be2e7808210e99e60e7a41a3bc8ef63ae8f5605aa8120448c1210c447b11284e23538d5a3599a36128843a11a847a70c9b067459d2a020811606e88be813816a23c8eb63a0a41a867c5320829211717cef23ae8169112cd5a1125a3713b9a171129a166969dce7215a171159dcea0744576858456671444b112846a11e8446717444b11299e610f9a35112c44a11b99c1725ca4289a5beb2dfa7c16e0cb1e2c88cf95aac94225296a96dac99a96a56a728fa19d265cade8a045bf16f893a24c922d16fd22a25296a5064c122064458f16f9b822659b6a16b9be915dc58e7258575432c02a00c8191163c58e4325eef9d5898d6e0c5be265859e1699b8176ec7ca8a944df02084de0459eed5c9cdc65c950ef18384fa9eb50eb43a8526150958d43ad1d214a92553dfcf7e43a9c6e1119c4543ac46a1149db942bd0ee42b90e9818c22654750af0c290ad7fdd5568185d4b0189d4907bc1ee7fd61a725c8cc182ac63e8695cdf1b3a831616c46a737500f616900d6d8cac26d8579f2dba0a9437cac24374cc717a8565012c0ae012485b2168cc50fcc3f25e7650f1c3a5ed941c12e99a47872b58785335ccd632762c394ea2c130ecc3a9916503242a56d900caf29a4487f2b2887d8adcace8ad57cf1b797cd82ac0621db47231c88396029a0a98cdc37a18c5dcf12184527735d5f2b78ada1e75d4b2dba3360c75c1313fa401640d9028c4a815640c05221d81ba05042230888c9563ec3b20eba8a5274cad627443eb71f847a67743bf0ef83ea71f83b674443eb0ea839e7aa43bf7699d5a0f39c290eec3ba0ef83ea0f883de64043bf0ee98fa75283e676143bb0ee83be0ec83b665443bf0ee991a0f09e510eec3ae0ef83ba64b5b67704a5026d983ae0ef9c81704dc12a2583c60f59d5d704dc1a70483e270b65030e783aaa2d524f241924d938cb3a2c88da17fdc1ea0749a51442e4e244950b72b386a6a334c9f42d8c9e44250232418ac227889f22c090227fd50b732790b60c2910188bca5a20d5dc777e9dc61199c5581eca4e8db50a70c590a57ffce122b988467ff5ccb0c2831a42350c30c290c1724c9769f8561f0b1961d6d8ca3a88b5aa77329b6216085966a9585b1d4875a424cade9434c9f32790ba4248c9e42782fe44950df2b49151117e50611750d70759731432c5764329c9272550cb15d85a672550c70b4a079424d0c6327909242e830644950c732790c644b91261d490ca444a51644389126ed9a1e44650cb44987526ed911a2419a1d327e5024329f4e4318ae64288c9e21191522b482c61d49bb6a1a9141327d0ca940913a327914694890970c09095327d0ca1d49f4e4289bb6450a5020b186c232790f64359151327cd0e29890c62cf8b42267803a1d58b36939a4ea1988dbe4558cf6327856e616a75219390dda33cd9284e6843192853a1d1650343290cd435cacea1050cb431a8ca432830a43550cb2b187520c2831a4239bb6432a8ce41b8ffa8eba49642f88fe94068cf1d49bb68ad90c9a32df4e0c290998b1c97a8b15f4f0c59f4d93ece12445513f15586ba7b4511729086a699650c744f91160c290c5732db6293e857e1649cc9a31c22684366d32a88a9628d61cb291a1c9330c0de0834cbf)) (q (ReplayFast.packedGroup 6 0x969d34a98b9475961cc3e389645b91693fd271c9c681f656f383a5258cde46e8234dd3374a335875c6fe54b6193983a89a0e3549b52691b214b950565fd8ea65f85960d355332589532832415f32c890e057a1913afcdd23af5dc7409a0c9565d5968759479472d1ca771549f006a56d230c8c24cd4e8b3a28415149c526527656f215a281954c90a9f54f331b98f311bace161ba502f2d2902d121c1161214fdf0118fdd616cb56616640f295a40d216c96221655371b995353cfcb32a0248132c788113ccce123cc46eb1ba8f3d7fac0ae7fa653f02ba851949ca429966247374953328a8dc689151cb1ae86ca4724e4b3929531819c97681965232bc8dd29c465172378a35906c846906651385f8e71928e89a83c4e4b27b8e497fdc6ca7fda13d924c7fa040436b09e836a18b648314aa5717b4df5272d85967b4642749e86be49c48eb327896a23a642325da685906c90288e641786aa721903c24a27463cf19995098f1c5429a0638385e8ce58d4cdbe294899a8d486298dfcdbe294865e924637b32ca8ba8f36363266a24e820635318d865e83f633b31ca511839c9728394c8b81f8c89232ca3e24088c98c2cc9e8d855332b995318a9c0ee25ea85d87fcc0203ba309879cdba36ca559875c6da1b793a1871c63e19394ad48dc92648d61a3300951135cc6da14a8d7218fa1d5867cdbea036157823862d846c26e02f82b1214d3da1d893dd1ddde2622988aa1dd8851827e3ce64c907d7fde11a52845e73d68f5e3cb8bda1795f4b8b589b97b9c36e0ff5e27320a40d77ec7a624087e16b4c9166b45dcf2e088312f2cb8e2f2535714a853a4d54ce733c8c9e3395dc747786be4714f2b150853a46c4f1f15590063ca8f1e27989e2a275d633848fb974ad3f21ae93cd304c63e30455ff57f962a57f960257f8916586532b2449329745cbc634f5cbf2ec8bb628d8dfe18c5c8731f8d6970cca5e03ba5516f8c96a9695bcf96189856e1cd1e79b4ebb2b18e121a68eb9304c6ba1a385561d18c121a05b0720089896bbca8a2aa88a16b8c0ee9495ad3059a09d5b9c91e5b94c7731a8c7568dc8fa327449b31c841e12656d736d8e71595c6f60b18e1668d543b50e96d65955a371a68f3d5cbc0ee5cb56d70c296d5187c61a187a29d38ace0e36a82621c0948a41f90824178f3638a8e369dda3394a8c706059a2253decf7a5e74647191865218f92a1191d4a619192a5552e8ae6e155436f39cb61649ed1113ddc6552844e550554b5529cd55e2c5c278f575f5d7978a16697bd5d8d78e5d8859a5f05a0b8e0a37d66ccf7e66c95a1679e47e91c81fd66cc57a16097f5669ca862a381315a9ccca142554b771844271f554377e843e79a48eb1d5875a23a8c9d54ecaca5a94f6f3db954a550892654e4ccb3378c9e3325807601a5b24e886f251e59332b9a53d640c55e18d580796c93e9600e60e18c821a87957ff16c9e915fedef67d285827f257f767b844671957ef03d8c0a10257eb82fa2f26d957e75f997ea6e6859278757eb16a857a6e557e771ba3c66d757e316097895f1c0865f157df7d49bce1709cb55f2d7ca7914eb75f78eb66ee57df15e857e6db57cb7a4858278957c70888ab55dfc84621f41c307c81c266857772eba801523ce1e35d8e714dedf2a733937a16b85aa7e399726f8537b7ca9cce15e9ee52e5d37a2e5948d5d9c0d60a843df2b58a5285a43d35d983d20f79c815d9de520f29cbd5d5c15e889573f2b592b95cbca5e87f51a7294905141dc6d241d513f18f913d334ccd2469972e0c482f70bd94095cbccd20c391a55c6df3679487267d144871219901566d5567fd959a1b886fa4f5559b56693b1568d5a25c69e3e15e9c8d5c6c5ae1609c69568de5e71b859678754a3193851a1d153533148a69469ccd246983160be9195469d21a0bf918140bcd129204fdf2d583da7fb4faf2bd8af2340432301083213eac31649c4f8f2948a353d5c5fe28d4f0b527894a4694f0713981fd3bdc58e97f85753b0c64215586e20d08ec13bcc9328dea3253bbcc525a34ebf0db86313aee7362c04eb716a9c993acc01e0404def52b855652f4cbf2d1837a7dd4cbb2ec87c532dc6c21b395a1318c64e14d9e41304cf3a3d64bd3198a1152e7c0ea1024b9b13b84252e5d4a21c093552c4c1e6152499f268899e2c44b172c583ce0f2972d2c5d70e0f997ad2c4cc2e87144c70ed84c52c1c3b699c84c5254c4ba82d494f30787ea3488b8e3c28f5632d47eb12ca4251d3c4b230784163c18eaa3bb42130849775137c3ee92844c72e499b1118c06a9bd43f32d583aa2e48bd1084c2125fa83f211e83e9115c7ca04243f35f8971a011846210e82125fa83ca1378ed63b98eda8258fda3c4874e5fe81f21159802349894e15297c612884c65fb83f25ff8b561f7a421115d71a1d397fa01183ca1378ee63f684561fa97fd115cba211589511d3d71a2c1874e2c44b075c680460f284de3b88e9a0e997565cf81d602e807a) (ReplayFast.packedGroup 6 0x36495511bfe1ea45d86fe47151db47c91a21be91d91eaca5a1ea6307201a86d87ac70247161832818a2e0ac51ff0c491fd7a3ce127a342e383682e2158609b24da1e97a3c69a94955373858daa54d558f9748565135c342754a09a922a47e7709e8e1359b1d474c0de07f820e259a4c1147c51e474853e56360e729089b9147c51e148925515cc38a0e18b3215c51c7471870645e5e630988702860a1995c7e4725c7475b32781861d64eb305d841a79842af3ac82ad374cdd29a949cf1dc89ce839897236687753acc02a3ac61eb25294411d6cb2a1d6602324c928532bcf3e0e3426732b8265657c94a657567324796717accdfa3f8480737688054cee49632ae0228bb49ff3449eb11eacdba87a426732a8e8609987aa27f532b4ce891a4ca533b4ce893e4c8619f28ea8bd5fbc36613aa51110fc3aa8d340ff01a80fd0fcc43e0fc523306d92311d3c4461d356b319997ed5a8d6a25ac45bf06a85bd80cc4f680c60e7296a0e57fdc6628675cbf36e9cbd3c7c68e3c757775dd974d3cfcdba3cf43c31a99ff50c8c3c20c857f78c197f5253c4b225361631a3a16163ec33e63e68db76fa06e11d68d72499209a34c91259466bf31f89765495be30c091f9330c97a330a6bd230dbe223068cf25aa5b9a2bc30aa2b526f0c2926da2ee43e46468b70c582fe50546f31b186f1330c97a33068af0c592794b0c6ba1af92c1918ca3a918689f0c191f5a25c9a233960d32b7a1ba83468530c59299a0bd692504830648859a766982dd942e43e59f5fff2b49ffd93ed2964fba4fa5195ba308b9ba18b5c92a56e612f0b1a12d220ca3e2204f832b4a2d50cece3a3e083398b5c76228f8d928b589b104dc13641b55a736f8272198862d3edd5a63ed62df2b3a851265e2028b78aae005899590ec09204162df3d3a201898c41a8424e37019a2dd21fcad28b6887e84a8a724198e35622cc3694241cb072a82e89841cb07a81ca07798891bcc6f61bc93998fdc122139a3f5627c1d607c9aad5f3d7ce07781ea62954e34d894e252d57cf69281d264855c3a2581de07a989d3edcfb690e95c13edd7ce3ed689b4c692ee1bd927da25d91a0749a418fce4d67714fb78fc93b13e6c6623ed41373e68135a1ae32650e553354c907d8a8d05a8ad5533417a5ed3d5e43e091a2a1180c6023d5477f1df9531220caca22041ef07b992a078989584ecad284e68532b494397d2cace7d2683307381e66226693076998d8dece0e1c1a3796c4d4025058cb24e6487721da69168bc7da7f34b4b21d8b49662db1268b81c66625b1306b81da6c4595f24c920d5abd95e5ab56ab18196a9a08d242495681f8fb81fd841c092298a82158ee106249890658e6817243893659b56b35ac96ba5b689025ba68139798cfd7e4c21e15856af7e699621f69f914add2b654156a35a896ada02e812a02a815a04e81266668176c681ba79a681369181ce6a7680f019a7128eda1ee00a80963e38a9a80f680b07981b66cf579b5e6980e11a9749053e80aa039e6a0539961a03c1da079991da02da4605398a1841d642240966d02ec06602e5c732ed84ea8415a3768d9c7264783da79b67e31f2898d80ccba2238a0319a1c10606fc08e40c41b306c999a06f98a1549ca8e5494efb2b7a6ad1d6cb421d68ce63be5f9793d8da1659c5ae7e845bf25185bd315cade31588a9657d9667e587de65759671f487d665941b306c81d2630634f2e48b562f3a34e8f74fdf2d583da92d8fdd3e3c99a3e351d7a208fed46dc0260068105149c5269a191d6147921d149d1b614994d99f7e0d6082562358894019f6d4d60c19361053c1f20759a9d051d02618b400705180060536737048a0af065a73682b553709895359f5e1ee8fb40bb87b80f9010c04202e67770b282519d4c1020428a62a09673702681958f4e06a1335a3768d98e20f99cd968dc3ce0f2996563fc5ee63f4efb1d59a351e5c7ca1e544531148ef940bc12a8b3502b3bea3128f74efb0148ef92c2cb0a8f4474f046874d2d2cb4a40ba69240a80063aa81459c4c29671243571298355011c0469158fdd9bbe06a1fa43f30f384a62d58b920fc9012405a0963b683560009fed5aac60a28d522b48a924f24d96a9490d24e49066639f6a6620e95c5f0459c5d8cccd4a8cc66e701581e621ca2ab8aa814d717c1ba8f9414b015814a1da523304584c60209c5d48ad22a24c92319a6ca8631563e71f4a3e59a4c14e817a7dd8f9c8722d4a3e5323c43a323522b490893e48a5dcf32198ca773668714691d59a0d5b655e834253549831f289818f1e64e535968e14895793cacf2a8f1968e14f94d53cad2563ca921988cc97a88c63bf30fa0895abe3be5ab892a5b1667310699a599ac92a48f665b57b95b64c3825e5a566474cca6ee4c9662f197a2b1214c8524f9481f08b8a42207660f30b888a838843597bcad26c865b34ff8c52504561796c96661b0961596cc6de1bd95e181ce0721fa4eef3bb965996ad65a9a6943d)))) (q (q (q (ReplayFast.packedGroup 6 0x590966e245968d338c02228b97e63788dd63669b660ff8bbe39795d23389b6a8f1a02a9be826e92c4bb3008899a5fa8f8e82f87ba2ec87c20ff95fe80a9b6a398850a8f1a6fa44f93ca24694a942ec9d226690ba42fe0be18b50bb0088ada09ea1ad42ccb7e9e650af0e6a6dd42ac1e65cc50a79d29bde48650a34289792617859660b50a342897e25ef50a315e85ae61149c76fa89c69de509f2988e05426d9ea34899e1425e0521db508f7418d227424fff3ff9a921659a653ffc57a16b9a7d3dfddd671185926e34e5768297e63df857a15f8e553dbcf6e77d857a7794f6f16b85967754e7f25b86b276f4e576d6844666a43231f68321368cb3a7e54d7315f9a7533ec98e16fa3c1335ca5293da6e2328c7fa3e34c9f61485aa5db4b4316b85c26f54b3f29f8a9a0b74b375e997aa2ad4b2b7289d1e1609cb923ad9b2682475723a87562ca890e24796d92cae82223ae54223a891a248923d23ae54248e875b25296c51d5d6ea49089365b247535fda31672346fb3649b61125c49625b46db90f9215194c43a1ac4533193832e14c9c6d117c6a684e442f09b8dd637aa8260ac403b008866603a8a6288191f29c781fd00dc0228af402f0088a6284682a285382dd008d08e48a8c9e2bc87520088b4200e842e449911200b909e93a9bb615a9c32446910e936951e6d885c21669c9d00bc02e10b912a00d908e48a9112449868a29291023bc912d10bc45e1be845ea32842e42b852a117908e48a8c9e44e90a219487569e091421b6822e44d9b9a296896637ea1e91d5d08e48a913a2ca8b3e00b875294791523218c5237a9e551b6d0a21d4a78245087626e8445f10b90ae423922a00b8c9e1d480226ed9c321b6914644d913a450852a117a2d51b6c02e1d5908e48a8c9e00887526ed9c322bca4ea10b90ae14a845e1c486da24c893e44c46db0c29e821b290b1117c42e42b852a3278af293a845e23887123db445f3278af293a842e1c48b2a2d087526ed845e368a4d236d803a3278af293a856a10b8e72555a5560a397c9117cc9e2bca4ea10b90ae00d802e2cf8b3633e871e11788ea1b6875614a8ca11d5c30a434445f1a2802e451915635c90f510bd08e1d6802e39e403700d908e00b922a9664037127908e00b8b3e00d845e10b875a39e46fb00b912a429914500bc6fa00ba4de44946fb00b9126395802e1d58c9e4238ffe42b8cd625a8af21d4922a39fa4ea6ed871e43c911293689267ea86fa42e4e7f00b909d395c02e423a2c6443402f423a2c600b91360c290bd00bd08e335802e45588eb0c290d900bdf4e1d58c9e4238ffe42b86da00b88ea48a90c123adf4e1d58c9e4238ffe42b86da00b8a4623a8c9a2bc90de249830a851909a36aa4ea42c47cf291a37100bcaea1d58c9e4238ffe42b88ea3268cd625a8af21d4803a00d8b3600b90a2433a4ea6ed922a42590f642a83961c7914244e826239589921d88a3e4229d927ea8e7e0d087ce92a9969425ce0e45444538c48451423d096423926e42e5097425910911dc47625b537f71a9c8e1669b5d49bc31a4335097732909545cd172787873e7b351731d0873a78850ab43d8daa4554f6f2cd802e0e590ae2cf803610d959a7709d521329b1d117c45e25b4a23288939655a86de5584a2328886d69214a234fd86da4f5496f25b8a223dba8b245c496f4df926e288896e0c286b242a526f288926e25b537f288896e0c2938e4e186b24df8e12a28a605543c2d2227538b197a701470cf725e750ab0ba90aa91050e70baa4413dbc96e0c28a234e28f6e2884f8b8c281fd3dbc6b20b682464e1823609082267d491c24398a6254382728028dbe02b80ee862953e29f8a822b78a3e28d95461e887628b68fbe3e287e623f8f6e5468209543d38a0b682464e19f5247090e65439fde8628aba4e38d927f495157f7d50e29882da08d82427d491c243995169f2896e858a7221c45f537d4896d7f4c2c69ff5f530c093897b1dcb616e9f51553cac6964538755393860c2896d665d99634c5eaf1fe881628d556f6cc893e577956e1bb93f96ccd5ee98d9409345c9fe7aa9eba3459ebd27fc9fe34a8d1e7b149ff27f9ead34cdfd23498d327f859973488d367f7597765d81b60739a8965ddb3207999955cae53e65d972a63a64a32cba522218580309ca4a2600424b295824a99f5c8725d9c85600c2726008621273cad627368e32ed9c1283c81fd99cca4a8e95d1799ca561148c52274568df4fa9e8e51866df5c79b65051c01e00e821a051633b8ce849d8c2c1868c2666b2c88435526d33605992d148ac75285c8c9d476c0f29b745bf16f922a48ba66a49546ff1bf91d9147c51e526524f54e95c516fd24e16f96ba24b96d9771e0ca09da036771a5a28985dc780d9dc5a2fce1298168aba28a2d9a1bda1e4855c97364822e725652759591f9944d216089a785930e4963fb8bdaa30648b0ff8f3e7ce458f15da0da163634f0858a3587ac7561d4882947cc0caa2a51c7) (ReplayFast.packedGroup 6 0x2b8d23e3e34ad72ef8a2522ecad633388ba25d8c762b848bb2b58c6a33388ba2b8cae20bf830a4c54ae34a6831650448bb2b7897644a88ba08982de2aba68922ec8ba50493ce51a863e2af8f1e4fc48bb2b8830a5a7967656f968636a8702098899228ea2ee3ec8bda8508fca3fb8e5222ea495333cad625d868a5c29476969a6ca5a4950a1938c76575953658b4c7744a8ade09ca00a198a10e86c80be52790dd31ac42a2b5d4465b7830a598442b2b584291d4d65a584943e5b882fa82a95ca843933110ac96a2138cce3be8c76268895a8d08ade9ee8af210a820e1d48f4e9f18ab52b5c84e2b596ea266896a8d0a7ba2bc8efa85c8c6a1e28b4610a8ab697787515f2ca528d857bf3e3a1ed5e7d07a81553134c492960c29255536c6565365517298909e414a1f910ec43a82e496f545896d5e4e26225b5757745896d5c9c43aa3647771dd896d5c8dc8625b4eb33ac896d273c9ce25b57078ce896d5bee32a25b56eb908896d5b6e6be25b526f49b896d490d24225b4c8b10e8c89126c49a25b56cb10e9bc55aec43a85b4b9b10e8b995a3c43a81b522b48a896d58adc9225b495b256896d109c43a1094483120896d574e6d625b558710ea235541e62a25b442b10e842951cd72225b546710ea3d54d1c43a8134c7331c896d123c48e25b441f107896d106c41a25b4423108896d31bcc6e25b4c7f31f896d324c43a324443310e8431320cc8225b4c7b31e896d124c49225b4e4b8508e49495d47251993ca574962a155970638495865a3863e1a982c60be830230486824d192563d08f3a00e8f263cd905a54185da8ad839e5bea57a17255d357494664f297065a3962a5ae94715b1d10a81556bb38483020b182fa4958c124d1a88a99355d351993ca5c1968e58a9f9238494721c482c60be913e3049346199a64d519d62a5c18e125a386a651c83020be92564d18272198a10e44ea1b251955875a386ba58a54675ae82263ee96f94fbd68e298864a0c1921e4fb8ada45090463d553ef192968e5a68ac65a08d92519a10e4fb5467089a8be57c53ef4f29fd257c46df2b38d921b78e0e9e84fc73cfa499192d40e0d0d4720d095d239e937251f83422988fc651c864a5198ada3d590464509585192d47e1a993ca1928d924fba8461aea2b6416906641c8f2e3c98f6617685ca0e787453f1d4722b1870e80ea10e2f493720898246154864e1a9a19e519434351f94720d0a10e0898246519a8be4fb43434e9947251f8a624f286ca3f1831a466a2064dc834219286a65288f5a3cba8461764fc74e986ca51c822609194661a9a8c20c68fc64668f665289372199a2c139fc49239f55d300e95870c6919955ace0e1a9a7a9057c90e05789f25d5555748f8e05551ca0628b8a2a8554f6f3db9c427198582711553f825a3d1546cdbe4098631439ce0e385962d008c02243955170089dc51ddc0221dd49cf00889cd32fc02232f54ab008a5a1374c0223745487008a6a5330c02233053f700897ed265c022265538f008a3f11dfc0221df5387008a2454adc022905526f008a1e5490c0227894c770088c7548fc022521523b008972548ac02295651f3008a359455c022a1851530089519451c0225745143008a4412f8c0222f8513b008a39944dc0229cc5133008a22944bc022854512b008a289449c0228d74f4f0088f4d446c0229715113008a77d443c02289f510b008a565409c0224094e2f0088e2d440c02265e50f7008a21d43cc02286a50df008a135436c02286550d3008a17d433c0226414b47008a029289c0222d1403f008803d286cbdaa2a46b339b9b81163e8020e243af00883ae1638a322898a1a2839f921ac9aa639e848e08982d60b4a17a43395a281f8e062dc98ca38b8b462f98bae8ed9d6e57098fa4348e62431889e223a36e0838f2a48591aaa2f91b9434dd6e568850a7b4873212d94910ebc022434858e28c8a262868a0e7e49aa639e82160b582d285e95a281f90ce3818b7238b8b461918baea0f828a07fa30a1c483ad434ce7a0088a0e28c858e4338e062dc8a2e2898a1a7e486b25689aa685e82d60b4a08281f9e2638b8be62eb864609ba43e84d885652790c62628e6294b83af5669efa75c874212f83ae52450cf0088c2228c8a0e3978e062dc8ba22d19f92362449f7909e5e16e9c6d11dc49e11d4e2338899667354e2316785a67474647191864219386564b84ce31f28c0d2ecc6f256194151e0d37a7b185a61679cfd0adc0222b6a24e266a4f690c8e7a91487827398c965f182763888e6285fa0be0ad47830088ada893a4521ac848e3788dd639ea4f6366899a2ec97e6979a3ba8c6a36233887829a9a10e855a3c61869b664ad8cfa42ecf6a4d84cfb0c293551e0cada2668712933850e42e87824118cfa985820d42ec0222b6899a9b8810e80a4ce30088ada102a266335808e80a4bb3008a4f6225a3c2274a00e378a4523758e7a90c8d9a2b6a24e1239e265f990ba2ec8ce2029a1ad430e6fa)) (q (ReplayFast.packedGroup 6 0x106a30a442820a07f83762e994b240f434b2b68c7e9aca6b65b6a066022910a0b743473848ad2392905a99d432f0be803a17286c20b1a3fa4d28e1239d934e1a2933e0d289923648ace8ada12641689fa068a1428a582f23938842230407f0d1803b00e807e17383f6495803a01f832e90f95ce26485ca1b0868a5758e121748ace8ad905a41ba2963f0884213e8fba1b789be57195da1d78db6424a7fa572a1c65c094ad13ec03a01f832e90f95ce57585ca0fda2b641c8f661a286c20b185d22b38f76495822615fa2063ba87450fdc32e90f83f62b789769d8a6b64bea6b204980be43789950fdc03a01f832e90f95ce0fd8d9257543f700e807e0cba43e57395ca2b283f684a92fa49343f7419807e172803a1a2a356575432f37a8de201f803a17383f60cb925601f803a03b80ea571a1c652b8bc614e9e510fdc07e172803a1a2830247aa59686082a257382265758e123ee95c69ae98890cbce760cb803a01f95da1a2a5960a895ce08986de575432f01f85ca1c586c200e830247a80ee03a80d645095c6548a1c652b95ce7cf9cb61d8832e58a95c901fc4faa0187e60fd870e39e87e60fd870e1988dbe427855a80284fa18385ca0218c06300807e2fb8bde125841a1078a2615790f2843a43e1a28226090a7525dc950a53f9d6253a44fb1f983f61c3866209c8dbe18b84e213e909e23a8496156cd5a39e44fb198a00a1f983f609c8dbe18b84e202484fa1568a62363a10e0b48246437a75e84281322a488428a780ee19484963119252172a2de8a68992464455b2a78aa604c90de3959aa66fa84950fdc7e6802866209c8dbe298871a2bd8e76156862e02483f691aa1560e390522c7a7c10fde00a09c8dbe198862e02492562bd8a62a2280f60fd90ea41497e63988e6e43786166099beaa0e9819185c61e21790c5156c7e61c68af68028dbe2988086185903e15680e203d87ee804856e00f8b321f1885e431a10d156ce762bda00a198827236f855a1fbc236843455b0218a62325855a15b47e7802866209c8dbe29885ca1b09ff618c80861f98fb202487ee823a19261390ca193975a52591b11fbc2721988dbe18ca00a7fd8a620fda80641447e71f982721988dbe18c835e7fd8e7a2bd85c51f9c2721988dbe18c835e0dd86527fda10e80290de65c8eb28849a211d4d52688046cf17e850d179c68a97845d33638d9290f95cd173c30247a45cb0c2803a56783361a2962e1729632198a10e86d82261b79625172c33600e959e198a1b60cd8e76172803a56786622988dce2bd8272802a10e173997218b8f3e83ca53a6f845cf00e959e0cd86622988272427830247ea88a846a46a171862d172c33600e959e3738af680e870e2f485c702186622988272802a10e65ca5fe156d09e2c9a3050d2d5961a282fa4cf92d24d283023648ace383916a844a126416906e41c89e28508fc23d9a76626c94a24cd92b210a8f96991434700e92e50cdc30a98e403b0c280390ccc6da458403b00e8cd20cc82c6155803a194863e1b3868a0cd92560be934a3848f321a089e227c8c123d08f4a3ce853a3c98f863b4905a4ac9cae8c9a2b605493324cf820a07f8ade40388fe02b91264c982de1f982263de85c50cdce761d4433300ea63908ce83e08d805b0a58f8900ec75219482621b3868a0cc85560c0805a453914a496912a5bf803a542834a1749ffa36b8da608c8d9617382c60688f3a72b867a1a0811e3868e8908cc05a0cc863e1b382620c0925a00e950a15587520b185d217683467fe8da636b912a5bf914a453868a1568f5a3d781a23ce8f2272b867a1a09006172811e386823208a83363a1455b1a28559174c68a3cb85cf3d6855ba1097e90d2c63e1a2a7f500ec5d600ea88a19987125ba405b18f86ce0cc82c615586521a28e123cc8c121a089e227c8dae3d08f4a3ce8f263e18f363b4905a1769cae8ad815202084ba0d290061728a6a016839e2d898ad0d2cd8e5f8a43e082958a07f88fe00e80ae03b94fe5ad83b61fb43331d497ea17586ce18f875258b830247e97ee584912a5898ace3649106098868a5fd94be14ea84295c8f5a3d78c4a31381a24178e320cc8a7608982f288081520b282ce43c81fd0cccf5e2f68f222b38d921a285e60d285d217389be55483321568b195fdc03a19995661c4852a79157ef58b912a5898d921a28e764958c525c0a57252f852a00e95655face76495570314ea83544ae43e2b6824637a802d1d4c63e1a2970254d830a58b90b60c082fa58991fa4bda43e091912a363845e1d457031b3868a0c296325c285560b18e120be86820c0934e3d28f3a4978ed24169cae054a2b65c081fe03591415f8ccd23638d92a2e56eb7e4913d5b8caf6298a7c29e6a4e67fd870e5514b872e1a7969f09ead54cc48e9cb92293f2cace8444fb32988662843a00a94e82366004e5395e9215274c24e2744d3354ca1cd345c1c266881ae6944ccf0c5931131de71622b4c6b345999634b8d31) (ReplayFast.packedGroup 6 0x25bc7ee23f89362418ac24889212805a2920548842460868a47d8e129d6905a068a29672b899247892164e1896d2b2c1461e287ee31f965a48383064ff47ef29d87ee4294a7729d921a24e925529dc93624c921d1fbc7ee217a72a27cd95e597485f23a967248747ef495965a9ca88e91e2c1461e287ee217965a31fa73e4309692403a21a57b89eb59f9e8e4c3485f1e287ee051803a50f94764fa8c7e9cf8e121a1900e886946244592911fbc7ee00e878a05188fe12394764fa885e083803a92780de03b8b464a49e8e518820a446a18d217c8fe1e287ee00e9426240a5ba18547ef23f87ee96e96391fbc78a05188fe1fb9256242a5be59b47ef1e28c461a2a7265a4966e2b48e765a58e0e97b905a57b940a0b186f6392478b051878a1fb892624c890623f885e00e942a96f9455217c92624c88fe438a5be59147ef1e2892624188fe1fb885e96e963a0bf92fa4c1485f500a7264fe47ef00e8316082820e061941e03b92891e2c8fe1e28c7e1fb93fe0c592864be820a506818624494351fbc78a31f803a0bf93024bea8cea3496351e2c8fe1fb820a06186861e2940e510947e403a21a93e478b061868600e878a88683491fbc8fe246820a06186861fb803a1f995e659d900e886966a7a393051fbc91a1fb945a4f8900e886944e7a3928918bc62e252894250a462f461893e466414718b81463378e7918bc1463268c461a2862e21789ea27c890659d967a995a5ee416962290149f327a868a57896665988e169d6905a4ffa1425858e4d27ac03a27a8906511944a1a28e0e9d6905a850a44a39349eb1a289f25b396d25838ac627a49f300e868a2b0945a51793e227ace0e27a485f051862e3268c461a285d2217966e5bb961a5bc8ad297589eb1b1a1226c8485f051862e217925632688fe243884627c963a5a495ee486a6562b4940a0b1a63e082815227a82f209692fa4c349eb2b989e927ccc4600e947a439947600e868a97b905a8508e4e1b193e9217cc22343a5e633d462f31f8e7a051cc2223f8cf23368e6639b8e5e18b8ce68ee885e265868627c8145273d36e00e94d5051cade082820e869a70613f808a05da30a27391324338dea37881466d994ae52f913e53549f333c8cda39b8e5e3088e6618ba3ba339885e2bd89961a188fe886891a0838ade29689a203c80de0318f4e227a23e2738dea3788d7e20aa1be8309b664d982fe4ab49cf4338d89265c8ea00e88c2252891a46348eb23a966e248921923ac94a2469211230c61624885cd217c9a22bd88c22b7885e2948d9a85d950e85a485f495899623a89ce4c4885e4fb49cf4959e8e47f49975bd891e49848eb5b99215230cc461a189ce21795f25a693ee5a08e127259311217c03a0d0885d18bc8fe3208b822df862e5a8875603ba07a1f9803a1fb885f93e947d1fbe5761fb47e71e287e61fbc5d224286151f9d0e224696511e2d256438965d1a1d0c200e8686495942a24494551a1c6861858916509468724f891a507462f3209dce5a84617514803a59b45d350f803a59645cf465803a48645cb4649216501830659f44fb4a4929624f92810fddc3a6d5859a705434b49582fe4c4434758196590cbd28e0c5946104cc31a45f407fa2b93e900ec30a0be803a334832e495803a4d285ca384807e36f82c61b0868a0d1933e2648d922b3a2b63dd905a41c85520688f3a8a58f661a18842103834a0fd862e09582760bc815213e874614e81fe4ac91f2449813113ec68a193857e4aca21607f80f28ba43f7172a2b641c8f6641681a21a286c20b18d922b38f76384807e00e83f61d1864e15f92b2885835e279a2ea0bc8f9652643f714a853a99292d10d2c68a18e865e99487450d1c5ca00e934a0cb925601f8dbe0b186c20d1834a2bc820e07f895e05488de4cc8f8e94a8256970434b00e93360d28346294832e08381fe23f81520fd92d205d910a863a4f22d1a0361e2897d0fdc03a4cd8a52266832e495934a1728e12194807e36f86c214aa5524cc89ce4c987a65878e8e88982562f08bc64d392b22bd865e8a784050d2c3460cb925601f8dbe00e827a07f817e02892d23e3852a3298fae60a4347294899a0cb807e36f8346914903d0d1cada2949046172865200e934a384832e49582c61b0868a2d182de44283460d2a10a103848e1a1a6ae3ce9b364cc434b2b685ca1948a524118b460b7910a0d1803a4d28e120cb92560b186c21a29336082834a273a75e4c9840e10686864b48f463e89ad10d2d2561a2933225f80f220392b2947864e36397010d1ca520cb925600e934a194807e05481fa05e911a4cd92d2954852a4cc89ce88f932646d89ca3a3865e2f090510cbc65201f8dbe00e82fa8fe832e2668ada294834a0d193362bc896a083820a411903e05e938e442a6e10d1c03a0be934a17286528fe832e0d293322b48a522b6899a1b082c601f8e1239d934e36f868a39283463d6905a3639b2285da16a8df8c46093823e4ac94a212592d2))) (q (q (ReplayFast.packedGroup 6 0x93f40df05180de8f08dea10540df10580ba051848e30d80de6779c5671f9d02077811a351805604ea07274640df02e841635681462188e762348dea0378ed28ac8fb61c59ef215e9f41234c24602e848e33495064468209218de2e15e8dea793441702e8d5a05180ba128848e2188d0e2349d1e6779c5671f9d1204681de1528f163c3901a81a84162c3a101218c1460ef80ba39d896e0898d0e128848e2a1886217e8d4614486623928cd244695052aac20a3344a873ed87162c7494f6779c5671f9d12746811a25348d327188d2281caca7ad49c76b5859669b48d301481de1528f163b79fee6168ba5218d5a23db8b2a3ff80de04680520778f0215240df0f183ce7d740bb0378dfa39e886203780ba23481461238e422bd8dea25b89c65e999de7159c7e744811a2539d1a39790c5271c14623480ba0378dea37f8dde25b8af621889c60a38296198866683b82d60b482463b488c27faa0c29b449c705188d202e80de37a8af625b82260b582d28d88e49218c0ba23481462a18a9e2a48aae8208b7e39e896e2ab8a862a78a92037a5e60518dde37f97ca2188296198866693388f73f88ed1218caae2aa8a9e2a1a2fe30ca65e3c840df02e88d2051a3c20b582d227180de2a78a9230aa0822df8e7a36d97ca4278e068bf8cd228188f621840df271a3c20b482d608980de3218b7e5688e7a4288a024318db65f2909e3988e862c78b9f1cc8e69037e3c20b482d69748c260378e79271e3c20b482d697498ca39e8c2630a80df2bd89c623040bb97488d202e98ca3098c2a03788220b48e7a2bd90c627190a1037cdfa02ec0ba03786665ac8b9e26340df02e80de23481461238dad392ce863ba4daf39e8db636b850a144a31a960835e3928b8281e8f2136bce7a2bd870e36b8dea37f8f228158ada0b497c93c8ceea00e878a8f282fe4bb9a1e4c54eeb39a8e8a49e928e4a69a1e4a44e8f39a8e8a49e928e4a6a8be4a44daf2bda5d220882260b582d25f2a77aa1c8dae39a8e8a4a0928e4a1951e4a44e8b0c58e8939ad4123a3927d36bc03a1e282fe39540bb037a5e697488d212380ba144850e36b8e0a2088e7a39a8af61c3839283080a65ef4e0b17e866936bc0de12380ba1438512298a5e639e8e6a2bd870e933a49a2a781fe6f340bb037a5d223480ba382882219888d297480ba39280de3828a5e208a5e6051a6ce39e8dea3778af690f8ed23f88dae2008292039898628d89a652a4ed32738ed200e94de5349a1e52d4ed34dd936a687935d382e5d2382866a2084e0b955a65e39e48236a98de60ada77902ec82239280de02e817605f81fa442a58a974a77a089868a39e990a19aa65e3828e863ac929a4a4a7864a34eb33a283165048e8f4f59e8e5014e8ba3794753a1c03a39582fe57b967e5a48a421794e574bb93164c2a8be4c34dcf27387ee2f4c03a3da47ef4dd936a4d79e8e49a40bb0b489862bc87ee96280ba55f482308d82428c294aa2614503783a41e78640df97988d21238c228ee98ca2e08b7e037a2ae1408e4a238a33205d817e07e8cf62f4a346141990a88b866a437872d141cdce18d40df979848e0378e7a33c897e2618e6e14181fe03ca499037c8d2123a3ba2dfa5e60378e7a0b4a5e62bd8dce33c897e26187ee07fa81a01980ee2088252269a34d037daa62cf8e5639e8e6e9438cf2141897e37f898607fa81a03796aa269803d395c2ce6694e4b985898d386cba22eb8509365cd9673f859a7264d9717085927bf4c4b6ee9b6e1659bf1234d58e051848e974991297fa18e42c8c4a15b8276007803200aa5562cfa5e60218e7a36f94869efa10e2dc8c9a33c8d9681d85ee37f850628da0ae05487a22348daf0ef81fa3f848d32738da62348f9e3faa4968f29369369d4fa4ab94ba7a394f5365e10e7dd90529a884fea078cd1313c3e60f44c4b1c38e792f4c50a8d9a3b925bc96e7479ca21669b7525bc96e7c485926fe4ba72da9fd92cdded672e85967d94b1f7ed9cee1659ef12c6dc7e7ad85ae7934acb1659e2d1e2c78a5a4496f16585c26ef48c32ad8b3660e859661e47ef2b68a4e8d8478b57b930e56da13259f414725b8aca1748b1a2b287ee00e878a0518c7e4958946230a72a5094b1b2b2878a1734acb25b87ee00e878a2b2831a265918a31f91992b2c96e1fb803a1e281462b2862e9caa09a4624acb25b87ee00e878a31f831a462496f1fb803a1e2814623f896e2b289362c6a0168a4818e2a18aae0c5915a98682dd2c6caca24189361fb803a1e2918d2b2c78a173893a4958e7624e9256243861625b87ee00e814623f8c461a2a0168a487ae0628a9e51d947a2b49b22416a14249b8a5a300a1a2a19a85e84f806a40993c525bc7ee00e878a25b8aca24b94252b2c78a1fb85ce25bc03a24d892646147ef1e28aca1fba38e24da8d51fbcaca051878a1fb8c7a23f8c4625b921a5a48c02243966e805a2921eb818a2a7940a57b926e2968e76868a866a17969601a902659595b5) (ReplayFast.packedGroup 6 0x1ed90de0d9a48a42b86463698452143891a038c4fe038450f37ba3c678744ff33392550d9caf685591da334435f360a5fd038d69a5a095f203893110cec40219a41470838cd1038ce121a28d922b3833902ec39a00e851a33e93a501cc0ba038835e22580720518296019836609483df37a83dd0d9c0720b480e2051847a0a580ba0d7888e2268c8231f848e00a821639e8dfe3968af61438802431a24239881fa14441470388072051829e18c84fe02e835e223889631f848e08d82423e2836649089a2177898a20d8a1e4318e1e39e45df09082369c694aa84290dd0d9e7ce26287ba52a9381051c4fe051874e177836699b8ed10d9c07213f80e202e8c7e19aa0da10083664908dea85e8e79177c4fe02e835e22580e2177866a10083de0d98d9a49045df18c84fe02e835e22580e201c8c723208c7e12386ce48f83de2948d9a490837a2efa7ce1f087ba17789891d3c4fe02e835e22580e20e68fe219a837a490874e36683dd1d3c072089814639246330d7807202e8c8231f850e39e45df05d9109171caf2236450f2238af63398cee43489a243144ff37e80e10d7c0e237e80ba31f8e7a02e8c822bd80720d780e2051848e37a8dfe8e0a17a49084fe2a88e62142837a82f828e085863113fcaf60b48ade08988c22a788929478e4a0a5828e82f80dd0d7c07203880ba31c8c7e051848e2b782d2021997297fa0da2cc8d8617b8a0286e8cf637e8af637f865e0ef889e85a8ed1038c07202e8c7e2198146128848e0d784fe1439972038450f143845372e9e4e6a29dee1149f5d143c50e6779c7e74481de1d083e2001a0a2151450f15e9e2e69b9dde7c28453114985913fc0ba31f8e7a02e80720b48c72320848e2bd90da13f9bea37989da38790d23988e5e9de85121428cbe8e5823e027827e82f44ff02e8c8231c80720d790da2258226051a51e4278e490d7cde202e8c7e01c8c82219814612380e23db95a239ea38285e9242386835e2ca8ffe014874e0dfdf6215e9f0d0d7ce7a2bd90a20b48e6227640e30b4822697fa0da3618d8239e80862bd889e0f78e4a80e85c501cc0ba31c8c8231f814639e8af601c8dfa3789aa62c38086225888e0d789da8c8a10e038435f4368e1e3988cbe15940e32b78cd20b7a892424a3220b38b32303870e0d7a702036951901cc0ba3208c7231f8e7a4368af605180720df9bea37982b69dea79a2cc8d7a8f097e6276889622385de03882721c386228aca65e39284fe3b4896e143857e0f89ca5143c50e72d496f16a83ce1649ed9038c2ca379863210b82a22d180e23b48fc66d94633334827e005808e3e245df8578a36334a172424a81a8a780dd0dfcade39e8af66a98b0e427a76a38180862238a0e0df8e621c3a3222ad437f6a980862bd837e3618e722ada32218ca2b213f8ed239285de16a85c27dc45df25b85b21779d2525bd7de71b850f6bc82ee2e7437f374856501cc0ba3208c7231f8e7a43681461238dea37fa76a01c870e0df896e142a896143496f17b837a85e9241143c70e2bd850a33b8cf28e085f228da81a037437f02e80721978dea9da814625b85ee0ef8ed101cc0ba31f8dfe37a8c8231c8e7a4368af6123850e3978ce633b8cf28e089a28c8889e276837e13fa4ce9d783ee0d8807220c803e087a29d276c89a415437f02e8c7e39e8af6320850e33989a23978dea8e0a3222278cf233b8dfe31c90da219814612385627e48ade00a8a362ad87c622387ca0ef837e6779c567449d1e740811a2d381490dfdd4a0df9bf5143c0ba31f8dea9da8dfe3208c7239e90da2bd81461238ba6142850e39880de30989da25b88de07e9b05309cc262ef8a364909f9254a4c2728489a22ef92412e9c0ba2b78ba62a982dd2e9c0ba31f8e7a2b78dfe37a8c8231c90da2bd8ba628b8bba830924243483ee54a8e728c890ee9008ab6227a29e22388312e9c0ba2b78c7e37f8dea3208c7239e90da2bd814628d9f9285e896e49088960d9866a841826a0b780720b3a4a5276e32288048f78c48005037c40223d40bb02e8d46037437f1709fcd037c9da037848e280a0da0df4a0317b85ea142437f02e8d6202e80de0df8e7635f81462b2437f27680de02e8c7a051848e48a8cc638696a614495320df8bba0d9a77219a9ff215aa7b62988032087a0be29f8af2065a2a69b890b235897aa5db85c261f49db03780ba31e89da280a79a35f8a5248a8cca49b8d5a65c9ce62b6837a9678fe52a1cc9e5ea4a0303780ba0518d622c3821a15b89da12380ba35181463588b0e0378a022a14b0f2c39b7674785b272e4b0f2c39bfa16b9bd12c3c5aa1709f652b2cfb61c59fb66fb85c273b4a87927821a019803e36189a283690c60498512183850d276c0ba35680de15480ba31e81461028d62351834e49b89da9e68d7e48a99727398c9693d837a007a59e87749db3818b1a2948c4e3b448d32b68562836801e27640df02e8d6203746cf1b38511218c06693f9c49105c0669c48296)) (q (ReplayFast.packedGroup 5 0x26a8e7a36d8af63908072123864617590be09587ba13483c64d894ce52494b658794c5134c77a42680560018ea63a78f723d4876e2d49ca673c9c5a748867613487091eed4da4c4477b423a58d183d00e2948db62bd820e082808a4429c4a215a23e6da867e3878e2e38145df23f86864548209114c19a2b68e7a2bd82d25f289aa11485de225867e2c645df0668ada39e8af60b497ca219823e26aa51e3788c961779c7a72099c62d480564258005177c57a78c9e2a0f58f79114c8667939c6e69088960019e4a4708ea50ebc6be4b58eba4b4419b114808642c819a39e8db601c83ae177a5d215b856600a803209d860e1d3c8fe1b3ce4a3ba863300e861e0bf822e59f461f4c293164bb9a1e4c3460f3348b0e08281a6a1984fa00e834a0d1a6fe24a9641177c19a11490b201c83ae3348e7a3208ade880a8921778896083820a0228f4d177cb328c88aae424a1721a1a53618385de30391260fe45df0ff9b663b444ff0f48c4e0f69c6d12bc0861c4856694d8e1e86e43af298a10e0eb82a9114c19a39e80721239aa62089bea3788de635ea5d212b8cd2123807239e819a6a99bea3788de62088d7a2cca5d211484ae2b78db62bd84fe177840a0ff9126834a1ba187948d177caf6551a156299861a39b9b663b488fe876868513fdaa66fa97e601c871292290ae37286465668ed25529f466a09cb634d843d12bcade843802e5f98db61c4a48a42b959a39ca3c612b8525114c19a208a5d26a98d7a3798de22df9bea5f98e7a36d807212384525aca21a5b8a3c6149871242b959a39c84af3b48eb63c28d3612b4453208a5d236d9aa66fa8af62b782de334a15a1de810e44c419b01c848e066845202190a1114c48e01c819a0b582d239e8db62bda07e13f8a5a3818b726328be644d8452289a1ee8bf952a433a1a633444ff123807206684fe2988226144ce8639284fb3ac84f9143c3164ca44ff39e8af60b482d681f8db63818b72632845287ba2fe13fa5fe8368d864338b3286e8066303a53618783f913fce7a2bda07e36d8e066328b7285e8a2638b8bae8bc83ae7dd8e6286e89da1a19d823b444532dc8e7a2bd82360d988564318e62434a01284583ae8bc436709090dea099155066c2d60b48e7a36d8af63119bea2df8de237990b29de8d7a8208b32227a1ba43189da21988560d9819a10b90dd066c22687b87c628d82160948066102820e0e3819a6d981ca48591b246e91aa28e85e50d9cdb620a8a2e) (ReplayFast.packedGroup 3 0x47891f61b891cd0ceca52266a0be8d483390f7e886025808e3e342b708f824e091899a08385de79c8b1e1979599066e5e60f780bb06682b609180ba33442b729482b681540bb06a819a2b68a52893899a39e8db62bd807212382d2093823e5f2a07e40385de114860e27688963978e1e434a51e378870a07e84d2444803a993935602e93711c2e75e07f910a02480962ef44d30668ada39e8af60b497ca266a07e18388969478de208f89da8048a5289390d23878e62397895e06a900e09385de114886601c848e07e91128f184d242e84fe12aa475134c19a9478de2294899a))))) (q (ReplayFast.packedGroup 2 0x893899a39e8dea2bd90d2947889e5f2419b02e8dfa2cca5fe36ea5e609182d60b480ba01c848e066a43222589ca1dc8e7a3908af66da8e5e39882b60f7833a28ba1da2ef860611490c257f84d25f3850e495922e2459249134c6ba47286be4f2892255744532c7894e2718a060778732) (ReplayFast.packedGroup 0 0x66c2d60b480ba0668a52)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(4,7154040715702963204),(8,28637737617),(11,15143021127825),(13,11770663865476),(14,49578527),(15,19632032900),(16,4758337232223605254),(17,1893062500639052809),(18,51384837),(22,3338831523486442116),(23,51456005),(28,31859236396),(31,20418163742),(33,108211),(46,16524533657644),(55,8177368264413264),(56,8458843237441644),(63,7367579018531462),(66,13766483845257),(67,4439367835581750919),(76,9908640838686),(77,6867889386534492689),(79,108220),(81,54603912),(82,1804118820301838858),(83,14318919776273),(87,2292126543288753681),(90,31730014922),(100,11980178005638),(102,8460564455303724),(103,27694538895),(104,211743),(108,12938356226065),(111,8670640303837831),(112,14312722932233),(114,37294097),(123,27952963601),(132,55399466),(136,64317083),(140,3969688827540613777),(146,7755223844334725),(151,17061146137),(153,18347959796963803289910040523326837102220292),(161,6146009968129091592),(168,24736245896),(171,1021879155278048828401296),(182,96404),(184,29577276595),(186,55933061),(188,10066995192540174),(189,12901691921),(199,20075359784997),(200,1893942731504359945),(203,14588952216094),(204,8594893683830800),(205,20418163743),(208,16513239122462),(209,14039194304543),(210,32252157983),(211,14311925769224),(212,9432784883685892),(213,5299825340776992262),(214,10351428197436934),(215,64841365),(217,2272956331815577397898),(218,8668024526164615),(223,4294757862954541093),(233,4758337853920645636),(235,823095669225690259813912),(238,15967658250281),(239,15970879447081),(240,4477013928468009),(244,15967641948681),(250,108180),(252,2021311946521595429),(253,8597241175493668),(260,2255781977854335519),(261,4348836310242628230),(262,23533000236),(263,31587128876),(264,31586063916),(265,23398784557),(266,8953419741340276),(267,8635455931757191),(268,31451845677),(270,16524814698541),(271,3947871134829069),(274,8460705126259886),(275,14318928699437),(277,11565311005257),(279,4477020779348535),(280,16315023723145),(283,14593398482057),(285,121020),(286,28368513673),(288,25684942380),(289,3840668213714445),(290,25281507977),(291,31859234348),(292,49370156),(293,61953068),(294,16176641039916),(295,16792833519664),(298,8386960110411272),(299,2356291079714070420634),(305,20217631886863),(307,5378642594998538279),(309,898931425876523322727977),(311,6520605427962500),(318,8458844713820702),(319,15967629365769),(320,1097695633779054566475818),(321,8985096191822998),(324,8458844723556372),(327,8456229076647985),(328,6633282055434427945),(329,8456229076656177),(332,24713124393),(339,529828537933653616107524),(342,66706153),(348,12531015438503),(349,32798503090),(355,15828877659801),(367,16520107335761),(369,4439965969909390998),(370,55648340),(371,25404948496),(372,27430010956),(374,10911423485731878),(377,6658448092853780),(384,4006810751191577271),(389,27698446414),(391,14588951167000),(392,13081444705446),(393,2272956331818945424521),(395,8458012549489182),(396,7472095286017557),(401,24471744569),(402,32252420126),(404,96813),(414,11052161512006698),(415,32935873173),(417,16520375794257),(428,16524812582574),(435,28503781456),(438,16788125427728),(439,2292232507110735380),(442,8735442103834),(444,23387209275),(446,8602976033353),(447,8949360846994960),(456,2273100447004600392871),(458,25550745665),(459,26749511816),(467,28509043352),(468,31730014868),(469,16520376819793),(470,3718151481052403729),(474,11406618723912196),(477,4367591991131083308),(479,2226983481062397931158),(480,16793103069246),(481,60140237),(482,14592996589632),(483,15696548434117),(484,14595962014340),(485,15695472822345),(486,15696547383940),(487,15696548432516),(490,15904050614934),(497,15833181032070),(499,47270107721),(504,1876493624525753364),(505,8458432943530560),(506,10492577332614666),(507,14591117512734),(511,4439755275993715350),(513,4205180654958488713),(516,4205497726623100036),(519,23380213668377),(524,15970888681608),(527,8319479457292856),(530,14821020293719602),(532,7473132517749790),(534,32408182473),(535,8458424866349632),(536,4348835139864040070),(541,1025761389537809930756),(543,1154870055825410652180),(544,2996110820120584),(545,22722981000),(546,53304491),(551,4511953607518947994),(553,31730014916),(556,14661984791688),(558,4584149662557071436),(561,6903391588219657802),(562,2996110820121608),(563,11759150178277902),(564,8601301947608243),(565,11759150042745870),(570,14175569224256),(571,14321487285390),(572,16383207117966),(573,20145018773517),(574,16383071587470),(596,2722049399440033980431),(598,32400841260),(608,14390073040969),(613,14181617164881),(615,16317849118379),(619,2254040297070268808252),(620,11970670340647492),(621,11969020535539732),(622,11970670340647444),(623,11970670339852308),(625,8599304352582156),(627,25411239976),(628,29046971013),(629,16796599294612),(634,7469549045710907),(636,4330643162826840128),(637,10067617829893134),(639,8390126300615216),(642,33200091784),(646,28681277053513),(648,34136948282),(649,32542149860),(666,26130208839740),(669,16512023042624),(670,6039122466071680026),(673,15352408909904),(682,54603918),(690,8953626027960400),(693,2273317395497682570406),(696,8248840961756310),(703,9432437527678468),(704,24202299093072),(705,18499644968463),(706,10491890137583117),(707,16795517921360),(708,2805925565144492953613),(709,15971274220073),(714,8599305183600676),(717,8599305183600696),(719,114324),(720,8316176091633701),(721,40701060),(722,2003440557538418701),(737,1163965887745850637102217),(741,8949360853286440),(742,25680485933),(748,17478117785147),(754,3912691738511876),(756,6661411623424031),(757,24754071572520),(758,213845),(760,16662521303753),(772,4296968094113818),(774,10492439893397005),(781,32936921749),(782,4512023977606601899),(786,8598067419839508),(787,15967627530761),(789,31730014908),(792,6627315076321809),(794,16386971770993),(795,32408720940),(796,31871310380),(797,16247378249876),(798,32408717868),(799,32408705580),(800,31869737516),(802,2217886738614036542509),(803,32274487341),(804,16317982808109),(805,64317074),(808,4439367628214316169),(810,24273570015764),(811,3898581832712670854),(813,12523604835871),(814,16451656322694),(816,16588417606801),(820,77968),(821,1163753714054096768537220),(824,8460291869331529),(830,6133640807612977),(832,17487022103726),(833,32123737738),(834,8953286329195687),(837,14312731058697),(844,2292234089269327415),(846,12964288078585904),(860,8315758390290956),(866,17212950832818),(869,16793100385301),(872,16867872835732),(880,34290363571),(883,14593940336680),(898,13150294462104),(904,16795518935097),(906,4477019709533727),(907,32542151337),(909,14592593963657),(911,14682070451279949),(913,26267917806702),(914,14593936105492),(915,26267917802558),(916,10533438007312),(917,14588946952212),(922,28494037022),(924,17557085609150),(927,96426),(928,203559),(929,14593936080404),(930,28471213081),(931,28494019604),(934,207625),(936,201485),(938,207629),(939,199439),(940,55589913),(941,13080630164537),(942,4405481256820795),(943,8140671397221014),(944,2199871742325576218),(945,1913118077396995599),(947,2292127780511710255),(948,14593940299816),(950,201509),(951,203557),(955,8458284880412736),(956,2255782325351905339),(957,32812660920),(958,31729752721),(959,1035018993425958576138),(961,12048903512712),(967,1071571476084353429012),(970,16515260792881),(971,211767),(973,215863),(974,211771),(975,15903245824167),(981,55915144),(985,222017),(987,16792295134250),(988,203589),(989,1155014416064855172122),(991,6486179387043882),(992,4477016618603068),(993,215881),(994,12045542297732),(995,16934843550870),(996,213837),(998,14868009003144),(999,211791),(1000,217935),(1001,16383070510219),(1002,6132539140103198),(1005,66677823),(1006,4406441714939924),(1008,219989),(1010,13378805574969916),(1011,7444245549811274778),(1012,7732475925962986522),(1013,539384709942891189391394),(1014,208745),(1015,3947878920768009),(1016,31182098473),(1017,3970782161138690185),(1021,2039433621913493545),(1022,220001),(1023,16792295066124),(1026,8495403609958545),(1032,8192407150157),(1033,24601498756),(1034,1804116892665793037),(1035,27564005003),(1036,4439367835568378503),(1038,217969),(1039,4439367835577029255),(1040,1750639676395390996),(1041,15147331818117),(1042,2033040466223837549190),(1043,8177645568496324),(1044,16798747553975),(1047,213885),(1048,12662664876581),(1053,1173569424516829970999),(1054,15695473642133),(1063,16937801314457),(1064,32804532402),(1065,16519555752512),(1066,2021523671229419533),(1067,4186954734404983849),(1068,32945580211),(1069,8744173077047),(1070,11565298647080),(1072,16520375738944),(1073,8811376984816277),(1076,34291436772),(1077,2021521471400057353),(1078,34290390244),(1079,20574442630),(1082,8456225842823729),(1084,10533713810569),(1085,7610357008895108),(1088,55933062),(1090,28627506310),(1091,10534383063172),(1097,22723502729),(1098,55915153),(1099,14112228976785),(1100,27553500292),(1101,34291438281),(1102,28628561041),(1103,6697698988422711),(1104,28628558468),(1105,17556412672687),(1109,7612489326465156),(1116,12944004383282),(1124,28491950145),(1129,16798746767543),(1133,13766483842697),(1135,22967089928777),(1137,23381421625876),(1138,6415532253543952),(1140,27023450757),(1141,24273570015812),(1148,11633225438345),(1157,28491950096),(1162,16662522088492),(1164,1894259597957144077),(1165,2346344452284284705296),(1166,17005178898615),(1167,64869604),(1173,62972000),(1179,33215076908),(1192,2292126612278763039),(1197,6167798829356164),(1198,16247378249867),(1199,5921432907567134),(1200,3284753063570339352),(1210,12527378392600),(1214,32399241873),(1220,32252157976),(1230,7984500744212),(1233,53302829),(1236,13378666927266364),(1237,6133640799216158),(1246,13081981779004),(1247,16791481901092),(1250,24607806088),(1268,17479191789115),(1275,32252420160),(1277,2356399446548370248359),(1294,28507678796),(1305,32122936877),(1308,586198478063833341347039276),(1314,26267917774367),(1319,7755158359740555),(1322,14248458133124),(1324,31197056041),(1328,8948384123342879),(1336,17477312478760),(1345,16584248987692),(1348,8495405637407428),(1349,16798739162777),(1350,6697699686028420),(1351,6677217972756),(1353,31730014875),(1354,33618519730),(1355,26267918564407),(1357,4472546357440031),(1358,23380213668425),(1359,13694354521346087),(1360,6697699010182200),(1363,2292234779155800126),(1365,8601098345623736),(1370,4477016615451668),(1371,7048846794588223),(1377,16868546303021),(1381,17478126174783),(1382,47799359),(1384,32797451312),(1385,24608591001),(1390,3753896878814827056),(1392,24731742225),(1396,32400308268),(1422,14183077026368),(1429,8744166256159),(1443,31854498861),(1450,4006810751190003367),(1451,4186672297880359484),(1454,16524545479213),(1457,16796599260294),(1458,4511953608862422573),(1461,34291178686),(1470,25278619180),(1473,14112771347500),(1476,29978857513),(1477,29974138921),(1478,4186038428881683000),(1479,3898511326529539625),(1480,8495820101198380),(1481,49353773),(1482,8177090291605545),(1483,15970754441873),(1484,2021521471400058893),(1487,16246438725771),(1489,58554413),(1491,16036111405223),(1493,12942787024428),(1495,16795919001636),(1496,16797529614372),(1497,12664957903493),(1500,29978872873),(1501,16035036090009),(1503,1948551218833166868),(1506,8597225580022293),(1508,14248457082412),(1510,28369254445),(1511,4403550145198788805),(1521,8812959148119219),(1522,4331809623768406170),(1523,25537051665),(1524,58551359),(1527,8598068225145912),(1529,24742799408),(1534,4403829829569927230),(1535,8598051826720789),(1537,34136965183),(1538,665327331016819347974),(1557,31197065257),(1558,20080192932365),(1575,7331414429409801),(1586,16524545479372),(1588,9439381952926724),(1597,22315848233),(1598,12662650196519),(1599,16861149089426),(1600,4440104917056171155),(1603,153381),(1612,14680278366460442),(1615,16524806543015),(1619,14318382915592),(1628,64317077),(1629,7331012851819025),(1631,16795505303560),(1634,7330050775458313),(1640,7328118302055433),(1657,12530342776465),(1669,61953069),(1671,8602976034875),(1675,2254256676005040132617),(1677,15968187217961),(1704,31187849261),(1705,32797451412),(1716,11759356200902175),(1720,4331669437093847689),(1723,33743280836),(1732,8951010105786398),(1740,23379083327),(1752,7984500742729),(1753,31186832425),(1754,17209721459866),(1761,4185962896372824112),(1773,55937177),(1778,55933081),(1786,64346835),(1796,32122162831),(1810,7048439730082438),(1815,7226434788877),(1820,17487022085799),(1835,19661703626254),(1836,15697218472580),(1839,4313584117678173846),(1847,23370956343),(1849,64318643),(1866,12523604835870),(1874,2678969353654309),(1879,30659676804),(1890,7825802248416918),(1894,6697278483488805),(1902,16313948112969),(1918,3665026476184084),(1919,31326309001),(1944,4477012720509983),(1948,2051378665478860903044),(1954,4295746325519301680),(1955,16799528473),(1963,4439367422055885961),(1964,24873865257),(1972,8598068233010232),(1976,15146913442949),(1977,15973971226281),(1979,4331774300477556880),(1982,8386962000501822),(1998,8178604548119721),(2002,2292234640508090388),(2010,4295746324714018872),(2012,8600954434777129),(2013,8672011196919462),(2020,47802007),(2032,8600955257933886),(2036,4406030333931039),(2043,10280714513697284),(2044,32528492181),(2045,25549431961),(2046,10915272985439766),(2047,1154960022196118910490),(2048,14318905096237),(2049,24736246920),(2050,48050824),(2052,65889938),(2054,2272685728191374778006),(2055,195425),(2056,3680293098833067032),(2057,27026076295),(2059,7084723748284552),(2060,8460704583865999),(2061,55939717),(2063,6625265192346756),(2064,31855302282),(2065,31855302287),(2066,8811378329081483),(2069,32805857940),(2070,17479199915551),(2071,187149),(2072,10252243475017),(2074,199467),(2080,2217886738614036568218),(2081,2273262788112289967247),(2082,31452649103),(2083,2272956331814239162006),(2084,17556276605081),(2085,199463),(2087,1173569001409530584602),(2089,16034633436815),(2090,8736113192479),(2092,12674015932998184),(2093,5316502733550800912),(2095,8142874722520726),(2096,26757124263),(2097,16937793188009),(2098,16933634019990),(2099,16317982808177),(2101,62740111),(2102,47802005),(2103,8670640303840903),(2104,4511425704497862283),(2105,11970670339830292),(2106,16524545476653),(2107,27952979976),(2108,15828877659785),(2109,16172475043465),(2110,61695643),(2111,4006810749442281639),(2115,48050836),(2116,13378805574973500),(2118,14868143219335),(2119,24204447889481),(2122,215893),(2123,5660817894048296479),(2127,26267918565943),(2128,211839),(2130,13378805574973505),(2135,24736246932),(2136,6697973866329655),(2137,13378666921755195),(2138,16797136956100),(2142,34289608370),(2144,26757640840),(2145,13837351069841),(2147,55915668),(2150,26267918560799),(2156,13837351070865),(2157,28636704409),(2160,195393),(2162,11547633910583816),(2163,51304494647),(2164,3428583546447745574),(2165,26267918560815),(2166,16383207119558),(2168,8670227180917398),(2171,28494080647),(2172,7472853366680201),(2173,5984586550283639364),(2175,16588423115409),(2176,53818516),(2177,22722979985),(2178,53818389),(2179,27567399560),(2180,16937803682488),(2181,4406442120738836),(2182,27567403665),(2184,26267918593086),(2187,15969948371080),(2188,32399250065),(2190,11757088458445326),(2194,26267918593134),(2196,7047339143139972),(2197,30793640649),(2198,8389854532038313),(2199,24467286665),(2202,2256100293058013716),(2203,1155123350046240713284),(2204,4186389995724021892),(2205,8460704180426383),(2206,27418204176),(2208,3970641080187719812),(2209,7473339381654148),(2211,14868151087752),(2212,16383207118025),(2213,7444350964144305695),(2216,55330515515),(2218,923708835994542283268),(2219,16455819415183),(2220,15967662726825),(2221,51035548219),(2222,11969020535536185),(2226,27025822361),(2227,53835930),(2228,33199580821),(2230,23376050819604),(2231,28507699805),(2232,10278584881795109),(2233,12526297310736),(2235,23380216818196),(2236,8213862748890262),(2237,15696548432533),(2238,10072565632218134),(2239,28494080651),(2240,12527385520774),(2242,12045542301316),(2243,26130198591021),(2247,64072340),(2248,47802011),(2251,4402210514662880823),(2253,1163698192655484591090729),(2255,496790094862269765913604),(2257,15969947823752),(2258,1173497366922792041531),(2260,4006703821669096598),(2261,13378666921752635),(2266,16314218419850),(2267,32805857988),(2269,24204447887437),(2270,2292232096407903775),(2271,17487552147113),(2273,13070809715239),(2274,12933370237479),(2276,8672153878753449),(2277,55915673),(2279,4403017963148443672),(2280,8495820645179025),(2281,24206058500176),(2282,24206058496073),(2283,24202299088457),(2284,31328406153),(2285,13766483585673),(2287,33734350479),(2289,16516072390705),(2290,14588955633695),(2291,12733671063592),(2294,4187376536704610473),(2295,10280714513697293),(2296,1035018993425958576141),(2297,3699934612167178),(2298,58547263),(2299,14934711012484),(2301,27693764239),(2303,2021521471535075341),(2306,10351427123695110),(2307,28642194053),(2308,16455824414833),(2310,22962928652814),(2313,6132534844603416),(2314,14179603649673),(2315,15347834754185),(2316,32274486981),(2317,16447352950406),(2318,7048441744134788),(2319,64072345),(2321,4581572671156539422),(2323,4367733624648847527),(2325,10312046829900804),(2326,7473132517752862),(2327,12527385520783),(2328,14595398087232),(2329,16520780027977),(2330,16035036089990),(2331,29978876969),(2332,12530342776457),(2334,23393763374),(2335,12530342776463),(2336,591367760946399666008111),(2338,4186954871843937449),(2339,32538641),(2340,3591808188923841668),(2341,47270111824),(2344,2134497453355707477130),(2347,17480431262887),(2349,10316731723073576),(2350,20433650240),(2351,39909440),(2352,8602976034836),(2353,7258439050362911),(2354,4584325245934588566),(2357,27835835019),(2360,64345812),(2361,8986886527348377),(2363,29583837332),(2368,2039432382943092238),(2369,27702433451),(2370,16788112844864),(2372,1958044092347040692240),(2373,2272956331818946997391),(2374,12428827528575036),(2375,64072388),(2376,8142461599575702),(2377,2598550403454615056),(2380,15833180768905),(2382,14868013200017),(2385,9912273109534),(2386,19359908417),(2387,16040145816196),(2389,128660),(2391,16589473763376),(2392,57768075),(2394,11759356201950751),(2395,8744173074457),(2396,1155014979221235724336),(2399,23380216818244),(2401,34157225131),(2402,16315023723157),(2405,28636689032),(2409,39909472),(2410,27420311628),(2411,16383071558791),(2412,14033968463902),(2413,32408674958),(2414,27971640977),(2418,6021283025603812881),(2419,2291987043023354927),(2420,32677944012),(2422,6019629290723229201),(2423,34157226730),(2425,32274501324),(2426,16524543891627),(2428,4186038148366626847),(2429,4006810749039628455),(2430,4439367835583327367),(2431,63530645),(2432,66713317),(2434,14595962014396),(2435,4511953608862424235),(2436,8668436978551961),(2439,2051487103507484191878),(2440,4186954117532690568),(2441,32408674952),(2443,31186575017),(2444,8947292807660063),(2447,34116501023),(2448,8811378329097355),(2453,34124133952),(2454,17479214612544),(2455,17557083483823),(2456,664967043043676131844),(2457,11757019469455886),(2458,30781560458),(2460,24206058496025),(2462,16315023724741),(2464,6415535482896423),(2465,1163753641890677153403524),(2467,5768587832183517231),(2468,5001753561144329),(2469,7472851218407561),(2470,104124),(2471,28642218649),(2474,26130208041517),(2478,4186567089708147336),(2480,7254657331396666),(2481,591423154658659942552602),(2482,27961668241),(2484,17281662946454),(2486,7047332682039839),(2489,1804294742163609613),(2490,3970641080187172484),(2491,13694355192698378),(2492,7047332816257055),(2493,16315023723140),(2495,7191370993541696),(2497,27567411857),(2498,4313616686946524808),(2499,7471605118696991),(2500,7049610108670598),(2506,31998188233),(2509,2272956331818534903951),(2510,16383207119502),(2512,7255758991556666),(2513,13378805574976060),(2514,8458012549489216),(2515,16659806765),(2516,2272956120020000248452),(2517,4331774299940685968),(2518,13378667731272252),(2519,14110350187659),(2520,8494579525974673),(2522,32805067412),(2523,26267918588990),(2525,14589372738180),(2526,32946903764),(2529,4406443328698388),(2530,49361541),(2531,8672154281406121),(2532,32407657156),(2533,4439156453128106121),(2534,32943220915),(2535,5660817756474064410),(2537,1173624347321253263380),(2539,24474639527),(2540,4439367419895815815),(2543,17557083487415),(2544,64342227),(2546,14867881603720),(2548,25684174482),(2549,3916595128752738948),(2550,22565376017),(2551,32132650641),(2552,16520779472969),(2553,2273154701721228365991),(2554,8460429710954664),(2555,16040144767620),(2556,11267597743451696),(2562,14318921349137),(2563,2272559028165815642761),(2564,4331881025181948078),(2565,14167104061457),(2570,10669538705438),(2571,37812288),(2572,5005537569939976),(2576,5768587832183516713),(2578,17546999319694),(2579,17070622),(2580,10462028923422),(2581,11979775302696),(2582,31729223868),(2583,15970888682632),(2585,16933231366806),(2586,3508707612705854355515),(2587,3824127636565685776),(2589,12529399049874),(2590,3876132708717076),(2591,12668992310422),(2592,28671616526916),(2595,5357938585176137),(2596,63551667),(2598,17475164995096),(2599,9908640576543),(2600,96277),(2601,6485350165795336),(2605,34124382745),(2607,8602976024084),(2608,23381424777748),(2609,48050709),(2611,32400826001),(2616,16447352950417)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26109,get4 s26109 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26109 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e49d667558d4a1f49d590f7c31e8f79a4d0f4c0ba49b80e231f8c366fa81422f08072123839a0f383aa0f49d566d98fe252c9d3667c8df20a58066046866a40f841603e83be06aa3e50f4c3ce0e683d237ca0fe5c785fa8fa98150f4c39a2f0a46e418851e18a414303880ba01c8142177854a0e685e66fa83de91b851e18a83d265483c664b462b31f8c3631e8c6e019a0f22cc8bba9dea3ee2b8a3b635888290f7c3de37ca0fd179c39a17986821659eda610983e78ca0fe0f2862a65046830e698827b09f7262183ca83f998218ac066024a3ed152c5de02e854a18a85961a08d627f64683177854a18a85966b79ec21239e1a02e8d0e07997323519fe518ac54a17780ba1239f1e69c9e327788b6a014811a7fb8ed681a87ea3519f19179c57a16b9f1d152c5de03880ba31f848e30d8dea179857a69c9f0278c9de2152811a0c78d4a3b5a6ee7c645e77949f566a39df20c7811a1838ed67d7a06a35287ea7db454b7c29a727c0860e78c451f0298092102850282fa08e35d9229140c02a00589c229882510f7caf692ba3ea61c414b85e8d8a9b4871a3808629050c0ba356851e03880ba31f848e0509e326959dca165857a7b09e5230d9e9a2db887240a80ba31f8c367a69a561239dca046981e606839a3f8829619a926e37c903e9c487ca052414314780e202e8c7e12383de5f597da75d9a0674f859615e8052079811a76b9d8630d9d9e2db887218381420e68fe23a982963dc866a1da926e37c903e1f2a7110f7c51e03880ba31e8c7e343848e0e785e6079860e14084a61528f163c38ede81a83dd140dde21658501183c1e621c88f60c745e70e780e202e8c7e1239a7268c85966b78c366b0a2e23b5953e3519ad9147c0ba177851e3589acd177cd5a02e451f02e8c46147a55e7aa451f02e848e177839e14745df02e8d62769451f3438d623519e128ff9fd512cc7d212c450f2d59fee3b98fda2f38bd62e487d268044b32d4a6e5038c0ba35880e1096dff639d8719038c0ba49b80e23638c7e01c848e311868a143825a12c93d650493fe3848ac638e906e3f0851e8438cd249f820e082881e02294062b68a528639046a0a451f4f593b239d8d3250544b33118d8e096868a0c182fe12c920e4c0957257896629b2a10e0b18e125328ec256b44b33638c461a28ac2147a10e1c4959a39d8eb612c95f65a7953656f44b33638c461a2a65638e905a3cea14212c85c652295f9171c68a84b44b312c9559147cac20bf868a33492ee92e92ca08282c638486ee0548e3a41681a285082f227e8e768889319096c68a50285d257b96926cc8ad20b18e1238e905a0688f3a1a0855656da10e334930e082825a8be450f39d803a1c6850e4e58a2212c450f1c6803a143851e12c93a1147c50e1c6803a311851e8438dea12c913e4e444b33ad8d4637a97e63df84b27be451f0c5871a1438eb600e8d8e1a28cd24a792724a69286083820a1178e1695c92763b3851a37a928a49aa4ca05e827647c450f56698061bc86be843a8b64b641cf07381ba62544fb0718d1507cd9a207ca691114c45245b44af29f8a3509ec31609e931e244932d09ec9262419321038c0ba01c8e761c684d2037ca222ec86f21af803a4ea40bb01c8c4602e80de12b8e7a37e8dfe37aa05609e8e6e1358712198865e038a3c633ea4ba39a8e8618ca3ca3498d363649fe5135d37e0fac3ea6e585966ec43eb164978909ec0ba12b80de01c84d61978dfe39e8af6377827a18d83af0faa0fd09ec6623348c4637a8dfe81580e21348e7a377827609e850e14484fa18c8e6a3ac832e49e929228e83ad13ed56e00e84f9143e5564748e7200f9132308a4d6a0444d703780ba37a84ae134807256644d33658c4912bc0de02e807239ea556135a32215984d212b44d739e8af63778dfe021866217c85ea9ef8a363089cbe33f85c62398aa912bc56612ba5d1134cade974434391598590ade4567fb419b17b8571037c2b6836819a08980ba01c8dfa37a84d2199829603783424fb84d614395b657b969214785563649e3d143c50e47da8be488450f072894a91f9eb252d9a1e53744d753492163f8a47e072434337e86660a580de00e8342135829656687125f385cd135c03a0c691ca45e871245b93561359175037d9e608388fe03744d30ada0da066822602e863a01c8c46143860e17780ba18e8072311868a4c485e64bd92d24d292c213445e701c8a3a1b292d617992c51b2d31202e866a0e6863a1a2852a1b887461b286be4b746e32af8a3a3d78f622f68ffaa3089b68dda11e4ba9d4a71a460f1a285de4c4933e4b392f24d086be14a8e121d1a1c29d645df00e8e89143ce561e282fe39a44d3364a481114c03a46b43df2c2a3dd0adc2b602e866233442b7066822602e86620ad846e083833b23f8e490adc19a02e866287b8dbe197807226982160ad88fe39e8dfa37f8af683f8a3603788029c442b708589a6198a2fe87b8dbe197820e082a712a19a429) (ReplayFast.packedGroup 6 0x3780ba49b8d46358814a177800e31f8d0e12383720db8142427866290fa0da1588aca007a6f601780422d580020e083d1010c042675438310f850d0dcda4a71d843e754414301c80de02e8d46358814a31e8c7e343848e0db813a1f28bd640581423b6985a68983f267f413b04e8a525e7a51d0dbc3b6874413b04e89ce3b487ee249803a532414b0f781490c9d4b6537a8be53441d78bda67a118a02d041c7ca041414b01c871904ec68a53994ee53ca56e4aa411b2a28d86a2440e3672858267b400f02e811a123807202e813a0db800e07583260388c7a31b839a0528c4e0dc8066024a47218aa3ee414437363b83e2637414b0e6a44e91a974e26880aa029923a05285028cd43273438af62bc973a91b977a34297ba42a8d625ea41d70db813a01c81d60c98af692ba3ea5e841d7003836e04e80e202e8d0e12389a2084847a5c3973648a81d62ed8bae5ed8b165cc432737a83250cadd0a1f698f10c9c00e0db813a03880ba31e8c7e34380721238d623568d4637f841683f839a199865e0dc83962e28bbaa17907a0c99d126789c5a42a9d210c9c3260109c5674690d663a432767b99ea67699ca6708b4e35b8c1e1d2832a3f5404312c81e6714a3e2742400f0db813a03880ba31f8d0e01c848e5e097866719c3e71a83263588d5a3519c7e7209c8a2e38c1e0e0838a7238b4e35b8dfe105a0fe636839a1f781da3f58bce003901e3a680410e2c0ba31f80e204e99c63589c7e3569c823519c8a37a83835688c3671e805621c8bc90dbc0ba35683820db9b650e0c13a0e099e272081de1239c5a02e8d0e5cc8d46748436f04e838270b9c821239c5a12980e26789ca602e80720e68fe20db80660a5838a19d9cf217f926e5ec97ae3588dea79c9d1274987ca7ab9d062d9a6e50e2d5624b1831655943830e0813a01c83de1c680de0e1e386708438302e811b04e8e7602e8d0e01c848e1c680de71d9c4e6758d4604681de3bf9cf90dfd0d239c436f0e69b663f8829619a41433f68f1a0509c367189d1a67a84a62c441430509c2a70390aa66f41433f68f1a404a06a82584ce12f99c22c49c5504ec0ba01c81422f0813a137836e3f884020df845239d871e2e597cd0dfc13a33486620df436f0df807212a851e0db86620e1436f147837e03884aa0a7828e137813a0db814202e809e02a81ca0e2860a0e0a6d236292290e2c0ba34380720e28e762e2871e1bf84523f783ce648451f0df866612ac4de0df836e05080e202e8d0e01c84aa0dc839a2d5865e0e58b8a3f78bce4058eda8f7851d0dccc7a31b80aa029a1ee0dc922a54a8a962b844ab137836e0508bc203880ba31e8c7e12a80aa87ba51e294907a358883912ac0ba0df8e0a137813a0db81423438072123a4360e38b8a3f784aa152993a1659915152c0720f3a855137c13a0df80e20198296137837e0388296019813a05080ba343848e17983ce17e8596163854a2e4843e69e9a1a30783f23b187ca8949991152dd7a74e854a67d45fb05085e6038836e02e8c7a31f8d0e1238d4617e9d426849db2152c11a152985917ec3ce2d585fa0c7a3de6b29a3a41e87ca0fc45fb2e4a4b5179c36e0508b56123858e17e85967749a627b285e675a45fb2d59d4678e9a3e76d85e70ea953e3b5a3dd163cd4602e413b04e836e02e807239d871a0379d9a7a4451f62c8596626413b038813a05083ce06a837e0db80ba31f8d0e01c848e3588d4654189c6082847a02283de37f851e962910a1c680de0449a26153cefe6ae451f0a583ce2d5a51e8bfa42e1058002143a0b20189ac5105c3ee83f43df39d80b904ec1420f381aa0df8b5603880ba31f8d0e01c848e014a3de1538ee23aa813a044811a3589506082808a1cc910a9628d460848b560f3a3de3b98fda343926e37f843e2f3a0b20f78b8a78185fa1c843d382c83dd0dfc36e0508b5612395a23ff8f6e0f380528f7811a3b88eaa634836e1238f6e5688ffe04681422d583ce8f78ed681a87ea03880ba01c8b560f3a3de3b98fda2f08c7a31f8d0e49b8e06427a21210f8bce294907a2e2a69687b83de102838d0dbc1422f080e202e8c7e34380721238c360f484163588d4637a8de60df85e606a858e147836e7fd8246922458f02e8c7e30d8b562f08d0e01c858e1a08b8a2ee8bce3f7882a405810a3b6a3de62a468348a838e366a1ed163c07216382463cf436f12380ba34380e231f8c360f48d4637a8142358837e17981aa3798e761058bc201c851e1a0836e1c7468302e80720969f39147c40a01980ba31f8c3689c951220a87b2287922a366851d179c5e615e9f5a6a19dea5cc9e49179de2a7c19a6a5cc9dd90dfcb560c78ee63f68bd62f387d22e3837d152d90e1fa44170f480ba0388c7e30d81422d58d0e12380022f3841682c8b920f7cd623519daa683860e7684357712a3b640c40032d59012405a0963b6831e8f79fee0f79a0268a80022e48355147dbea9dea2fe35ea36a43144173438bce2f58b8e)) (q (ReplayFast.packedGroup 6 0x39e8de237e8d6630086a235384a60218b0e0ab87ea22284368228ab600c88f22b7856284382790abce7a3018dfa37d8de20ab9f920aa85790abc2ae1568e7a1948de237d8dda37e8c063598d4e2fb8c020f1841a2c3a31e2f78a261578486083a7969e48279121d0f280242af39e8df637e8c063008cd284382ad0f1cb0e8c78652256878e0f18cd220782af1589f920ab43c701781aa061882220d85ae16a9bb26b99c0a66e83c6121483720d9f7a6a49f7e2d8887520dcb6a1708b426f6887666b4823017883620899ce7319cc22d6887520dd9ee74c9d2e7438b5e21d482301785b266a9b726de9b7e2d98875207e10e96e8cd11a8c2ce0b4a32283e952684384362c38cd2a33827917dc55a118425f09785f649192361a841f707d81ea65f47ef81284951f9c53a1f9994e0f28b291fac71a03797a261385ae61d47c32cca2f297f90a1184c6127e447bb39ca7be370414309ca87d04ec14204e98311e2c98e16f8b351dfcade22b477b294899a947a31e093823e3e2a30a06f820a4428b46203841a062a75e25f470b30e87090d2d312495834a0c5940d1dbc122118476b094a8763e3474b13981fe072860a00e85f90cec2263348f8a083823e0ce4747409863509ec74600e827a509943e24086151d1d63a1c8c3464ff470b1ada7be5664493124a60e11d40ab0029809029c0aa0299d8a97d46ff6ae9ab23449ab51bdcdde282426f09b90dd1bcd5ee0c193d509bc26e0328885160c58269446e333491e247d922218a921a2b19fd246046db1828cd21b69bca48546db1b691e24899182488965647d46db4888cd209c8662857921a089a8be47d46cb52aa5ae00f43f39e283f11a8c25e17d92664859a1e48145e71a885e51a0c31a0c5845919dc3020c6936d18ac2f2488460f4ec830656d460b097922517fd41614d940517ec25e46845f7097925d179c6ae9d345cf173964a1a695dd173c6a61a39609163c58e5e6847211f978114dcd923f2445b0c2915a1168e0e1a985dd116c30a2b1917a84f907e41782f285243332a981be2d142f33638d921b6425f173868a2ba85360cc8e1609786f60b186ea47b8ac60bf915e116905a41b81a28508ffa8888e4e27e89e227b8c9a0bca3a63f3815222f88fe21088f2479425f14d917a0cc868a097a1ce1ba907e29b905e456919e116c68a116a3550ccd17e14d91de1c09202179853647785ce1a2952e41f905e9d18d8e3648331179c5ce0c591f514dc5ce14d91f6179831645845e714d85ce1a2920238385dd14dc5361738e161a285e646082fe1779165179ce16173868a00e831645685df198a10e86da51114dd22200e919d116e2b63944447089a8bd110c44214d853e5a044435348542540421308484465d284425d044471168446603458f1639799038c0e23ff99cd163d7421199735160de6a11f9c7d15fc466676457b1c58fb683686465f7457380990dd153cc2e83a454b06f80f9147c2da8b380662d143f32b783f1143c90687d4503216899a293a0ca9488dc61df8be254444fb32d9d29137cb2236840432fa8041133c9025df44bf03ba6b912cc4ba48c44ab1948001129cd86961418b0629791123cd5280c4463685849510fd586000441717da2d1035c0d602f83f32d182e50f8c296a0343df0e6a3350f4c63e3c741b707a88ca06d88810e2ce0e1a9a7a50e0cc7e22941f365d9a426c581ba793419328b826e06488ed073c08a00d41c307ca0ee07381c262f41f313e81f10dcc12200d9026640436f35c99b5070c1c2a0c434307f8cd109dcdbe42741e707984ee1398621079c88a8ef90c5052c65619393ee4c4414305085ae15e9849050d7c2160978d038cffe038413b61885965e5411f5e8983615e984d01cceb6550404f01380727959e3615f9ba901cc07202e857e6eb8d126e940bb7948d12796407378e8d1278c404f0138d1a34b9c027c6857e7db404f7da804e15f9bfe3489c05013df163489f21003cd1a34b9e15000c13a02e8c6e003800235f814a39d8e2648a90b22949bea1778c7e01c848e2b69ce632580de00a803209da4a294897c6069975a5fc976a5d497a261c981604781b6013834104ec00e65c8001010c65e7b94003177800e00080421999515010c0020e6814a177800e02e8c7a31f8c6e3438072123926e39d80de01083fe1029556831a7ae3588d462838a528f68ebe48a855e38d8cd20db8b0e5f781aa47c811204e97fe6e7413b050854d010c07202e814a39d80de000839a177800e31f8d0e123865e836a7ae2348402118805e0db8042163813a3588ac904ec13a050c1e65cc81410dbdb9278285c271341437eb860e73e413b6ac850e675411b199909d010c3727a14003052800e02e8c7a31b8d4600090da0468e71000c0ba49b814a177800e31e8c7e01c80de000857217b9516884813a7f0801f00783e20f59c75007dcb60f39e45000c07203780ba3518d6205285de343848e0009e027a19fb27659cf26ac9fbe0e790a9000c072) (ReplayFast.packedGroup 6 0x68d40a06895b5077c152502827690f95b659f8ace068dfd257b41533638d9294240ff01680e65a5940a03f827256d965657b40ff0399696502805a298868a03f95b6866907e417853659fa43e0918dea0aa40ff5a58e0e1a28662843a1b6089967e8858536278905a850a63e88840e701680e63638d920ab40e70168ac603980fe39d93ee9d2815207781a23fb41df847830648241a303f8e7601680e64fba74a0548ac61a2905e8d5a89d054cac61a293fa0cfa11e5018fee90f905e363a3564f540ff039805a2b1868a18280fe90f8d8e05493fa5058942946a3a903fc60a0c1868a4fe85fe250a01e8ea40e70168a6200c868a06881de46093b209c866236fa00a03380e60d98e7a0d082462b69bb69a7850233580fe4ffa8162a14367039805a2bd8e76192894a0cf94060918ada9a78cd5077c1a20168a6200c85d61b881de39e8ac61a294160d0a43e363a112416a14287393d50d0d40617f8d9241b8ffa3f0a49695f891e1d7951250041df0688e76016864a17586e2252833e0d08652000940696ca43e0918dea73993d61559ede0db81de78d43439a794050cfda1e4f541a306885d60d041a32988032068830689e86da4788ade9a78af639d8db609c8276198a00a843a4e22e1857210f92b9068c34201680321a28276363815239d93ee29d8c5229a906e3fea4960a985c9054c306182405ba0b81525a7805a504868a881a10e537838256f41535a4803239d93eea0b8152246893e59d972e5924153016a82e84395be88194de190912a5a194125a4868a9258fea0688f2e3ce95f61b9855672b867a1768152132840e0cfa84a560405b50480320d98e764fba82e5a482465a18a3a0908236089805a598a3765478fea5928f9e03b972e59da56a3e29581016e21a5a482465a18abe0908236089964a8a1a11e59d8fea3fb8f9e2f69ad28bb9582363805a824436750480321a28e7a5a7a82e0d995be0dd827e5378383190953657d437709196865a48d8e22e88666d88c3687f96490d9c2465a1a82e5a4827209d8662363a1b222e9b6259242a709c899a0918ada6eda1b6295913a9399ee219682a6025a4910d0c3061b8432f03b84be25ca0c25ca42df654906263742d383e843509dc66209d42b36e29d761669dad0abe43e172427f03a86f604641f707d827e7c98592702427f17085966f041f774b9b7a1669ca9079cd227f1414b01f93d504ec32e501412f2738bd24af9361047e4464d740e32bd97d21c5811d01ccfb61c5807100ccdfa07d8652038812e00c8de237d8dda6a990a204e82ae079814a39e8d66300835608341e70ab803237e8de204e90a2194800203884966a98dda37d81f62f987c20d5821607f81e6026827d052e17a04e9aa6434814a28942af00c8dfa378813a6a9812e1948bea3018e7a85e90d20528e2d07dcdfa00c8df607d82d63789aa507dc0e209781f6194812e000a11a2d182de43782ae0a280ea125876e106820a23f8d663b49ae2378a46e1f042af19480e20978b460b790de000876e07f425f090976507dcada4508a56411a595038cde237e80e1064cb5e21e8c668178005038c03207da17a2bd812e0388be644d8a26064865200c814b00090a21258c4243140e300c9aa6334a43e07d8e7600c80e219480020b582429fb814907dccd21948e7a3018c023598dda00ca43e06482429fb90a204e95a20e0a75207d825d064c0326a940e300c868a56880e2077874248886e247d921a38485de334414b9d5878904bc12e334812e0ab8b76194800212582262de814a9478bfa144414b2c88d662fc8bf6083820a712817e822412f0ab812e08d82422dda43e00c8dfa568813a428865200084960b58df63768bfe2fb8bfa846836639e803610687ee08281fe5dd8e6239788fe8eda87e3b4959a7be9ed25fe8d1a052412f0ab82422dda43e00c8dfa56880e2077813a428865200084960b58b7a37d8dda2ff8bee2fea7524559eee52782b204b841a11481921f985250abcb7600c8dfa6a9421f8089291017d30e00e929100cc652021800200c8e7637e8dda37d8af637882ae087a2f228d848612583420b484a68c783762c38cd206a820e8ec8806017882214485aa20d434300084960b4a31e0dd83410b4c0862bd821a0b482d68048ab69978889129c0a21ff88de1f144871948df600c82ae37e8de2159a0da361a31e0dd87ba1c4800212584ee0d043c757b96927a3967d087c21e7e48612804a7bd0abcdf637e865200c8dda39b8e5e0ab8376378a31e000846283583410ddc2aa09c9f910d0ccd21d382090abc0860008af683682d643184621fb888a835836613a951a019834109ecade31d4147195864e187410b2d182dd00cc5f61948e7a3788df63768dfa3018d66300810a8c780322ce841e159856e1c6802a32b9f75042c6521298086089821a83682d609e841a042a43e437836609084860dd8a928a0977209789ce0c68325042c146712810a05f820909ec7ea22290c500cc55a))) (q (q (ReplayFast.packedGroup 6 0x6697625d7a0fd096c03a0bf83c508cd39e00e9575077c1be07740b30d28ade2b68dce0878146392863239a8eb204e92924a6822a02c421f087803a1c889320f1930d087ceb2087407f6cc803a01f86be4e8422b909927d080caf6141a35283fa1ee2a8a4369ef41df0b58e369c48ca285a41533ea93a104cc722174803a0c59285046cc1a76540e728489a22b540b721788ea49540b328e8ac61a28b0268790024b18f669a3402f399a085004c02e004405b355a7dd00bc03a00c802e0168e7a19280e602d94762af811a881a10e4dd80b2925a11e246942e5cb945902cc03a4f3868a02c411b00ea54a51d40b70398a6200e8d9204680b605481de41b8131077cffa3f0a49695f899618b875e413413300ea2b604c4153364803a1a281523fb905e8ad93524f7415328e831a8dda27902dcd92298815207780ee1cb80b6a178bda23f8fee92541df28e8ace36489aa0778fee2f6905e95fa2b621441df847a37650641532b7a2022ab865200088aa09e88fe1d791d6925411b2b38d92039803a054906e41a90723f0903a3d9811a5098a3e54e89b2174875e12a8279046c03a046a10e4f1411b36d803a1a2811a465a20603b89ce955872e14ea84212fa85e1ad943e23f8e723148d39046c03a150a7f21ae93e9039c9aa298803a08982360398d922b3811a054906e3f091c650993ea0f493c609d86628b28c968099ff656981631c38cad054e2b64fa411b00e8a3aa30a8be0c68bda84a8fee419a4968dda6aa24680024f8917e3be93dd039c03a1a29476039942e0468662054a545046c03a51d868a4f3831a467972e054945a199891a4dda49602cd0023d980b1039d4762af8db68478fee4008bda3d9a2ee363827604693ce4dd80b313ea841016c03a00b89aa298803239d805a02c82260b5823609081de17e80e651d942e547944625d949e8a090f24378a9e2a482021bda7b245540e71a28d922b380e628ea2ee7d28bda50c81623fb842a8eb945d039cd921a280e5077c03a1a281de09d8d8e0c69476039d42628f9f4a51e40b300e80e602c85f9077c03a077831a51e41df00e81a242d831a4f141a30c69475039c03a84380fe05880e651d942e4f3944628e8abe1b48daa249a34a4fc416351e948250c86fa51240ff2b7a2022aba761039cace364803a1a290b614d93c64ed906e3e08ffa4eea3ae10a93bd016ce7600e802e00c805a02c900a17e40b300e831a843947651e90b64f1405b39d803a00b82264be85fa0c6947651e93ea1b1956900bc03a016864a39e803200b80b244a94622b180e603f8d8e37a8152508a3aa3fb905e85993e503fc03200e912a51880e609d827e4f0936a14e816203fa3a5058c03a4008f6605840ff00e80fe058e7f21ae93e503fc9e2279803a3d68f2e7fe93e5039c93e24694225cb944d02cc05a4648e7a2bd8a62266a43e0918ada3d5842e411810900bc03a00b405b00e805a00bd46a51da43e0918ada37a802e95240730008495016c05a39d807219880b101cd19290f824637a9ce601c40b386d9191016ce7600c912a00e946e38394622b1868a19493e64be9422291805a19986624da93c20f086ea41d939e0ae8912249a8ce08c9435016c03a29893e6846805a1c593c244f9ce6545405b000827603fa10d004c032298805a039912a19480020048e7602c968a50195ea59595b209d8662843a11a03fd9724378496106825902ce6561a28d922b38e3202c940a57b81627f4866256d40b341b8ffa03fa4960b382ca23f90f2083401319480020398a62016803239e93ee0778d922b3801237aa11a0978b4605881a202c815303ba18686ca21a05440b302c95de3fb9b622f695e2882a2ed068da1ea2f822644ba1869bf41632b38d921a2940a57b8e127f495b609ca10e86c82263ee9641004c05a4fb81de2b38d921948a62039803209d827e0688ace364868a00480ee5cb80b62f6a12a3fb9066925a3569d040b78bba57e089875e98840132b38d92000868a02c8fee417a35600493d502cca3a847a4968dd96363be8685004cace36481aa38c8a6a8d58a7231495de43f90fa52d95e224fa11e2f18efa3fa8fee3fc9ade5798f9e2f68f86001a1ca88ea2ee3a980b602c816208a8011077c0e644a805a00c868a59f940657a8ac638481de58fa11e3fa8fee3ce905e38c8d8e09d95b29c385c508ccade08ca201077c05a039912a57a8e1259f8ac650180321a280ee5cba00a59a95b29c3891a7f485c63638f3a09f905a534832ea1a41530a3a34630da09103fd06e3f0905a8508d928bba57e089a10e880900a91680fe866964e6d8966503fd5aa6d895ad039c0e6502805a05480fe00c81de0aa967e0a995b6091899a2bd8a6257b9fd22b485d210ba40e2d1a18d0aac05a039815203f8e7600c81de37a925636d8af65028a621a2899226a8ace938843e0aa82728028b8657b82c68ad905a41ba2963f088421df8eee1749ffe54e861659080f68788f2a60842ab01680e60548ace) (ReplayFast.packedGroup 6 0x7cc432f0009a450b7c00264742db0009af50b5c00266642d300098c10adc00265142b30009f290abc0026c642ab1ab869658b427f000902e5a3404f000804e15d427b215a64109ac11e1938656a26411f53894c2047426309a803d097c00239f425b000a2cd08cc0020fc422330b8c91087c0028e29e6e0e79cd9080c0026f241f7000a8a1079c30a0c5864a4c441df00086a63649fa1066c002066a001013c00239f8c2e2df8c922b79586163974639d804d066c002160846611c99dd039ca16039419357ba6c257841739bc93f9008c00239d8fb605c94125a7969292f95be57d82628738daa0b1907e420a82e2f68f3600885561ba96861788a3a2afa2b905cce7605c962e575947682a970905cc00239d87163ed830a02ea54a4fc93ce2988022a13863e858946a61a98667ca9ce69f282e27e4a0da26b8dde7ab8ade982416f0008575054c0023154147000847504cc0020b6402f019802d04bc3ca63e9c1904ac4fe0b7412724e8936495411b04580fd043c4c20bb87324e640ff01482b5038c12a0b440b305f808a5c5a73501fc25211b806e88b40731398461017de6a6e19e75013c432977934683840430b6a7760b9403b13aa43500ccb262cc8c0d00bca529f5401f2b9a6662118a79004c6269d4400f05b800a05c400739b8d01000c0121948cd2000801e00c807239e834a36d803a9c18efa1a186ce29489d21e18006880a76a44c805e4498dea013836a9c281fd001c0121948072334801e00ea7060008efa1a186ce39e8db600c800619780b265c89ca0da973e4424007004865201c8cd2007803a9c180023be86861b3823e2668ade39e8db62bd834a00c800603091f289788564ae8f8e431867e32e8e621de959a7a2804234b8d1a7ef400700e80121948072334801e9c180023be86861b38a52274899a2198e7a36d8af60d281aa00c81fe0ce8712566a45e3e3802e02886fe7a280063a7a06a01087c634b8b2e822a0be046800d010c1e67ee403b01c8e7a36d8af6004834a334801e00c80422668ada294803a03ca03689581fe0438b46863910a04990c64348e5e1ea87b2896a301010c21e1b3403b004803a01c834a04c8c5239e8db62bd86523348002007803203880fe9478dea08f824e12583fe1028042024876a2ee807d03fc67e1de80b21c4959a8369fca73d85967bd40e32b6801e00c80fd01cc0121948cd2000801e00ca23201c805a35a972223f86ce2b680e203fe31e93b8d9e37aa3d9038c01219480320008cd20078e7601c805a35a88fe1b38a5226697228e8a50688c80e28dba37e41e8fb61c5a0da98090c661d97a21659835038c01219480320008cd20078e7601c805a35a88fe1b3823e2b6899a65c8dea366840a010a58647c80e21fb403b92f803a02e40df58f822e4bf40bba149475017c05e9e640b3294a78d029caf2945407f442841a0e5404310283fe024a2b2010807e8bfa4e210d407f3668d9e4428422289405f088a18d007c01e0048032334812e01f8226017823e093a30a3e2820a0298e7a330886290ea3b60259b6652c8dde3e340a70048cd201f8226017824e007823e3e2899a19480022bd8db629481be442841a125407f00480a637a801e00c80b239e834a194807e0008ada3669146a24804d02cc0a6379801237a801e00c8e7633480fe04b865200080b223f897a1b38ada3f984961d29b6502cc20a35a9c126d940a7004a31e01f86ce0048cd2194800200c88fe35a805a125407f19480020d286ce23f8752087405f3a18e8d007c01e004812e3348032017866a3778dfe1948002125807e08982d602980b23828606a38820239e8d6a25a88fe25ea3f639281fe024904902cc88a52c8fe211e8356431a3be30f820a10d880e8dba2fd029c19a02185f252c81de3f8407f0048032007805e37f866a04b807e02c80ba02185ea02980de8e183ce75440df765839e7a140bb0fa83ce0e782b102ccb3e0eb407f00486520008032007805e37f866a04b825e01f871a39b85ea39d84d60fd81f60d283b63469d2101fc032004801e0178dfe097a05604b807e02180a60e19cf1029c012194a5562cf800212580de1c28e7602c407f13583f613484b60ed873208c9d260969399017c65204b9b6633481aa0008496679a8e202980ba09e81461958e6a3a1805e4b2931616c8afa01f40bb7dc80ba4148a52096a3ca59f40bb4698e69029c0026d9803a19384fe029401f004812e33481aa00c8dea6d9801e00e864e13f85320008496a3880a7029851a05440a77949e566469a4279680ba305a0f62d2819210d9e4e792880e46d401f0048d8e007805e4b2931649f8ac6194807f1a2800212592ee10386ee38482c69b1401f0048dea04b8032195827e502865200083c601f8de6375899a6d9a46e12590ae029838e0f78b2e186a08a007a5f109fc12e1958d8e334868a92e82fe2b1865200093d68d5906e3fea67223f883e082834a1db8d6a3418495096cd92096931509ed1a6191425f)) (q (ReplayFast.packedGroup 6 0x288016027809a546a00619140a3072825e04881324378cd2989814500cc4fa072813257080b608380a213480de57080b602884d208381ca04c825e04880e2437a0a6123814630b98ca096a20e2ac80325b5a77a04740e357080b602884d208388fe13e81ca04c822604890de04a94de53592a65348d9232aa671037c97a25d896a09781228fd8d660ee90de03740a357080b60728132005802a02680a205fa00609780e213241ff0288016072809e009951a17740a30058132072809a028809e00a862207f80b65f397d23eda00636d8f8e09441ff072809e18884fa026802a005a30a566a00618886466529e4675f83b242ea68104bcf8a334411f04b811e15d412f04b826a15d412fa29812e12741cb07f81c915bcf0613981cb07280b5155cb920eaa33d14fca0e409a7e5079d25607993ed129c3161c843771f6843d087c21e0dd84a5119c0b63ca853e0c18649116c6769f64387119833a1f483850b8c36e0e387d210f40bb02e82fa0b893490bcc83216680d50b8c30a02e42bb4a1830a4c042a725e80d502dc0b60a08cd102dccd20ae82a617a80b646591ea949925d02dccd20ae80b617a845a0c291a10aec2a602d85ea0b88ac6187856e16f917a45f82f215586ba3dd82ba09645bf02d830a0b8456f02d861e39d82e2080921628e830a17a919a45f8ef2462441307da8c10e0c14697a825d0b8ce7602d91960a991ea17a82f247ea2e638482c67f48c122ae8f2a0b8866615b40d303480d50a9c2a602d85ea4658cd21a9a10e198822609192161b7925e0e0870e13e438302d82a6334a00a843824617a86a6465822648586de4978e7649582361988a620bc90ea0e08276104809208c8cae89ea2ca31480d616f887d104cc96569438337883810a9c0b60c282a602d841217a42a702d85ea334830a84382a60899216a2f917d104c68246840b747d85ea186841202d921a04c862a33444131b891f6186921e1b685ea4868ac636d86162b7918233482721988632806a8669ca895647389a233a84121dd463348690a604c862b091a86d186ce761b646171b6861a39d8615186ccd218a861a84391e118ad21a0898cd2091862a4ce921518bcada0b945eb17a9221189c7ae035461f1a386a6480461b17586e1185ca7627c9659184c4f609743a37d783a2769460b35a946611846070968a8e2a98a9a2ac81465b2825d17fca5a72c45fb03b80d517dca3a41044cf133a87a3449df9173ca7e0b9455320c80d503dc0f60354447213838b8a480d50d3c34265b866e0d3416396d8145050cd0e39e40d703581620c2814250b41731c584f9058d64a0e280d64fe81720c18e76482964e44a8162383963e918844658d855256aa10e08985ce9e145533648ac6866870236a8e2a41f954e21ba881111cade09689769ba438b4fe80d60c18172482838a44a95aa58f84468438fee0898bdaa3096490e2d64a03593fa0e295dd111d646035963e92590c2429a6fe058a2850e2cac60c1920a44a963e3649fd1058c24204c4143035830a11140d758096be590942617d96421a494260b186c203596c20be9326298912a5ad8ace3649fd23dd95c6154866294e9ff6050a11a05840d750996429b6964217e922e1b1a0aa57186620358a8e0e296bd17ed6420c0942517dc30248b438b0b9813286d8aba089838a5ad40d7035a009111c446461831a50944475098446508912a17d444704c84464f645f70c592810ddc21e0dd83ce12a45f3106825d037d4d653794ca53494b6037892668745eb9529259178c3fe13a825d177e0da04c417305c9641037c0de58f95de592a8be59045db57a869a5a145d33568145171d4ae529830a4d645b37a199221f69e7d01fc21601f45af2a28ab20b945ab090823606294aa96b90dd0a1c286839405f2c8a7e9000c002017459b00096ad010c00201042eb00082e9124c00212442130008211147c002147448b0008489035c00203545930009755163c002958458300095d115ec002286449f000849d15dc0021e045730008e2115bc00245c4567000a699158c0025c9455f0008ef5156c0025c142e300082e114ec0025be4533000a809149c00268d43e300083e1053c00205341b300081b1126c002126451b0008c61144c0024de45070009719140c002858444f000844d04fc00204f44ff000a859120c00212044fb0008729135c0026a844d30009101132c00280f44bf00099f912ac00270744a70009d8d125c0027e844870009f8911ec0027e344770009a9511bc0026a644670009f2d114c0027e0443f0009e6510cc0026cf442f0009f9d10ac0027e944230009aa9103c0026d043f70009ce10fcc00267443eb0009cd10f7c00273343d300098e10f2c0027ba43c7000980d0f0c00260443b70009f850ebc0026f942e700082e50e7c00265643970009f990e3c00279b43870009f350e0c00279e43770009d4d0dbc00279a436b0009a9d0d9c00262843570009cd50d0c002658433f0009b0d0cec002) (ReplayFast.packedGroup 6 0x9dca466d8876236387f22f08275040c1be28d81020f442fb07983b20be40bf02f831a1bc44fb24d84139258fee2f68411052c14a4bb448339d81e511ec2fe4f542a70a981e50acca623e6419333781e502fc1924f582b24eba00a06493d60ac93ae0b893e60a880be15a82324f7a8c654741930a8830a06441d305f81c9064c13209082260b882a257a847a12084fa578819254790de0748376152834913ec132089847a0b895ea15982a22b7825a08c84fa152c8fe93095f513ed52608188a231f81821d781e6579891a152419304c82260a895f693088fe064817a0814483179803111ec2e257a82a202f856a08c951e57842b30ac847a4fc42b31a982b111ec30a0a842b30ac847a0b8814911ec31a0a842b318f82a20ac830a4fc42b305282a217584820c284fa0ac9cde3ed82a239d81e616b81325b5822633ca4c224693e10acc2b237a8d9211e44fb0a8830a17587161c48e760a8831a0798132089a4c224f891a24c856a4f885624f744830a8830a4f942fb11c862612042a34fa82a20c095ed0a8c01257b85ca0be92f619980ea0a881ca13e826e05d8711172d5ee05285bf1978a6203aa28d0bec2fa0c593e9158c5620618205166c99a02c447f0d78626035434b035a54e11f40fb06f80f9079c1e60d2459318988ed06ac1aaa23410306a810115fc1aa260457706aa7e114ec1aa14e40fb06a80f9115c1aa261419706a8195083c1aa115419f06a819d02dc20e02d420b08280b5109c42602d441710580b50a9c2a602d40f303c80b515ac5fa02d456325780b5156c96a02d41fb07e80b5036c0da02d418706180b5030c0c202d417f05f80b5060c18202d40bf02f80b505ec17a02d417705d80b50ccca9a0cc41d72e081d501fca8a01f454b2af85f509ecade09e450f2b0850d040c7ca040453b1f2898912bc7ca1e344a71f28799123c7ca1e440d720e80d5120c82a035447f20b80d511cc962035446b20280d5119c80e035445b1dc80d5109c972035441725980d50f8c80203543d31fe80d50eec7f603543b330080d503cc0f203543a32f980d50e3c81a035438720580d5033c0ce03543771ed80d50dcc7b2035435f29680d5099cdaa099434337183710cdc56215643271aa80310b8d12a02d42bb518940a1a98f8239d94790a7cc0a03540eb03a80b5076c90e97241c707198a606e98c5071c1c6076999d06bdb4a6ab81ae65b420708180b500dc46200d81c90a3dd1216e9fd90a2c3a274440c720c80d60a2828e03199290a3c7d21f799250a2c8320a280d507fc28e07f857e693428f11b83ea11a843d047c11e64d428b7aa992e1f59e9904ec13a8f2933e0be967d032c0ca08c4287246890a596427f107825d09ada567ae887a7a64253301a2b1088d9e266184c666f41ff11c847e71e41f34c39e8e57b41a3923830206841eb298910e97e90f5074ca5e035418f2908285052c33605241730b887420e1416388b80d504ac6ba1b99361047debe1f69ea103bc4e24fd40e315988a1031de961f69ea902cca528379109027c34210c81c606b836901fcaa22a58ab2322405f96a804f12982b900cc146097827e323805e0138d620bc860600c405f013820e30b8d5e5ae404f02d805e07a804e02d405f0b7836611a83d1016c2de0dd838d013c1d20cb4033081860a2e0822100bc1c607682d5004c07e04c8032019804e04f802e0048e7a2bd8db606f83329a1851e132802208588063814013016803204c804e004807e089809e87c897a08280a213e805d016c04e004825e01f803204c805a027a1f2300897a0828d6a81184e66d9409f00c8012134808a058404f004825e04c803201980be08d8036058804d017c326535404f00c801202f851e03b807e39e8db6008909e01798ca05140230518b7e0e04013097807e04c803201980b602782360a2829a07380220138e7a2bd83320b9825a2a0a752004a86614c81f21d5845a119859e71f404f008803201f809e02d845a01385d2427404f00c8132019825e08d81ce0a6824601f8c9637881466d9804e0248cae164803d008c03204c807e027823609180b63758db636f8db239e856a17281720088fb61c5860e1bc8d928cb409f04c806604f802e027835e375816d01fc0321228132019825e19a813e36f802e0f8809e031807e00d8122085821aa19a42a8fd84ee1d1409f15280872a685cd01fc48a04f8132019820a031880220984d201f84ae010403300c81ca04c825e04880e2061818e4378cd100cc03207285ae04c809e08d82420a7828e09781228fd803603884ee13d92b602d97ce116808602ca00a36d8fb502cce7218d8fb5021e3f6105808602c40e3072825e1098539027ccd208381ca16b825e027a0d65b58146037cd6239e40bb02ea4bd00cc03207280a3097809f2e6848100cc14609780320728132028824e037825a2ac809d037e5d29dea5fe05b40a309781ca048803204c81fe44290de0108a8a027e0d6026d6d639e403300c81ca0978122)))) (q (q (q (ReplayFast.packedGroup 6 0x58ade15988a20b480e60e389460ba4153005815109fcb7209f42eb00583420ba83390d0c0160d09cba16e8de27d9434300582eb3788571079c58207942d317481e5001cd0e00142cb10b81e50aecd0e15d42a3343a4650a6c2ba07942933438455049cd0e049425309481e5008cd0e008407f343807d0a2cd0e0e0427f343854d098cd0e110423b34397c908ccd0e11242173438c8d081cd0e1ac41ff343843907acd0e71c41c7343a27506ccd0e82041ab34398c9061cd0e979417f343a431037cd0e97440cf343993d028cd62079409b33681e5023cc06079401709780160238012026829e11c409b034851d023cade10a84fe163a041010c0ce08c40172b7860610a80e605f853a21388ae3208c72010825a08c8132005808e0a68615023c0422b7860610a80e605f853a21388ae08c825a2a9858e31c8c82037801614e8af243681e9010c0e602686062b7842a05f853a21388ae31c8c822bc813201981aa1ef808e48f8f8e010409b16b80e605f818617980a20264187039861e06c417f181842a31f84fd042c69e06840e71818012042817e00480e611a840105fc25a2a68aa616b8ade124412f0e7848503bc6ee1b092c9039c012039814603b80dd042c0c214740ef042812e051825e2fa899e1268b7248f8af603b8dfa37d83fa06f851d04bcade042825a2a98a9a2ac8491042c1462dc8d5a153825d038cade038410706681fe1f484d5040e84e1a69411000c0026d983fe13240e700480b6067851d02ccbc60a2406b83b85f6027402b10a802a02580b201a86363f840b310a809600a863217f817e02c8af661594b20248dea39e85821e785f25b140b310a809618c827e04280e610a827e05f810218c85fe06f80b1040c63248f40b304b802a10a817e18c85fe0e680b20408a360dc84a60b8810504bc09600a810a6d9817e10a863217f839a09f8a2e28c808e2ef812e28986020978342145412f0a48669042c42a05f863200a81862cc837a097839a17f812e024810a987418710a863200a839a17f817e09f923e061809228983922688a3617c9025061ca2e2848bba02c417f10a809600a83623f8410b51c8216042412f269947209740b328d81020f4a5321e581869ce4097025842a18c827e02c899a26884a618240b300a842a18c809604b817e0718de25c5827e48f825e1068206129a31e02c81c1081c42a18c809604b827e00a817e0e883b21168e7a0a8837d071c42a18c802a025812e05f827e48f825e10685fe0e6838e8ec899a0718a26081847a06f8262204420737e9771071cb321608ce105fc27e097841a17f839a10a8bae1398a2607080920e3a3b200f810608e8d9a275412f025842a18c85fe00a827e77f879e1e5899a0e8812e48f8a263668dfa0e697120ee85f214f412f025842a18c879e77f802a5c58dda378a31e17c859a070409701a806e051863e356862100ac206025850a10a812e18c851600483fe100848a01a81ce757802a071412f10a863208180961428516106812e05f814604c806e442a58a8ec84a60b4410b757810904bc12e10a838e05380be0a784c904bc146081809602f850a106851610a863204b84ae8ec84a618b8c7e01b8a2a2ea81e6338a55639c89464e2834e3ed989e7a0412f0818096145850a1068ada0ba82e608084d200a82ca022812d18bc4ae129a1da0058195025c20602582a309f863e10a863201aa3b2129879e0a880e60e18c7e0a8806a18c923e39e83322bd8e62227409718f806a2b685f209f802a00f8096023842a18c862e2a68ae118fc25e10a84ee070420710a820618dc06a0d8c25e13981c1081c42a18c9d5e09784e60d8810a02481c307082050d8c42a18c9d5e17c80120d8910a43781c50dfd0da0df46332e08b7a0a8462b097847315b8461119c59e16e9b3910ac14610a846611c88962e08381119c4662258d621154623955809917ad2920c0930d11ac56e097446710a8416119846a17a825d11ac42a11a8466118c402004442f12b8c7a05142cb2ab82ca1b2401b006846110ac1462e088961e582ea12b401b12384ae006a669071c1c604c400310b800234d8d2610a461f02f861b1a680b908fc376134402b00a823e042412f04b81c9185d23e0cc419f03080b504bc12e067460f11c81e5182c3a228943bb38183ba28d440b0e680110adc2b610280110add8de0ad8de216e9955114c0560d4439f0e787da11445fb019833114bc52e150869a56045f719c998910bc0020e58d2210b41270798126248875917ae3f607245e735588e214e44278c08a350d9cfb61c5847611488720ed42d310980b506ec36606e82d1177d89206e98b9071c06e01041af07181ad173c92e2509659172c0f202d456315aa009156c67202f43770dd81be03544cb1a3869a537447b06f81050a5c21a0a584c90c5c55a07942a331a8d6a07940bf0a880be0c58479152c3b2079447b11e80bd0accace89b40ef43680ed02fc0be0a8414b08980ae0ac40bf02f8149) (ReplayFast.packedGroup 6 0x641e71488019076c9fe00641d73fd8019071c0168b741bf07a801906ecef200641b3006801606c41b7005a58906ac01606a8019061c01a005818505fc17e00640df00580de00641af9408019067c01a005a411064e11e00640cf033801905dcd220064173150801905bcd12006416b3148019057c0168338019056c0164cc41570059651054c01650e414b00593fd050c01650f413700595c904bc016596412b24a8019042cd36006410734a801903ecd1e00640ef24c8019039c93a00640cb2528019028cbc6006409b24f8019023c016598408b0059301010cca6006403f34f801900dc52a006402f050801900acd4200640270059445007c0160068216051401b009801a0c4801e00682f6009401f00d801b00f801a009831a00f801a009801e363a43e0c094623649475007c01600f801a0098482007866200a947650f947a1a98ad2852906e3f0802e094851a4db402f005848251e9476383943e006802656593a20579452080808a54e946100ac03e00b8019007c48200680260c0801651d943e51e845e4f1401b005802600a9122596911e5028aee12096925a58ad2383801a81695b654b8daa41f9082421908a2f6905e3e8820259f89920238e2a36485360078c5a54e886e1d9886a0108fd259b82c20af815a97688ce27789ba099858a212408f00584825a5969254b907e417820259f8bda5968ad21d7801f364853626f85a21629e61006c01609c866236f801a2b6824622c824a2cf8cd5006c01600a84825a59692383965a2b4940a009967e26480be0b1a63e006957a023808a59b815a64c801e3b289f5023c01602f967e5a4965a00985ce1d880a20b2809a59b857e02340a300981368c3409b2648ad28a881928a5884216aa10d006c01600a940a12080be98f82c659f8dbe19882725a596923838a6259680261288156827871a59b808a17387620069faa6d1986e029401b00581d6006402b0098306504820250180160268ff23e18fea8508f9e00993fe24d802a4e6848250581da87594024ec808a547814a09d408b298860e022402b00580e64ff802a5048482505809a0328fed026c01600993fe24da496080940500ac0e65048016039802a6ed940600984fa4ff402b00580264ff89362b080a200a9402326809a211902223194163918e1602f40e70c18025032d05e3838c5e1aba75902dc0162b18ac259840a3064802900fc02617a802600f830649f408f06d95b9022c2721898af2152804211f8dbe19890523e38b8500fc31a00940370c3802500bc302009c0120228012023802600f802e0c980da03c814602880d6041402f005805e0048482023802600f86a600d865e02d82a610a80ca13480be03093d200b40cb005805e00f80261a9803602d82a604c8226120813a5478f8298c829902dc016004865e120806606784d20b2836500dc01600f80261a9801202380ca019819e13482ca05c4027009803602e402704c8012009826e02e403f02f814631180b600fa4be039848299640e7384869a9d6905a41b8f3a3fe80e649f92e20b1a79d039c01699c82fe23f93fe1f38065035c01676e40cb028814502dc012022c13200d802609b403700480ea02d813208d8242028803501fc1320748176437403f00f8012023a62d00fc0ca91e801600f93fe032834500fc48201f803e04c407f0a98067172801100fc08a02d8226032807e2bc808a019801219780c22d185ae159820a6da817a00f821a05b81463638c4602e813a28f951e89a8e0e5a540cb16f801101fc07e59b940203282fe4c182e2843a06259a40cb158a4c501fc08a01f854a0d780ca035a8b61589319035c9062b0884632c9022231a24a973870650440cb211940a5a596921c1816632ca76e4218fa223587a203580b303c801101fc9021e9807e3e78fea1f3940a5a5969238392a1022c3160a9808a50296965a4a37a59b408b0a983161f38fea3e7807e500801216fa4c501fe41a46f81666c4406b04b85b21cd82b614187da7cf40430d782f900cc0165b7402f1c5812d005c0fa005809e181833600a8089005c0fa0508db601f8336181803200580e602c8cee33c80422b7813202f8566096816a2288aa6320806e18485fe032802e06b8472156806a66285dd032c06e0cd803203980ee94c81be178865e10940b30cd8606005802a6bb8e71010c0be0cd861200581c203e83360508cf236d8042122810a03280b1042c0fa033825d02cc0fa039894600580b298485c6132812a0ed40b303e80e6251803200580b103ec60607940ef083838603e40e303b8229027ce6e05040970c1831249f403337e8031022c016038402f027802e06e403305482d2025827e005844e0b480320258016039894a0aa853100cc2d201f8152025827e084803101fcaf6050403305482d22dc809601f81fe02f8016039827a00c8446251819900cc0e6065808a0428031025c25e0ba80162b7856622882d2050833602581c22e88cf207143372b7858e0cd42eb)) (q (ReplayFast.packedGroup 6 0x37a8dfa37f8dde0218059012cdea37e8dfe3778086012805b266a51e8c7824e10a805a08f404b37a80460c4806e01280624c2404b37e8046032804a3fba3aa020807a01d404b1998dea37e80460c4806e05a80b63e48062534820e075808201d875e012850e59a4083122800901dc48a154406f032808a90f8412054404737e8dea011806e04b814a024815201d842a020409390f82fe8e74083052812e0bf81f6022a4c215a821611f815501dc14a94781520bf81f6022a4c215a88fe154406f0118dde37f8dfa0218dea01b8076501967e0bf80564c2407b05181b604c4077266a51e134842a0dd406f018805607c4063364816a03ba4969308fee0898e3d015c6660044007015800609740570a38395014c06e08e404737a8052011805659fa51e016824e8c7405b0358145015c12a05a8a463ae80bd011cdea0114053364805204b809a104405328f816a1d882b238480bd012c1462e0823605f4047054a43e017403b1a680bd003cb7e05780de9dea7c21378ada09381b20b3833216681c9002c016058400702f81fe0018b5601183ce002811a05d80fa008803a108836a10a846e0c78ed63b6a0963ab8f1213184be00680ce11d88b6130800e1b0854500ec00616781fe0018b5601183ce002811a03e804a6b5842a00e404b16e800500ec1fe0018b5601183ce002811a16d858666e9a9269f9aca086831e9f48eda6af8f121c984c2151400b011800605d803a01281fa002840e00885ba6d4400b012803a001805600e804a07e804600183ce2d581fe0b5805203f81120028d0612884ea155833d015c02200480da03081fa16d858616e84666b99b2e2d18295012c1ca2f08012100856e811403b30b8bc200e805a00180fa2f0804a0bc802283b85ba68b404b30b819d00ec00603e8012036803a073800603e804a008849617083ae08685960f2404b16d858616e80227c4821a6fe403b10c802216e9b4d001c04a02c8c2e012819e011817607f80fa0019d1a6779d0200e9c2a01580626c0405703e8006011804a0288176746803a70a8c2e0679d0207f99de015835613d873e01e84b673b81ea057403b008809200e83ee15c9cb9001cc2e012819e011817607f81fa004800674283f66c299ea008845274c8ea63a084c670d83ee1699cc5001c04a07e80a230b819e01181fe01d80060fa9c266bf873e12ea0b613140070288076020804a00480c201180061cc82ee05287621349405001c08201180c61cf83de0fc84aa13c800622d84b1031c08201281fa01181fe2f080c666f895208840c7020804607f84523a98e82131801a708408307f8bc201280120ff81fa01182da6619aea1cf805601e84a212d9afa39b865e1c7407b1518f163c48e823a88afe9024077012801203080ea07e8c2e067804606f84ea01d805e1d884d204e40776bf8e6e0439ce9012c04605d8bc2012807610a832a072a2ae11840770128c2e03e98ea1f6819e740404b30b8bc2012805b0678551012c04607f8bc210a841602a805a03398f601298b6639988e63580630158b060d4404b2f0804a01899866ba80760c89afd01dc4a212d80066be40630e98e923a5a0963a88352088405b05d9d0a63c9b0a67a80560f9a661011c0fa2f0804671f842a71e805a63687da10580aa072405b01180fa71f842a71e978602c801203a80c20368b4616b85666da805e1d88139011c40a07f804603e9a52016989607e998e10a9a4e01880120c78ed682580760fb99f202085560d684a213685d61c49a4901dc32e1679a41016c1fe01180fa694842a69387da0f68416602807a01d99f28fd998d011cc2e2f0810a011819e03140470428b5607f8bc210a805a011811204140472d58bc201180fe3f8906216d858616e98ce645993a08698fd041c10a10a8116076812604141db30b8bc20f68fe262f84e610d4127045800a2f081fe2d5810a10a805a04987da00885ba64e412707f841660298be02ac0128fd8401016c5260b7805a10f80aa03f410b0088b5607f80fa2f0810a04580fe0e680a20ea83d615a849e19a835e04985ba1619d6a17b9e3d049c3c20f1836e08783e25aa410b03e810a0ab81fa0db410b03e810a16e9b29042c1fa16e9eb503ec10a03e814630b819e71e810710f85ba1679ea637a9e4903ec10a04188fe03e812607694666c99c5e69641272d487d207880fa042810669640fb1f48b5204280fa07f81e20499a5d078c1e221c80568aa412706187d223f820609988fe1f48126019426733c802d081e0d6081888a164419f2e0815d05fcb8205f819e0e242631ce9e4d058c24a10a8626058409f1898249006c09e00640030008019001c006006425b14b8019005c0160ae8019094c01a00582a1092c01a005829108ec016123423700584ad049c016049801908cc0160d240230068016008404f005804d017c016017422b00680160a24217005828600642131338019083c262006420b006801608e420708c801907fc016085801907ac206) (ReplayFast.packedGroup 5 0x59469011c01651d400b03d800900cc01600181a2105402f0918051001c006008c016068400700580560118146008802600b812a001402f009800204a80321cf874200b4033009800204a8031015c17a060813243780b9012c0168f380b9011c56616440330db8dfa098402f37e8339003c18296b400b000831a0c0830e4a4400300c800200b8af602f800a051800e4c39e8e59f8ada082400f00c81460378046080a77a157400b009800a00c80020188306017400b02f803238480020b981322b68226002800e59f869a3ee400f00980be01d8a4617681b9002c01200b800a00c804636d8af60d780660a780f210a806e0728406003807100cc002002969206882e60048ada5a1807603ca4be01f81c9000c00a00580020b3801201380b9005c146037804602140032ac8aae00b800a097800200c824a33c88fa13b96d5000c026002825e00084f614c84ea0398a8e00b8db602f822a0518b720ef84ca1788dfe0154003009825e00280e6066841e2ac802e02f96d613b84e20708532186848a05181aa000400b00b80be00296920048db60058a6229489e9005d69201180228e48229002c05a2988db60048132090800a03a833201e400b0168012199800a16f8049002c01202f800a053825a07b400b005829e002405b01680be02282fe038408b02280be01682fe4c580461868511016c02602f941249f8a4a016408b1c48012051865e0378087008855d020c02605981ad01ec0260c181a2018805d01dc0262b0819215e8fed017c0968e59405013c13243780ea074403b00981f60844033005809d009c03a023802600e8031009c03a0c28025012c14608a81862dc9f3900ec05e013815a0138076012803901dc04e08081c6054803a050813208986a636480be3849fd23ee856204d404f04c82260138246054a8be02f403b04c803a017808900ec03a08980760b8824204b815293088fe026835e15aa18208c405f0a0805d01dc14a0c1812d01bce0636d802d016c10206e405704c82e617e8629011cdde016805600e804637f8dfa04c86a6021813e8bfa1ee004865e8c08a3601d81ca18a806d01dc22623f83e2051813a0178c4621f406f02981a5011c03a0118dea015806601b81de04e406f04a805d011c03a0c68046039804b0c08141011c6a605c836d00ec08637a8dfa37f8dde011804a016967e364812e2b4863a00e8016092800a020862602b930e04f8a3608b8256063403b364812e039803a125405b))) (ReplayFast.packedGroup 4 0x8282027400301480620008056008820201b800a01c801e001400b00e8009001c18a0138011000c02202782e2002800609481320898566005803201d805a01b8002326816e003808a43787a205e8fa5000c00a04c82260b88032016806e0238fbe40e801a005805e00d807600f81e62f0806601280ea000400704c822600c800a001809e01682e201c806e0108091006c00a00b809d000cc460028026000816e006811d005c032016802a00c8036020800a01c800610a801601b80867a7402b00c80360208046001842a014806a0028076005806e026903600a80a201985be027406b0148069005dbb6005406b04c807a03784a27fc80be1c48095014c05a00c4047016807100cc04601f800a0648fee02782020268051002c00a00c825d002c012072800a03c4033051812200c8c2e06a801202a80f20348195000c06a0004017005a5a5009c26a009409f00580b9026c57a00940971408001024e87a009408f8b68025022c7e200940871d8802501fcac2009407b00595d501dc12a009407300596ed01bc0165bf40670059509018c0164d2405f1b5800100dc036000405b0c28001015c0165644053)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2450:=zu 47 0 [45,39,15] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3663:=zb 36 1 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  intro h16 h26 h70 h78 h79 h81 h82 h88 h90 h93 h96 h112 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26109 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z1038 u82 82) u88 88),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u79 79) u96 96),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1870,(zp false [20,54] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨(R u124 Z2671 124),(zp false [9,51,54] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z190,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),Z190,Z190⟩,⟨Z1194,(zp true [19,41,55] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2050,(zp false [3,18,51] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2837,(R (zp false [17,33,39] [] 0 0 (by decide)) u82 82),Z2837,Z2837⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1393,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z1393,Z1393⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 Z3098 124),(zp false [20,30,51] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1591,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R (zp false [6,17,39] [] 0 0 (by decide)) u82 82),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3521,(zp false [24,33,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 55 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1097,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),Z1097,Z1097⟩,⟨Z1890,(zp false [24,51] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,20,24] [] 0 0 (by decide)) u82 82),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z270,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z270,Z270⟩,⟨Z1221,(zp true [21,37,38] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2067,(zp false [3,24,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R Z2866 u64 64),(zp false [18,20,57] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,37,55] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1415 26),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3211,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z941,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z941,Z941⟩,⟨(R u16 Z1642 16),(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3593,(zp false [27,30,39] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1113,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u126 126),Z1113,Z1113⟩,⟨Z1965,(zp false [51,57] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2779,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u82 82) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z333,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u79 79) u96 96),Z333,Z333⟩,⟨(R u26 Z1311 26),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2097 u112 112),(zp false [3,51,57] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,27,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z565,(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),Z565,Z565⟩,⟨Z1489,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3322,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z982,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u79 79) u96 96),Z982,Z982⟩,⟨Z1772,(R (R (zp false [17,23] [40] 1 0 (by decide)) u82 82) u88 88),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3653,(zp false [29,30,33] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z173,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79),Z173,Z173⟩,⟨Z1156,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1156,Z1156⟩,⟨Z2012,(zp false [3,6,29] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2812,(R (zp false [17,27,53] [] 0 0 (by decide)) u82 82),Z2812,Z2812⟩⟩,⟨⟨Z359,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z359,Z359⟩,⟨(R u26 Z1327 26),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2197,(R (R (zp false [5,17,20] [] 0 0 (by decide)) u70 70) u82 82),Z2197,Z2197⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [11,22,26] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1575,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3433,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z999,(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),Z999,Z999⟩,⟨bk107.1.2.1.1.1,(R (zp false [17,57] [46] 0 1 (by decide)) u82 82),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2628,(zp false [9,24,53] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3713,(zp false [30,51,57] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 51 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u79 79) u96 96) u126 126),Z1044,Z1044⟩,⟨Z1877,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1877,Z1877⟩,⟨Z2681,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u82 82) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z194,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z194,Z194⟩,⟨(R Z1198 u88 88),(R (R (zp true [21,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,(zp false [3,20,54] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2841,(R (zp false [17,39,51] [] 0 0 (by decide)) u82 82),Z2841,Z2841⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1398,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1398,Z1398⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [20,39,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R (R Z1619 u79 79) u93 93) u96 96),(R (zp false [3,17] [46] 0 1 (by decide)) u82 82),(R (R (R Z1619 u79 79) u93 93) u96 96),(R (R (R Z1619 u79 79) u93 93) u96 96)⟩,⟨bk49.1.1.2.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3546,(zp false [24,39,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1101,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),Z1101,Z1101⟩,⟨bk109.1.1.2.2.1,(zp false [27,39] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2748,(R (zp false [17,20,33] [] 0 0 (by decide)) u82 82),Z2748,Z2748⟩⟩,⟨⟨Z300,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z300,Z300⟩,⟨Z1254,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1254,Z1254⟩,⟨Z2073,(zp false [3,27,51] [] 0 0 (by decide)),Z2073,Z2073⟩,⟨Z2872,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1425 26),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R Z3236 u64 64),(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z958,(R (zp true [14,19,21] [] 0 0 (by decide)) u79 79),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,54,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3606,(zp false [27,30,57] [] 0 0 (by decide)),Z3606,Z3606⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z1975,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R Z2785 u126 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u82 82),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z347 u79 79),(R (zp true [7,14,41] [] 0 0 (by decide)) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u26 Z1315 26),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u26 Z2965 26),(zp false [18,30,33] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z599,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u79 79) u112 112),Z599,Z599⟩,⟨Z1523,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1523,Z1523⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3351,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z986 u81 81),(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1779,(R (zp false [17,27] [40] 1 0 (by decide)) u82 82),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,20,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3672,(zp false [29,33,39] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z177,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),Z177,Z177⟩,⟨Z1163,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1163,Z1163⟩,⟨Z2021,(zp false [3,9,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2820,(R (zp false [17,29,33] [] 0 0 (by decide)) u82 82),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1333 26),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2203,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u82 82),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1579,(zp true [37,38,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3465,(zp false [24,27,30] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1003,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1003,Z1003⟩,⟨Z1849,(zp false [18,27] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2651,(zp false [9,27,39] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3722,(zp false [39,51,53] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1078,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1078,Z1078⟩,⟨Z1881,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1881,Z1881⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,18,30] [] 0 0 (by decide)) u82 82),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1208,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1208,Z1208⟩,⟨Z2059,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z2059,Z2059⟩,⟨Z2847,(R (zp false [17,51,54] [] 0 0 (by decide)) u82 82),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1407,(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),Z1407,Z1407⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,35,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1624 u79 79) u93 93),(zp false [3,27] [46] 0 1 (by decide)),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3564,(zp false [24,53,54] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 7 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1105,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),Z1105,Z1105⟩,⟨Z1939,(zp false [27,57] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2755,(R (zp false [17,20,54] [] 0 0 (by decide)) u82 82),Z2755,Z2755⟩⟩,⟨⟨Z315,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z315,Z315⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2081,(zp false [3,29,39] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨(R u128 Z2880 128),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u124 Z1449 124),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨(R u128 Z3241 128),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z968,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u79 79) u96 96),Z968,Z968⟩,⟨Z1742,(R (zp false [9,17] [46] 0 1 (by decide)) u82 82),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,17,24] [] 0 0 (by decide)) u82 82),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3618,(zp false [27,39,54] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1148,(zp true [19,22,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z1991 u70 70),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2796,(R (zp false [17,24,39] [] 0 0 (by decide)) u82 82),Z2796,Z2796⟩⟩,⟨⟨(R Z351 u79 79),(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R u26 Z1319 26),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [18,33,54] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [11,19,26] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1530 26),(zp true [35,37,38] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3373,(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z991,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u112 112),Z991,Z991⟩,⟨Z1784,(R (zp false [17,30] [46] 0 1 (by decide)) u82 82),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3684,(zp false [29,39,57] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z181,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z181,Z181⟩,⟨Z1185,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1185,Z1185⟩,⟨Z2032,(R (zp false [3,17,29] [] 0 0 (by decide)) u82 82),Z2032,Z2032⟩,⟨Z2827,(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1383,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),Z1383,Z1383⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u82 82),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u128 (R u124 Z3089 124) 128),(zp false [20,24,51] [] 0 0 (by decide)),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1583,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3495,(zp false [24,27,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1007,(R (R (zp true [14,28,38] [] 0 0 (by decide)) u79 79) u93 93),Z1007,Z1007⟩,⟨Z1858,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1858,Z1858⟩,⟨Z2660,(zp false [9,29,30] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3739,(zp false [51,53,54] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 54 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z1093 u81 81) u93 93),(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1886,(zp false [24,27] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,18,53] [] 0 0 (by decide)) u82 82),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zp true [35,37] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1212,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1212,Z1212⟩,⟨Z2063,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2063,Z2063⟩,⟨Z2856,(R (zp false [17,54,57] [] 0 0 (by decide)) u82 82),Z2856,Z2856⟩⟩,⟨⟨(R u26 Z479 26),(zp true [7,35,55] [] 0 0 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1411,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1411,Z1411⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3181 u64 64),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u26 Z897 26),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u16 Z1633 16),(zp false [3,51] [46] 0 1 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.1,(zp false [6,27,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3574,(zp false [27,29,39] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(zb 61 5 (by decide)),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1109,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1109,Z1109⟩,⟨Z1956,(zp false [30,51] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2770,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u82 82) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z325,(R (zp true [7,14,21] [] 0 0 (by decide)) u79 79),Z325,Z325⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2088,(zp false [3,30,54] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2916,(zp false [18,24,30] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,14,22] [] 0 0 (by decide)) u79 79),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1468,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3263,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z972,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z972,Z972⟩,⟨Z1768,(R (zp false [17,18] [46] 0 1 (by decide)) u82 82),Z1768,Z1768⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,17,33] [] 0 0 (by decide)) u82 82),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3635,(zp false [27,51,57] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z151,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),Z151,Z151⟩,⟨Z1152,(zp true [19,26,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z1995 u70 70),(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2807,(R (zp false [17,27,29] [] 0 0 (by decide)) u82 82),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1323 26),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2176,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [18,54,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(zp true [35,38,55] [] 0 0 (by decide)),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3384,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z995,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u79 79) u96 96),Z995,Z995⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [17,51] [46] 0 1 (by decide)) u82 82),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3707,(zp false [30,39,51] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z186,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z186,Z186⟩,⟨Z1189,(zp true [19,35,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2046,(R (zp false [3,17,54] [] 0 0 (by decide)) u82 82),Z2046,Z2046⟩,⟨Z2833,(R (zp false [17,30,51] [] 0 0 (by decide)) u82 82),Z2833,Z2833⟩⟩,⟨⟨Z372,(zp true [7,26,62] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1389,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u93 93) u96 96),Z1389,Z1389⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 Z3094 124),(zp false [20,27,51] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z750,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z750,Z750⟩,⟨Z1587,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,17,27] [] 0 0 (by decide)) u82 82),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3505,(zp false [24,30,39] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1024,(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u93 93) u126 126),Z1024,Z1024⟩,⟨Z1863,(zp false [20,30] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨Z2666,(zp false [9,30,57] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 48 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z1040 u88 88),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u79 79) u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1873,(zp false [20,57] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u124 Z2672 124),(zp false [9,53,54] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z191,(R (R (zp true [28,47] [16] 0 0 (by decide)) u93 93) u112 112),Z191,Z191⟩,⟨(R Z1195 u88 88),(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2051,Z2051⟩,⟨Z2838,(R (zp false [17,33,51] [] 0 0 (by decide)) u82 82),Z2838,Z2838⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1394,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1394,Z1394⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 Z3102 124),(zp false [20,30,54] [] 0 0 (by decide)),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1592,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1592,Z1592⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,17,53] [] 0 0 (by decide)) u82 82),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3524,(zp false [24,33,54] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 56 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1098,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u126 126),Z1098,Z1098⟩,⟨bk45.1.1.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2734,(R (zp false [17,20,27] [] 0 0 (by decide)) u82 82),Z2734,Z2734⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1222,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1222,Z1222⟩,⟨Z2068,(zp false [3,27,29] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R u128 Z2868 128),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,37,62] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1416 26),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3232 u64 64),(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z944,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z944,Z944⟩,⟨(R Z1647 u64 64),(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [6,30,33] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3594,(zp false [27,30,51] [] 0 0 (by decide)),Z3594,Z3594⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 62 3 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1114,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1114,Z1114⟩,⟨Z1966,(zp false [51,57] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨(R Z2781 u126 126),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u82 82) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z336,(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),Z336,Z336⟩,⟨(R u26 Z1312 26),(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2099 u112 112),(R (R (zp false [5,6,17] [] 0 0 (by decide)) u70 70) u82 82),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z589,(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),Z589,Z589⟩,⟨Z1490,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1490,Z1490⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3325,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z983 u81 81),(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1774,(R (R (zp false [17,23] [46] 0 1 (by decide)) u82 82) u88 88),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(zp false [9,18,27] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3654,(zp false [29,30,39] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z174,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),Z174,Z174⟩,⟨Z1157,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1157,Z1157⟩,⟨Z2017,(zp false [3,6,30] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2816,(R (zp false [17,27,54] [] 0 0 (by decide)) u82 82),Z2816,Z2816⟩⟩,⟨⟨Z360,(zp true [7,22,26] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R u26 Z1328 26),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2200,(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u82 82) u88 88),Z2200,Z2200⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1576,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1576,Z1576⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,33,54] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3460,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1000,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),Z1000,Z1000⟩,⟨Z1833,(zp false [18,20] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2647,(zp false [9,24,57] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3715,(zp false [30,53,54] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1065,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u79 79) u96 96),Z1065,Z1065⟩,⟨Z1878,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1878,Z1878⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,18,24] [] 0 0 (by decide)) u82 82),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1199 u88 88),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),Z2055,Z2055⟩,⟨Z2843,(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1399,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z1399,Z1399⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,51,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R (R Z1621 u79 79) u93 93) u96 96),(zp false [3,18] [46] 0 1 (by decide)),(R (R (R Z1621 u79 79) u93 93) u96 96),(R (R (R Z1621 u79 79) u93 93) u96 96)⟩,⟨bk49.1.1.1.2.2.2,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.2.2,bk49.1.1.1.2.2.2⟩,⟨Z3547,(zp false [24,51,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1102,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1102,Z1102⟩,⟨bk109.1.1.2.1.2,(zp false [27,51] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2749,(R (zp false [17,20,39] [] 0 0 (by decide)) u82 82),Z2749,Z2749⟩⟩,⟨⟨Z308,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z308,Z308⟩,⟨(R u26 Z1255 26),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2076,(zp false [3,27,57] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u128 Z2874 128),(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z512,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z512,Z512⟩,⟨(R u26 Z1427 26),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3237,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z959,(R (zp true [14,19,22] [] 0 0 (by decide)) u79 79),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,17,18] [] 0 0 (by decide)) u82 82),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3613,(zp false [27,33,51] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),(zp true [19,22,38] [] 0 0 (by decide)),(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z1981,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z1981,Z1981⟩,⟨(R Z2786 u126 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z348 u79 79),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u79 79) u112 112),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u26 Z1316 26),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u26 Z2966 26),(zp false [18,30,51] [] 0 0 (by decide)),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z605,(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),Z605,Z605⟩,⟨(R u26 Z1524 26),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3352,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u93 93),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1780,(R (zp false [17,27] [46] 0 1 (by decide)) u82 82),Z1780,Z1780⟩,⟨bk49.2.1.1.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,⟨Z3675,(zp false [29,33,51] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z178,(R (R (zp true [14,61] [32] 0 1 (by decide)) u79 79) u126 126),Z178,Z178⟩,⟨Z1164,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1164,Z1164⟩,⟨Z2022,(R (zp false [3,17,18] [] 0 0 (by decide)) u82 82),Z2022,Z2022⟩,⟨Z2821,(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),Z2821,Z2821⟩⟩,⟨⟨Z365,(zp true [7,22,55] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1360,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1360,Z1360⟩,⟨Z2204,(R (R (zp false [5,17,30] [] 0 0 (by decide)) u70 70) u82 82),Z2204,Z2204⟩,⟨(R u128 (R u124 Z3079 124) 128),(zp false [20,24,27] [] 0 0 (by decide)),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1580,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3488,(zp false [24,27,39] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1004,(R (R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93) u96 96),Z1004,Z1004⟩,⟨Z1850,(zp false [18,51] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2653 u60 60),(zp false [9,27,53] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3733,(zp false [39,51,54] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1882,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,18,33] [] 0 0 (by decide)) u82 82),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1209,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1209,Z1209⟩,⟨Z2060,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z2060,Z2060⟩,⟨Z2850,(R (zp false [17,51,57] [] 0 0 (by decide)) u82 82),Z2850,Z2850⟩⟩,⟨⟨Z459,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨Z1408,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1408,Z1408⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1627,(zp false [3,39] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3566,(zp false [24,53,57] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 61 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1106,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1106,Z1106⟩,⟨Z1943,(zp false [29,30] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2757,(R (zp false [17,20,57] [] 0 0 (by decide)) u82 82),Z2757,Z2757⟩⟩,⟨⟨Z320,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z320,Z320⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2082,(zp false [3,29,51] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u128 Z2883 128),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u124 Z1459 124),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u128 Z3242 128),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z969,(R (zp true [14,19,38] [] 0 0 (by decide)) u79 79),Z969,Z969⟩,⟨Z1749,(zp false [9,20] [40] 1 0 (by decide)),Z1749,Z1749⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u82 82),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3619,(zp false [27,39,57] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1149,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨(R Z1992 u70 70),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2797,(R (zp false [17,24,51] [] 0 0 (by decide)) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R Z352 u79 79),(zp true [7,19,22] [] 0 0 (by decide)),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u26 Z1320 26),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.1.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1532 26),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3375,(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z992,(R (zp true [14,22,55] [] 0 0 (by decide)) u79 79),Z992,Z992⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [17,39] [40] 1 0 (by decide)) u82 82),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3686,(zp false [29,51,54] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z182,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),Z182,Z182⟩,⟨Z1186,(zp true [19,35,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2041,(R (zp false [3,17,33] [] 0 0 (by decide)) u82 82),Z2041,Z2041⟩,⟨Z2828,(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),Z2828,Z2828⟩⟩,⟨⟨Z369,(zp true [7,26,38] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1385,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [5,17,53] [] 0 0 (by decide)) u70 70) u82 82),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u128 (R u124 Z3090 124) 128),(zp false [20,24,57] [] 0 0 (by decide)),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1584,(zp true [38,41,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,9,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3496,(zp false [24,29,30] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1008,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),Z1008,Z1008⟩,⟨Z1859,(zp false [20,24] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨(R u124 Z2662 124),(zp false [9,29,39] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3756,(zp false [51,54,57] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [14,37,38] [] 0 0 (by decide)) u79 79),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1887,(zp false [24,30] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,18,54] [] 0 0 (by decide)) u82 82),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z263,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z263,Z263⟩,⟨Z1218,(zp true [21,35,37] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2064,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2064,Z2064⟩,⟨Z2859,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,35,62] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨(R u107 Z2241 107),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3182 u64 64),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u26 Z898 26),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1636,(R (R (zp false [5,17] [40] 1 0 (by decide)) u70 70) u82 82),Z1636,Z1636⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3575,(zp false [27,29,51] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 62 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1110,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112) u126 126),Z1110,Z1110⟩,⟨Z1959,(zp false [30,57] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2772,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u82 82) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z329,(R (zp true [7,14,22] [] 0 0 (by decide)) u79 79),Z329,Z329⟩,⟨(R u26 Z1308 26),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2091,(zp false [3,39,51] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1477,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1477,Z1477⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z979,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u126 126),Z979,Z979⟩,⟨Z1769,(R (zp false [17,20] [40] 1 0 (by decide)) u82 82),Z1769,Z1769⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u82 82),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3639,(zp false [27,53,54] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z157,(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93),Z157,Z157⟩,⟨Z1153,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1153,Z1153⟩,⟨Z1996,(R (zp false [3,6,17] [] 0 0 (by decide)) u82 82),Z1996,Z1996⟩,⟨Z2809,(R (zp false [17,27,30] [] 0 0 (by decide)) u82 82),Z2809,Z2809⟩⟩,⟨⟨Z356,(zp true [7,19,55] [] 0 0 (by decide)),Z356,Z356⟩,⟨(R u26 Z1324 26),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,19,55] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z996,(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),Z996,Z996⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [17,54] [40] 1 0 (by decide)) u82 82),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3708,(zp false [30,39,57] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z187,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z187,Z187⟩,⟨Z1190,(zp true [19,38,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2047,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2047,Z2047⟩,⟨Z2834,(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1390,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u96 96) u126 126),Z1390,Z1390⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u128 (R u124 Z3095 124) 128),(zp false [20,27,57] [] 0 0 (by decide)),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1588,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3506,(zp false [24,30,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1025,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),Z1025,Z1025⟩,⟨Z1866,(zp false [20,33] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2667,(zp false [9,33,39] [] 0 0 (by decide)),Z2667,Z2667⟩,(zb 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 48 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z1041 u82 82) u88 88),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u79 79) u96 96) u112 112),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1875,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z1875,Z1875⟩,⟨(R u124 Z2674 124),(zp false [9,53,57] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z192,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z192,Z192⟩,⟨(R Z1196 u88 88),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(zp false [3,20,30] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2839,(R (zp false [17,33,54] [] 0 0 (by decide)) u82 82),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1395,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u126 126),Z1395,Z1395⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3105,(zp false [20,30,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1594,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z1594,Z1594⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,17,54] [] 0 0 (by decide)) u82 82),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3525,(zp false [24,39,51] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1099,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),Z1099,Z1099⟩,⟨Z1913,(zp false [24,57] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨Z2736,(R (zp false [17,20,29] [] 0 0 (by decide)) u82 82),Z2736,Z2736⟩⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [47,61] [16] 0 0 (by decide)) u112 112) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1224,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1224,Z1224⟩,⟨Z2069,(zp false [3,27,30] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2869,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z500,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z500,Z500⟩,⟨Z1418,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3234 u64 64),(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z945,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z945,Z945⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3595,(zp false [27,30,53] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1115,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1115,Z1115⟩,⟨Z1969,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1969,Z1969⟩,⟨(R Z2782 u126 126),(R (R (zp false [17,23,54] [] 0 0 (by decide)) u82 82) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z342,(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),Z342,Z342⟩,⟨(R u26 Z1313 26),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2100 u112 112),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2942,(zp false [18,27,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z593,(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),Z593,Z593⟩,⟨Z1519,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1519,Z1519⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3328,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u81 81),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u79 79) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1775,(R (zp false [17,24] [40] 1 0 (by decide)) u82 82),Z1775,Z1775⟩,⟨Z2575,(zp false [9,18,51] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3656,(zp false [29,30,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z175,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),Z175,Z175⟩,⟨Z1160,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z2018,(zp false [3,6,39] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2817,(R (zp false [17,27,57] [] 0 0 (by decide)) u82 82),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u26 Z1329 26),(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2201,(R (R (zp false [5,17,24] [] 0 0 (by decide)) u70 70) u82 82),Z2201,Z2201⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1577,(zp true [37,38,55] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3462,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z1001,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1001,Z1001⟩,⟨Z1837,(R (zp false [18,23] [40] 0 0 (by decide)) u88 88),Z1837,Z1837⟩,⟨(R Z2649 u60 60),(zp false [9,27,29] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3716,(zp false [30,53,57] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1071,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z1071,Z1071⟩,⟨Z1879,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u82 82),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1206,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1206,Z1206⟩,⟨Z2057,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),Z2057,Z2057⟩,⟨Z2844,(R (zp false [17,39,54] [] 0 0 (by decide)) u82 82),Z2844,Z2844⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1403,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1403,Z1403⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R (R Z1622 u79 79) u93 93) u96 96),(zp false [3,20] [40] 1 0 (by decide)),(R (R (R Z1622 u79 79) u93 93) u96 96),(R (R (R Z1622 u79 79) u93 93) u96 96)⟩,⟨(R u49 Z2505 49),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3551,(zp false [24,51,54] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 61 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1103,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u79 79) u126 126),Z1103,Z1103⟩,⟨bk109.1.1.2.2.2.2,(zp false [27,54] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2751,(R (zp false [17,20,51] [] 0 0 (by decide)) u82 82),Z2751,Z2751⟩⟩,⟨⟨Z309,(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),Z309,Z309⟩,⟨(R u26 Z1258 26),(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2078,(zp false [3,29,30] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R u128 Z2877 128),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1447,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1447,Z1447⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u128 Z3238 128),(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z960,(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.1,(R (zp false [9,17,20] [] 0 0 (by decide)) u82 82),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3614,(zp false [27,33,54] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R Z1145 u70 70) u88 88),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1983,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z1983,Z1983⟩,⟨Z2787,(R (zp false [17,24,30] [] 0 0 (by decide)) u82 82),Z2787,Z2787⟩⟩,⟨⟨Z349,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z349,Z349⟩,⟨(R u26 Z1317 26),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z2975 124),(zp false [18,30,57] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z606,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u79 79) u126 126),Z606,Z606⟩,⟨(R u26 Z1526 26),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3357,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z989,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u79 79) u96 96),Z989,Z989⟩,⟨Z1781,(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),Z1781,Z1781⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3677,(zp false [29,39,51] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z179,(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),Z179,Z179⟩,⟨Z1165,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1165,Z1165⟩,⟨Z2028,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u82 82) u88 88),Z2028,Z2028⟩,⟨Z2822,(R (zp false [17,29,51] [] 0 0 (by decide)) u82 82),Z2822,Z2822⟩⟩,⟨⟨Z366,(zp true [7,22,62] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1381,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1381,Z1381⟩,⟨Z2206,(R (R (zp false [5,17,33] [] 0 0 (by decide)) u70 70) u82 82),Z2206,Z2206⟩,⟨(R u128 (R u124 Z3083 124) 128),(zp false [20,24,33] [] 0 0 (by decide)),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [11,22,62] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1581,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,(zp false [24,27,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1005,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),Z1005,Z1005⟩,⟨Z1853,(zp false [18,51] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R Z2654 u60 60),(zp false [9,27,54] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3735,(zp false [39,51,57] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z1090 u81 81) u93 93),(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1884,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,18,39] [] 0 0 (by decide)) u82 82),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1210,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1210,Z1210⟩,⟨Z2061,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2061,Z2061⟩,⟨Z2852,(R (zp false [17,53,54] [] 0 0 (by decide)) u82 82),Z2852,Z2852⟩⟩,⟨⟨(R u26 Z469 26),(zp true [7,35,37] [] 0 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1409,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z1409,Z1409⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3179 u64 64),(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,35,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1628 16),(zp false [3,39] [46] 0 1 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3569,(zp false [27,29,30] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1107,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u126 126),Z1107,Z1107⟩,⟨Z1949,(zp false [29,30] [46] 0 1 (by decide)),Z1949,Z1949⟩,⟨Z2763,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u82 82) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z323,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z323,Z323⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2085,(zp false [3,30,33] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R Z2889 u88 88),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1460 u90 90) u96 96),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u128 Z3244 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z970,(R (zp true [14,19,41] [] 0 0 (by decide)) u79 79),Z970,Z970⟩,⟨Z1754,(zp false [9,30] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3620,(zp false [27,51,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u79 79),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1150,(zp true [19,26,38] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R Z1993 u70 70),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2801,(R (zp false [17,24,53] [] 0 0 (by decide)) u82 82),Z2801,Z2801⟩⟩,⟨⟨Z353,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z353,Z353⟩,⟨(R u26 Z1321 26),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2155,(R (R (zp false [5,9,17] [] 0 0 (by decide)) u70 70) u82 82),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,19,35] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1534,(zp true [35,37,55] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3378,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z993,(R (zp true [14,22,62] [] 0 0 (by decide)) u79 79),Z993,Z993⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [17,39] [46] 0 1 (by decide)) u82 82),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3690,(zp false [30,33,39] [] 0 0 (by decide)),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z184,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z184,Z184⟩,⟨Z1187,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z2043,(R (zp false [3,17,39] [] 0 0 (by decide)) u82 82),Z2043,Z2043⟩,⟨Z2830,(R (zp false [17,30,33] [] 0 0 (by decide)) u82 82),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1387,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),Z1387,Z1387⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [5,17,54] [] 0 0 (by decide)) u70 70) u82 82),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u128 (R u124 Z3091 124) 128),(zp false [20,27,33] [] 0 0 (by decide)),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1585,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,17,18] [] 0 0 (by decide)) u82 82),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3498,(zp false [24,29,39] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1009,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93) u112 112),Z1009,Z1009⟩,⟨Z1861,(zp false [20,27] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨(R u124 Z2663 124),(zp false [9,29,57] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(zb 47 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 55 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1095,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z1095,Z1095⟩,⟨Z1888,(zp false [24,39] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,18,57] [] 0 0 (by decide)) u82 82),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1219,(zp true [21,35,38] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2065,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),Z2065,Z2065⟩,⟨(R Z2864 u64 64),(zp false [18,20,24] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z489,(zp true [7,37,38] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1413,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1413,Z1413⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3183,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z906,(zp true [11,38,55] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u16 Z1637 16),(R (R (zp false [5,17] [46] 0 1 (by decide)) u70 70) u82 82),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.1.1.1,(zp false [6,27,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3589,(zp false [27,29,57] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 6 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1111,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),Z1111,Z1111⟩,⟨Z1962,(zp false [39,57] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2773,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u82 82) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z330,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z330,Z330⟩,⟨(R u26 Z1309 26),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2094,(zp false [3,39,54] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,24,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1487,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1487,Z1487⟩,⟨(R u45 Z2312 45),(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128)⟩⟩,⟨⟨Z980,(R (zp true [14,19,62] [] 0 0 (by decide)) u79 79),Z980,Z980⟩,⟨Z1770,(R (zp false [17,20] [46] 0 1 (by decide)) u82 82),Z1770,Z1770⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,17,53] [] 0 0 (by decide)) u82 82),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3641,(zp false [27,53,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,(R (R (zp true [14,31] [32] 0 1 (by decide)) u79 79) u96 96),Z164,Z164⟩,⟨Z1154,(R (zp true [19,28,38] [] 0 0 (by decide)) u93 93),Z1154,Z1154⟩,⟨Z2002,(zp false [3,6,20] [] 0 0 (by decide)),Z2002,Z2002⟩,⟨Z2810,(R (zp false [17,27,39] [] 0 0 (by decide)) u82 82),Z2810,Z2810⟩⟩,⟨⟨Z357,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z357,Z357⟩,⟨(R u26 Z1325 26),(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2178,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z2178,Z2178⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z618,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z618,Z618⟩,⟨Z1573,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨Z2329,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z2329,Z2329⟩,⟨Z3388,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z997,(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),Z997,Z997⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [17,54] [46] 0 1 (by decide)) u82 82),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3710,(zp false [30,51,53] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z188,(R (R (zp true [28,31] [16] 0 0 (by decide)) u93 93) u96 96),Z188,Z188⟩,⟨Z1191,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1191,Z1191⟩,⟨Z2048,(zp false [3,18,27] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2835,(R (zp false [17,30,54] [] 0 0 (by decide)) u82 82),Z2835,Z2835⟩⟩,⟨⟨Z386,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z386,Z386⟩,⟨Z1391,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),Z1391,Z1391⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u128 (R u124 Z3096 124) 128),(zp false [20,29,39] [] 0 0 (by decide)),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1589,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨(R u16 Z2450 16),(R (zp false [6,17,30] [] 0 0 (by decide)) u82 82),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3517,(zp false [24,30,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u79 79) u96 96),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1867,(zp false [20,39] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R u124 Z2668 124),(zp false [9,39,57] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 48 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1042,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u79 79) u96 96),Z1042,Z1042⟩,⟨Z1876,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1876,Z1876⟩,⟨Z2677,(R (zp false [17,18,20] [] 0 0 (by decide)) u82 82),Z2677,Z2677⟩⟩,⟨⟨Z193,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z193,Z193⟩,⟨(R Z1197 u88 88),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,(zp false [3,20,39] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2840,(R (zp false [17,33,57] [] 0 0 (by decide)) u82 82),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1397,(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1616,(R (zp false [3,17] [40] 1 0 (by decide)) u82 82),Z1616,Z1616⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3545,(zp false [24,39,54] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 8 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1100,(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),Z1100,Z1100⟩,⟨bk109.1.1.2.1.1,(zp false [27,30] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2745,(R (zp false [17,20,30] [] 0 0 (by decide)) u82 82),Z2745,Z2745⟩⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [47,61] [32] 0 0 (by decide)) u112 112) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1227,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1227,Z1227⟩,⟨Z2072,(zp false [3,27,39] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨(R u128 Z2871 128),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,38,55] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1424 26),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3235 u64 64),(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z957,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z957,Z957⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.1,(zp false [6,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3596,(zp false [27,30,54] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,14] [32] 0 1 (by decide)) u79 79),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1130,(zp true [19,22,26] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1972,(R (R (zp false [3,5,17] [] 0 0 (by decide)) u70 70) u82 82),Z1972,Z1972⟩,⟨(R Z2784 u126 126),(R (R (zp false [17,23,57] [] 0 0 (by decide)) u82 82) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z345,(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),Z345,Z345⟩,⟨(R u26 Z1314 26),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2101 u112 112),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2946,(zp false [18,29,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z594,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),Z594,Z594⟩,⟨(R u26 Z1520 26),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3337,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u79 79) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1778,(R (zp false [17,24] [46] 0 1 (by decide)) u82 82),Z1778,Z1778⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3663,(zp false [29,30,57] [] 0 0 (by decide)),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z176,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),Z176,Z176⟩,⟨Z1161,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1161,Z1161⟩,⟨Z2020,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z2020,Z2020⟩,⟨Z2819,(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),Z2819,Z2819⟩⟩,⟨⟨Z363,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z363,Z363⟩,⟨(R u26 Z1330 26),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u82 82),Z2202,Z2202⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,22,41] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3464,(zp false [24,27,29] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z1002,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u79 79) u126 126),Z1002,Z1002⟩,⟨Z1844,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1844,Z1844⟩,⟨(R Z2650 u60 60),(zp false [9,27,30] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3719,(zp false [33,39,57] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1072,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),Z1072,Z1072⟩,⟨Z1880,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1880,Z1880⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u82 82),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1207,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨Z2058,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2058,Z2058⟩,⟨Z2846,(R (zp false [17,39,57] [] 0 0 (by decide)) u82 82),Z2846,Z2846⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1404,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z1404,Z1404⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,35,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1623 u79 79) u96 96),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R (R Z1623 u79 79) u96 96),(R (R Z1623 u79 79) u96 96)⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3563,(zp false [24,51,57] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 61 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1104,(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),Z1104,Z1104⟩,⟨bk109.1.1.2.2.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2754,(R (zp false [17,20,53] [] 0 0 (by decide)) u82 82),Z2754,Z2754⟩⟩,⟨⟨Z310,(zp true [7,11,26] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1296,(zp true [22,26,38] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2079,(zp false [3,29,33] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2878,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2878,Z2878⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u124 Z1448 124),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u128 Z3239 128),(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z967,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u79 79) u93 93),Z967,Z967⟩,⟨Z1731,(R (zp false [9,17] [40] 1 0 (by decide)) u82 82),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u82 82) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3615,(zp false [27,39,51] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(zp true [19,22,55] [] 0 0 (by decide)),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1986,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨Z2795,(R (zp false [17,24,33] [] 0 0 (by decide)) u82 82),Z2795,Z2795⟩⟩,⟨⟨(R Z350 u79 79),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u79 79) u126 126),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R u26 Z1318 26),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z2986 124),(zp false [18,33,51] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z607,(R (zp true [11,14,62] [] 0 0 (by decide)) u79 79),Z607,Z607⟩,⟨Z1528,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1528,Z1528⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3372,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z990,(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),Z990,Z990⟩,⟨Z1782,(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3680,(zp false [29,39,54] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z180,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z180,Z180⟩,⟨Z1167,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1167,Z1167⟩,⟨Z2029,(R (zp false [3,17,27] [] 0 0 (by decide)) u82 82),Z2029,Z2029⟩,⟨Z2823,(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),Z2823,Z2823⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1382,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),Z1382,Z1382⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [5,17,39] [] 0 0 (by decide)) u70 70) u82 82),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u128 (R u124 Z3085 124) 128),(zp false [20,24,39] [] 0 0 (by decide)),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1582,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3491,(zp false [24,27,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z1006,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u93 93),Z1006,Z1006⟩,⟨Z1856,(R (zp false [20,23] [40] 0 0 (by decide)) u88 88),Z1856,Z1856⟩,⟨(R u124 Z2659 124),(zp false [9,27,57] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3738,(zp false [39,53,54] [] 0 0 (by decide)),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1091 u81 81),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u79 79) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1885,(zp false [24,27] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,18,51] [] 0 0 (by decide)) u82 82),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1211,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1211,Z1211⟩,⟨Z2062,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2062,Z2062⟩,⟨Z2853,(R (zp false [17,53,57] [] 0 0 (by decide)) u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1410,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112) u126 126),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3180 u64 64),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(zp true [11,37,38] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u16 Z1631 16),(zp false [3,51] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,24,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3572,(zp false [27,29,33] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1108,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1108,Z1108⟩,⟨Z1955,(zp false [30,33] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2764,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u82 82) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z324,(R (zp true [7,14,19] [] 0 0 (by decide)) u79 79),Z324,Z324⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2087,(zp false [3,30,39] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨bk49.2.2.2.1.1,(zp false [18,24,27] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,14,21] [] 0 0 (by decide)) u79 79),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1467,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1467,Z1467⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u128 Z3246 128),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z971,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u79 79) u112 112),Z971,Z971⟩,⟨Z1756,(zp false [9,39] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,17,30] [] 0 0 (by decide)) u82 82),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3633,(zp false [27,51,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [14,22] [32] 0 1 (by decide)) u79 79),Z141,Z141⟩,⟨Z1151,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1151,Z1151⟩,⟨(R Z1994 u70 70),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2804,(R (zp false [17,24,57] [] 0 0 (by decide)) u82 82),Z2804,Z2804⟩⟩,⟨⟨Z354,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z354,Z354⟩,⟨(R u26 Z1322 26),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2175,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z2175,Z2175⟩,⟨bk43.2.2.1.2.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z615,(zp true [11,19,38] [] 0 0 (by decide)),Z615,Z615⟩,⟨(R u26 Z1537 26),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3382,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z994,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),Z994,Z994⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [17,51] [40] 1 0 (by decide)) u82 82),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3696,(zp false [30,33,54] [] 0 0 (by decide)),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z185,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z185,Z185⟩,⟨Z1188,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1188,Z1188⟩,⟨Z2044,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),Z2044,Z2044⟩,⟨Z2831,(R (zp false [17,30,39] [] 0 0 (by decide)) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1388,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96) u112 112),Z1388,Z1388⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp false [5,17,57] [] 0 0 (by decide)) u70 70) u82 82),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u124 Z3093 124),(zp false [20,27,39] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [6,17,23] [] 0 0 (by decide)) u82 82) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3501,(zp false [24,29,57] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z1023,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),Z1023,Z1023⟩,⟨Z1862,(zp false [20,30] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u124 Z2665 124),(zp false [9,30,39] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(zb 47 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(m.conC 9 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1096,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),Z1096,Z1096⟩,⟨Z1889,(zp false [24,51] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u82 82) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1220,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1220,Z1220⟩,⟨Z2066,(zp false [3,24,39] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R Z2865 u64 64),(zp false [18,20,51] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1414 26),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3184 u64 64),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z936,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨(R u16 Z1639 16),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3591,(zp false [27,30,33] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 62 1 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨Z1112,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u126 126),Z1112,Z1112⟩,⟨Z1964,(zp false [39,57] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨Z2776,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u82 82) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z332,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z332,Z332⟩,⟨(R u26 Z1310 26),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2096 u112 112),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z559 u79 79),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u79 79) u96 96),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1488,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1488,Z1488⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3321,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z981,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u79 79) u93 93),Z981,Z981⟩,⟨Z1771,(R (R (zp false [17,23] [40] 0 0 (by decide)) u82 82) u88 88),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,17,54] [] 0 0 (by decide)) u82 82),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3652,(zp false [27,54,57] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),Z172,Z172⟩,⟨Z1155,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1155,Z1155⟩,⟨Z2006,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2006,Z2006⟩,⟨Z2811,(R (zp false [17,27,51] [] 0 0 (by decide)) u82 82),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1326 26),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2180,(R (R (zp false [5,17,18] [] 0 0 (by decide)) u70 70) u82 82),Z2180,Z2180⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1574,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3390,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z998,(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),Z998,Z998⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [17,57] [40] 1 0 (by decide)) u82 82),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2626,(zp false [9,24,39] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3712,(zp false [30,51,54] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z189,(R (R (zp true [28,31] [32] 0 0 (by decide)) u93 93) u96 96),Z189,Z189⟩,⟨Z1193,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z2049,(zp false [3,18,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2836,(R (zp false [17,30,57] [] 0 0 (by decide)) u82 82),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1392,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z1392,Z1392⟩,⟨(R u43 Z2225 43),(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),(zp false [20,29,53] [] 0 0 (by decide)),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1590,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1590,Z1590⟩,⟨(R u16 Z2453 16),(R (zp false [6,17,33] [] 0 0 (by decide)) u82 82),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3519,(zp false [24,30,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u79 79) u96 96),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1869,(zp false [20,51] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u124 Z2669 124),(zp false [9,51,53] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(m.conC 10 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
