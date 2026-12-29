import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s40943 : Store4 := (N (N (N (N (N (L 9735 197927 31723673656 9735) (L 15967659051144 17480969944128 15967659051144 15967659051144) (L 5912387943877872648 8738942876680246 5912387943877872648 5912387943877872648) (L 33481411241 12941312149524 33481411241 33481411241)) (N (L 3938827 213345 3938827 3938827) (L 32662973107 6767240414255134 32662973107 32662973107) (L 6020685853485732878 16520352677966 6020685853485732878 6020685853485732878) (L 29679183 31180509232 29679183 29679183)) (N (L 24198325380 12528863702046 24198325380 24198325380) (L 8668436978558118 8878304097490984 8668436978558118 8668436978558118) (L 114375 11014210853896 114375 114375) (L 66450165 25550735396 66450165 66450165)) (N (L 5263726381305709572 13768073439267 5263726381305709572 5263726381305709572) (L 34141732510 8950597524426796 34141732510 34141732510) (L 118467 8315212942824460 118467 118467) (L 26130210412636 16243342497834 26130210412636 26130210412636))) (N (N (L 6836920372497540 213303 16799277574252 6836920372497540) (L 14641550861 27405621315 14641550861 14641550861) (L 8177644761352328 17479207796790 8177644761352328 8177644761352328) (L 62773995 23929578516 62773995 62773995)) (N (L 20191749 200045 20191749 20191749) (L 15718443541 8878852511131678 15718443541 15718443541) (L 13040393801 21510536712 13040393801 13040393801) (L 17487022116046 27966652496 17487022116046 17487022116046)) (N (L 14952969 17068644167710 14952969 14952969) (L 8739121705 7190828614189096 8739121705 8739121705) (L 47691 22047377416 47691 47691) (L 33353271 12942122177574 33353271 33353271)) (N (L 27029031 17478949076020 27029031 27029031) (L 25953925280 8953896059334700 25953925280 25953925280) (L 30722597 16243334633484 30722597 30722597) (L 26267917802590 48263216 26267917802590 26267917802590))) (N (N (L 43326085 222127 43326085 43326085) (L 16243074880676 33317503011 16243074880676 16243074880676) (L 14649955853 8458293873776704 14649955853 14649955853) (L 15195228717 22053675044 15195228717 15195228717)) (N (L 41754247 213369 41754247 41754247) (L 24877812373 8738939655454750 24877812373 24877812373) (L 63283917 29985161296 63283917 63283917) (L 32409244369 61948012 32409244369 32409244369)) (N (L 81439 26216546344 81439 81439) (L 25952610985 17339889270824 25952610985 25952610985) (L 128667 14318919786504 128667 128667) (L 13237654830239832 15968195104806 13237654830239832 13237654830239832)) (N (L 7663276583 16517144830006 7663276583 7663276583) (L 27567426181 8738942608244788 27567426181 27567426181) (L 62771943 16239308625934 62771943 62771943) (L 206083 60870704 206083 206083))) (N (N (L 43855495 213327 43855495 43855495) (L 12868137 17488075881592 12868137 12868137) (L 31867642573 8954173621598272 31867642573 31867642573) (L 34020383437 12254925841450 34020383437 34020383437)) (N (L 27959303308 213375 27959303308 27959303308) (L 10915271776429094 17475986571294 10915271776429094 10915271776429094) (L 45639 25281209912 45639 45639) (L 16808995443 25544384548 16808995443 16808995443)) (N (L 50414238 23128227884 50414238 50414238) (L 25953659565 8738254339730476 25953659565 25953659565) (L 114383 11703822603276 114383 114383) (L 128635 13080635925546 128635 128635)) (N (L 5334235587691431944 25795002403 5334235587691431944 5334235587691431944) (L 54365831 8880642170330164 54365831 54365831) (L 16270021161 8175437794537486 16270021161 16270021161) (L 211229 31722100786 211229 211229)))) (N (N (N (L 75397 216365 31993722990 75397) (L 54827 26886324296 54827 54827) (L 27030030985 8458017653690422 27030030985 27030030985) (L 32407655081 12941580586004 32407655081 32407655081)) (N (L 40704651 220075 40704651 40704651) (L 8527149196461202 8456090287101982 8527149196461202 8527149196461202) (L 32132931215 8954175500646478 32132931215 32132931215) (L 33349199 25279676466 33349199 33349199)) (N (L 11783 13215363530782 11783 11783) (L 8668436843023510 7190003980462120 8668436843023510 8668436843023510) (L 126615 21510512648 126615 126615) (L 65399477 16243072489508 65399477 65399477)) (N (L 24337795717 14182431890484 24337795717 24337795717) (L 42966741040 8950872402335788 42966741040 42966741040) (L 120483 25269657612 120483 120483) (L 34023004861 8389846321647658 34023004861 34023004861))) (N (N (L 9703941 210235 27968708676 9703941) (L 14641547789 17344731347020 14641547789 14641547789) (L 20748875 8883528656810038 20748875 20748875) (L 65920747 24734887956 65920747 65920747)) (N (L 53811851 205711 53811851 53811851) (L 10844765592766484 7190140077239326 10844765592766484 10844765592766484) (L 15187876425 19080699918 15187876425 15187876425) (L 15195757105 31188402280 15195757105 15195757105)) (N (L 9857679020795912 11842341328936 9857679020795912 9857679020795912) (L 16255314473 8738940997632040 16255314473 16255314473) (L 63059 22315813896 63059 63059) (L 65400551 15965226033190 65400551 65400551)) (N (L 24606232199 13426115510326 24606232199 24606232199) (L 35395 7190143030029364 35395 35395) (L 61196997 27954028556 61196997 61196997) (L 34291445439 31724722224 34291445439 34291445439))) (N (N (L 51726981 204101 51726981 51726981) (L 16243074877580 33855422499 16243074877580 16243074877580) (L 14649952781 8458431312731200 14649952781 14649952781) (L 16805829165 14315704852516 16805829165 16805829165)) (N (L 37558921 221561 37558921 37558921) (L 32932981413 8458014432464926 32932981413 32932981413) (L 58963 58542116 58963 58963) (L 16593399697616 6485353923890212 16593399697616 16593399697616)) (N (L 25677872795 17480963652648 25677872795 25677872795) (L 13219017615528 8953895522463784 13219017615528 13219017615528) (L 32817757 8599298724896776 32817757 32817757) (L 13237654827085880 8177090283216934 13237654827085880 13237654827085880)) (N (L 14107824679 17068650459190 14107824679 14107824679) (L 53840517 8739492364062772 53840517 53840517) (L 64872167 11289065703438 64872167 64872167) (L 200969 64022576 200969 200969))) (N (N (L 10752519 221519 10752519 10752519) (L 29647401 6063278089326622 29647401 29647401) (L 31863442061 17344184238152 31863442061 31863442061) (L 34019330733 13491876431914 34019330733 34019330733)) (N (L 9646159666096147 221567 9646159666096147 9646159666096147) (L 10915271640894486 8883525435584542 10915271640894486 10915271640894486) (L 61011 27966613072 61011 61011) (L 16808995381 16239836553252 16808995381 16808995381)) (N (L 22051 17068647837740 22051 22051) (L 25819441324 7190829151060012 25819441324 25819441324) (L 12391577405141072 5992632050796556 12391577405141072 12391577405141072) (L 33355379 8175441552633898 33355379 33355379)) (N (L 31317118629 16518473613347 31317118629 31317118629) (L 10890808901 17341499883572 10890808901 10890808901) (L 6489413298765205544 16380505676814 6489413298765205544 6489413298765205544) (L 218397 16380516686904 218397 218397)))) (N (N (N (L 75399 207153 51476548 75399) (L 16103487915146 17069324955720 16103487915146 16103487915146) (L 28104297097 8950873744513078 28104297097 28104297097) (L 8460291869348008 25540190228 8460291869348008 8460291869348008)) (N (L 53288587 209251 53288587 53288587) (L 7664330277 6415946446563358 7664330277 7664330277) (L 7825252091006094 17350626701408 7825252091006094 7825252091006094) (L 32409243343 25281249336 32409243343 32409243343)) (N (L 48049811 14044987168798 48049811 48049811) (L 14970421 8949222598010920 14970421 14970421) (L 31769177 14315161690120 31769177 31769177) (L 64342709 16243340924964 64342709 64342709)) (N (L 6345029317903492 26219692084 6345029317903492 6345029317903492) (L 42966741040 16515789275180 42966741040 42966741040) (L 28627557 13080628061196 28627557 28627557) (L 17419646130396 25548055600 17419646130396 17419646130396))) (N (N (L 18094597 220475 31729965136 18094597) (L 31855040165 17070130262094 31855040165 31855040165) (L 54368971 7261750335934528 54368971 54368971) (L 61707947 49358868 61707947 61707947)) (N (L 14041895736452 218023 14041895736452 14041895736452) (L 25414690469 8738252460682270 25414690469 25414690469) (L 28105874121 41991728 28105874121 28105874121) (L 15195230769 51462212 15195230769 15195230769)) (N (L 41760395 12529536101416 41760395 41760395) (L 31752761 7261747114709032 31752761 31752761) (L 113355 25537044488 113355 113355) (L 66973415 12943195923494 66973415 66973415)) (N (L 15828072088710 14044993460278 15828072088710 15828072088710) (L 102083 8738255413472308 102083 102083) (L 62245541 32785885196 62245541 62245541) (L 17557085600958 31725246512 17557085600958 17557085600958))) (N (N (L 10228231 209223 10228231 10228231) (L 12865039 34124382243 12865039 12865039) (L 5984586550283113484 17068231540800 5984586550283113484 5984586550283113484) (L 32408721101 11704633152550 32408721101 32408721101)) (N (L 54861449 212349 54861449 54861449) (L 8597930794902692 14040004859934 8597930794902692 8597930794902692) (L 58034837 25277539882 58034837 58034837) (L 30729779 22323153956 30729779 30729779)) (N (L 25677346447 13424770706476 25677346447 25677346447) (L 17068248624296 12392616454188 17068248624296 17068248624296) (L 64093 5850382732893196 64093 64093) (L 33484559033 31718955046 33484559033 33484559033)) (N (L 14105727525 13769684058147 14105727525 14105727525) (L 20746823 14042957649972 20746823 20746823) (L 60657319 12663457341454 60657319 60657319) (L 199949 24742752306 199949 199949))) (N (N (L 9293627404848132 218455 9293627404848132 9293627404848132) (L 15183667753 7048440515153950 15183667753 15183667753) (L 8317833031813260 8954174695340104 8317833031813260 8317833031813260) (L 8882986311862444 16378094476330 8882986311862444 8882986311862444)) (N (L 47003283 11566791020574 47003283 47003283) (L 25684176535 6415398032922664 25684176535 25684176535) (L 60999 51422788 60999 60999) (L 13097123365570612 13080634352676 13097123365570612 13097123365570612)) (N (L 87715 17477875334188 87715 87715) (L 17343127578796 8738941534502956 17343127578796 17343127578796) (L 6381115388755739682 8314800625960972 6381115388755739682 6381115388755739682) (L 66976507 13494294972458 66976507 66976507)) (N (L 24874666633 17068242825280 24874666633 24874666633) (L 14112034313 8953347377258548 14112034313 14112034313) (L 32407670441 8390117441460238 32407670441 32407670441) (L 215327 15968468258872 215327 215327)))) (N (N (N (L 83595 208179 61962348 83595) (L 6588487181 17481641819208 6588487181 6588487181) (L 31327621769 8951011183467574 31327621769 31327621769) (L 29153899 6486176410133524 29153899 29153899)) (N (L 72205 207209 72205 72205) (L 15717393957 7260371382986782 15717393957 15717393957) (L 107089 8953905186140272 107089 107089) (L 8953355324476622 16242534570040 8953355324476622 8953355324476622)) (N (L 12528190825606 21231601182 12528190825606 12528190825606) (L 16257413687 8456778824051752 16257413687 16257413687) (L 62041 11288260397064 62041 62041) (L 31780455 31181557796 31780455 31780455)) (N (L 8034429470852228 17068649934900 8034429470852228 8034429470852228) (L 25953661601 8742240069410860 25953661601 25953661601) (L 30726757 8316175015505932 30726757 30726757) (L 8918858818762940 25549631536 8918858818762940 8918858818762940))) (N (N (L 39129733 215361 32810002536 39129733) (L 25412586125 32241664035 25412586125 25412586125) (L 54367883 8880231464079424 54367883 54367883) (L 15195231821 27956125716 15195231821 15195231821)) (N (L 20717063 205173 20717063 20717063) (L 32930883221 7190827272011806 32930883221 32930883221) (L 54894281 58555552 54894281 54894281) (L 12955629021863984 54607952 12955629021863984 12955629021863984)) (N (L 74496020 14182428744744 74496020 74496020) (L 33468804789 8739765631359016 33468804789 33468804789) (L 128735 7331012052807688 128735 128735) (L 16271600233 7331016079339558 16271600233 16271600233)) (N (L 6587436581 24470405174 6587436581 6587436581) (L 11406618186253316 7190830224801844 11406618186253316 11406618186253316) (L 118375 25274948622 118375 118375) (L 197891 14319978842160 197891 197891))) (N (N (L 39654023 206155 39654023 39654023) (L 29120039 17074693664880 29120039 29120039) (L 27567950477 8882980243169344 27567950477 27567950477) (L 31871310509 25544966182 31871310509 31871310509)) (N (L 54870669 219517 54870669 54870669) (L 8597930794895508 8880639217540126 8597930794895508 8597930794895508) (L 32806908052 49849904 32806908052 32806908052) (L 64874163 8315216164049956 64874163 64874163)) (N (L 7824008820896910 13426112888876 7824008820896910 7824008820896910) (L 82375730 6767929488075820 82375730 82375730) (L 49759 13076601513996 49759 49759) (L 17144231342264 25545957418 17144231342264 17144231342264)) (N (L 7663276553 14044563013667 7663276553 7663276553) (L 54366919 8950873476077620 54366919 54366919) (L 16267923017 37249038 16267923017 16267923017) (L 211225 49374258 211225 211225))) (N (N (L 52761221 218459 52761221 52761221) (L 14444051 8878027877404702 14444051 14444051) (L 106063 17482160586828 106063 106063) (L 8882986310277292 49365040 8882986310277292 8882986310277292)) (N (L 10757 12390725862942 10757 10757) (L 24608853655 7259822969346088 24608853655 24608853655) (L 114393 61921363 114393 114393) (L 66448115 13081439662116 66448115 66448115)) (N (L 13569907237 13424772803636 13569907237 13569907237) (L 34275683999 7261747651579948 34275683999 34275683999) (L 117443 6274519346467852 117443 117443) (L 66975467 16380513016874 66975467 66975467)) (N (L 12667110115464 17343530989632 12667110115464 12667110115464) (L 14114132489 7050093003833398 14114132489 14114132489) (L 33483510501 14315164835860 33483510501 33483510501) (L 199973 8317830188539960 199973 199973))))) (N (N (N (N (L 4650039322884967428 211241 31992110136 4650039322884967428) (L 87595 14045667956808 87595 87595) (L 5912387943877871624 8879680366084150 5912387943877871624 5912387943877871624) (L 31332864681 7329639273875476 31332864681 31332864681)) (N (L 11278859 215393 11278859 11278859) (L 32662447763 7048715393062942 32662447763 32662447763) (L 6020685853485730830 17070110589006 6020685853485730830 6020685853485730830) (L 17074804303 31717382192 17074804303 17074804303)) (N (L 77335 12528168758302 77335 77335) (L 8668436978558102 8948672842192936 8668436978558102 8668436978558102) (L 126687 6483700898339848 126687 126687) (L 34022484661 13494293399588 34022484661 34022484661)) (N (L 24338846373 13768073446964 24338846373 24338846373) (L 34141465758 7262022529488940 34141465758 34141465758) (L 118435 22853735436 118435 118435) (L 13378667733375068 16793098315818 13378667733375068 13378667733375068))) (N (N (L 68101 214327 61963372 68101) (L 6588484109 27431583820 6588484109 6588484109) (L 8177645701663880 8742241411588150 8177645701663880 8177645701663880) (L 65919723 12943996514324 65919723 65919723)) (N (L 20208141 203117 20208141 20208141) (L 15717386773 8949221255833630 15717386773 15717386773) (L 15187877449 10189294807052 15187877449 15187877449) (L 17486886587598 31724748908 17486886587598 17486886587598)) (N (L 19248975456264 17339227109406 19248975456264 19248975456264) (L 17068597 7261197358891048 17068597 17068597) (L 63069 11425699351560 63069 63069) (L 31247927 12666678566950 31247927 31247927)) (N (L 27020807 17478939346484 27020807 27020807) (L 25953923232 8954170937243692 25953923232 25953923232) (L 26511909 16793090451468 26511909 26511909) (L 26267916754014 49903664 26267916754014 26267916754014))) (N (N (L 51714693 198981 51714693 51714693) (L 16241060825228 33328787552 16241060825228 16241060825228) (L 14651005509 8739768852584512 14651005509 14651005509) (L 16806894157 12666437398564 16806894157 16806894157)) (N (L 54337159 214393 54337159 54337159) (L 32931932837 8879677144858654 32931932837 32931932837) (L 63283913 82003 63283913 63283913) (L 32408720081 62472302 32408720081 32408720081)) (N (L 38410927638 17068646789160 38410927638 38410927638) (L 33470902965 17477328748584 33470902965 33470902965) (L 17209723294874 15968187240456 17209723294874 17209723294874) (L 13237654830239800 16792828831782 13237654830239800 13237654830239800)) (N (L 6587436553 16517131437622 6587436553 6587436553) (L 60134085 8879680097648692 60134085 60134085) (L 64869095 16376747580430 64869095 64869095) (L 209815 16386939738160 209815 209815))) (N (N (L 52252295 215375 52252295 52252295) (L 17064493 17488084270200 17064493 17064493) (L 31864494733 8950876160432200 31864494733 31864494733) (L 34020383405 12667242704938 34020383405 34020383405)) (N (L 27959303304 215423 27959303304 27959303304) (L 10915271776429078 8742238190362654 10915271776429078 10915271776429078) (L 61017 25549645368 61017 61017) (L 16271074869 13491046998052 16271074869 16271074869)) (N (L 83491 23110649388 83491 83491) (L 34007775925 8878991829134380 34007775925 34007775925) (L 130783 21511561228 130783 130783) (L 33356411 8315766725174314 33356411 33356411)) (N (L 5335924988247821320 25812582464 5335924988247821320 5335924988247821320) (L 60657287 8951010915032116 60657287 60657287) (L 15194165801 24733315086 15194165801 15194165801) (L 212253 32795846706 212253 212253)))) (N (N (N (L 83589 216367 97468 83589) (L 23130358922 26868748355 23130358922 23130358922) (L 31327621831 8950598866604086 31327621831 31327621831) (L 33481396905 11702187873300 33481396905 33481396905)) (N (L 44898955 221537 44898955 44898955) (L 16654319568018 8737565265909790 16654319568018 16654319568018) (L 32132404879 17074673999968 32132404879 32132404879) (L 34288819947 25548111922 34288819947 34288819947)) (N (L 28183 13426109218846 28183 28183) (L 94777 12392079583272 94777 94777) (L 16934844337302 12665894236168 16934844337302 16934844337302) (L 66448101 16380511444004 66448101 66448101)) (N (L 30783394469 24184383523 30783394469 30783394469) (L 83919416 14179322862636 83919416 83919416) (L 124611 25538093068 124611 124611) (L 34021432029 31720003626 34021432029 34021432029))) (N (N (L 18092549 212283 31726819396 18092549) (L 10562739784406028 17344739735628 10562739784406028 10562739784406028) (L 28088907 8953897401511990 28088907 28088907) (L 62772939 25550727188 62772939 62772939)) (N (L 45423237 211313 45423237 45423237) (L 25415740083 7260508821941278 25415740083 25415740083) (L 15192072781 25270199822 15192072781 15192072781) (L 15195755057 31725273196 15195755057 15195755057)) (N (L 19253279337480 13423427475496 19253279337480 19253279337480) (L 31748661 8879678487035944 31748661 31748661) (L 63051 12942114313224 63051 63051) (L 65400503 16240104988710 65400503 65400503)) (N (L 31052354215 13768365740086 31052354215 31052354215) (L 36419 7260511774731316 36419 36419) (L 61196965 31175266316 61196965 61196965) (L 34291441343 31993158704 34291441343 34291441343))) (N (N (L 6907426824589445 206149 6907426824589445 6907426824589445) (L 12867111 33865660512 12867111 12867111) (L 5984586550283113540 8739906291539008 5984586550283113540 5984586550283113540) (L 6561611630829422636 15964972306468 6561611630829422636 6561611630829422636)) (N (L 42278541 199555 42278541 42278541) (L 32932981397 8739489411272734 32932981397 32932981397) (L 42515 25544926758 42515 42515) (L 32408983760 12941584780324 32408983760 32408983760)) (N (L 25677872791 12392634017836 25677872791 25677872791) (L 8738943295645864 8954170400372776 8738943295645864 8738943295645864) (L 49757 27952979976 49757 49757) (L 13237654558650424 27960844326 13237654558650424 13237654558650424)) (N (L 14103629321 17341778556982 14103629321 14103629321) (L 60131973 8880229853466676 60131973 60131973) (L 62770887 12941310576654 62770887 62770887) (L 201993 12944004378674 201993 201993))) (N (N (L 19141127 201041 19141127 19141127) (L 29655601 6344753068134430 29655601 29655601) (L 31867640461 17481623715912 31867640461 31867640461) (L 31869737645 14316510158890 31869737645 31869737645)) (N (L 39660179 26222821411 39660179 39660179) (L 25684176563 8953894180286494 25684176563 25684176563) (L 42519 96339 42519 42519) (L 16271067701 43016228 16271067701 16271067701)) (N (L 26147 17340436379692 26147 26147) (L 33873296052 7261197895761964 33873296052 33873296052) (L 24202299619416 11288797267980 24202299619416 24202299619416) (L 65147 8316179042037802 65147 65147)) (N (L 24874667657 16518487007296 24874667657 24874667657) (L 9816541705 17478939361332 9816541705 9816541705) (L 6489413298764681256 49355790 6489413298764681256 6489413298764681256) (L 220445 16792833550392 220445 220445)))) (N (N (N (L 83591 208177 15970885226576 83591) (L 31451858058 17344194476104 31451858058 31451858058) (L 31329718981 14180665039926 31329718981 31329718981) (L 8741766846058664 14313536380948 8741766846058664 8741766846058664)) (N (L 44906123 199017 44906123 44906123) (L 7664330261 6767790170073118 7664330261 7664330261) (L 8389164252632206 17488066179168 8389164252632206 8389164252632206) (L 34288819919 25549684792 34288819919 34288819919)) (N (L 41758343 14182426123294 41758343 41758343) (L 16255315509 6767928951204904 16255315509 16255315509) (L 49753 42012680 49753 49753) (L 8883537143515316 49891364 8883537143515316 8883537143515316)) (N (L 8034429471640226 16516876394548 8034429471640226 8034429471640226) (L 25954187961 17065547186220 25954187961 25954187961) (L 30724709 8315762698642444 30724709 30724709) (L 17419646130364 16241715602480 17419646130364 17419646130364))) (N (N (L 18098693 209815 31998401616 18098693) (L 25412589197 17344999782478 25412589197 25412589197) (L 61709003 13769690353728 61709003 61709003) (L 8812479994762410 16243336730644 8812479994762410 8812479994762410)) (N (L 73231 219505 73231 73231) (L 25414690453 8878989950086174 25414690453 25414690453) (L 32401366733 24738047544 32401366733 32401366733) (L 15195218481 15970877886544 15195218481 15195218481)) (N (L 21247108234 13216730873896 21247108234 21247108234) (L 31748649 13766469128232 31748649 31748649) (L 128733 15961199501320 128733 128733) (L 66973367 13080634876966 66973367 66973367)) (N (L 8104935117636742 14180682603574 8104935117636742 8104935117636742) (L 104131 8878992902876212 104131 104131) (L 64342725 11291506264078 64342725 64342725) (L 17557083503806 31993682992 17557083503806 17557083503806))) (N (N (L 18616839 211273 18616839 18616839) (L 29123111 34134096992 29123111 29123111) (L 5984586550283110412 17343110496320 5984586550283110412 5984586550283110412) (L 32408721069 22322110502 32408721069 32408721069)) (N (L 54870671 213919 54870671 54870671) (L 8597930794902676 8739764289181726 8597930794902676 8597930794902676) (L 64326293 29979923498 64326293 64326293) (L 64875251 11704335356964 64875251 64875251)) (N (L 25677344399 13217241782307 25677344399 25677344399) (L 17068248623272 8738116900775980 17068248623272 17068248623272) (L 113357 8383657542163468 113357 113357) (L 33481405113 12254897004586 33481405113 33481405113)) (N (L 7661177353 13769707917376 7661177353 7661177353) (L 27041351 8458292263163956 27041351 27041351) (L 8671741968485542 25270181902 8671741968485542 8671741968485542) (L 203021 25550742578 203021 203021))) (N (N (L 44372615 221527 44372615 44372615) (L 10703754299201576 11566103679006 10703754299201576 10703754299201576) (L 8318658068976780 16520084242508 8318658068976780 8318658068976780) (L 8460567284127916 16790411339818 8460567284127916 8460567284127916)) (N (L 12252775786643 11566096076830 12252775786643 12252775786643) (L 24878337687 6767241756432424 24878337687 24878337687) (L 36375 16795500062288 36375 36375) (L 34022484723 8597240898675748 34022484723 34022484723)) (N (L 91811 17477865604652 91811 91811) (L 25954184863 8879679023906860 25954184863 25954184863) (L 118501 22048425996 118501 118501) (L 66451187 14318928699434 66451187 66451187)) (N (L 31321313957 17068231525952 31321313957 31321313957) (L 14114132549 8883528388374580 14114132549 14114132549) (L 33481412297 11703824700436 33481412297 33481412297) (L 217375 16243346167864 217375 217375)))) (N (N (N (L 99979 212277 62486638 99979) (L 14642600491 14183643782220 14642600491 14642600491) (L 8177645701663940 16517131452470 8177645701663940 8177645701663940) (L 28628555 12943191204884 28628555 28628555)) (N (L 11803147 209257 11803147 11803147) (L 15717393941 12390737405982 15717393941 15717393941) (L 10892384841 8954180064049264 10892384841 10892384841) (L 17487022118118 16379973524536 17487022118118 17487022118118)) (N (L 6040073 26213924894 6040073 6040073) (L 14970409 8738253802859560 14970409 14970409) (L 111305 6485212726839304 111305 111305) (L 31780407 31718430756 31780407 31780407)) (N (L 85543 17341510121524 85543 85543) (L 13288409755808 8882977558814764 13288409755808 13288409755808) (L 28625477 24732790796 28625477 28625477) (L 17418838718652 14318368223280 17418838718652 17418838718652))) (N (N (L 43324037 217409 32005741676 43324037) (L 31859235493 32255041632 31859235493 31859235493) (L 8247326714725514 8950600208781376 8247326714725514 8247326714725514) (L 15195231789 31714236436 15195231789 15195231789)) (N (L 20725263 209269 20725263 20725263) (L 25415740069 7261196016713758 25415740069 25415740069) (L 63283919 26348660292 63283919 63283919) (L 12955629020815408 16248977021032 12955629020815408 12955629020815408)) (N (L 74496012 22573764643 74496012 74496012) (L 25952612009 8950871865464872 25952612009 25952612009) (L 114331 8175436989231112 114331 114331) (L 16271600185 8175441015762982 16271600185 16271600185)) (N (L 7661178405 24452826678 7661178405 7661178405) (L 11406618723124228 7261198969503796 11406618723124228 11406618723124228) (L 29151847 25543384078 29151847 29151847) (L 199555 15970863194160 199555 199555))) (N (N (L 43848327 211277 43848327 43848327) (L 29120015 17349571573872 29120015 29120015) (L 31863445133 8953348987871296 31863445133 31863445133) (L 34020383461 16377557605414 34020383461 34020383461)) (N (L 54870665 221565 54870665 54870665) (L 93751 16513910226974 93751 93751) (L 32805849236 49856048 32805849236 32805849236) (L 65922739 22860026916 65922739 65922739)) (N (L 7824008820894862 14044990838828 7824008820894862 7824008820894862) (L 82375722 7190141956287532 82375722 82375722) (L 48719 8313701114325004 48719 48719) (L 8777846451450040 14316489170986 8777846451450040 8777846451450040)) (N (L 14107828777 14044585826368 14107828777 14107828777) (L 60658375 14180396604468 60658375 60658375) (L 16267922985 12943189632014 16267922985 16267922985) (L 213273 16243344594994 213273 213273))) (N (N (L 52777609 221531 52777609 52777609) (L 30174771 8948396622106654 30174771 30174771) (L 14918915655 8953350598484044 14918915655 14918915655) (L 122479 49889328 122479 122479)) (N (L 27157 12391424747550 27157 27157) (L 25683644055 11842323765288 25683644055 25683644055) (L 111303 61980268 111303 111303) (L 34021435061 8175440747327524 34021435061 34021435061)) (N (L 5262036981152760836 13218341486644 5262036981152760836 5262036981152760836) (L 25819966622 13767005999148 25819966622 25819966622) (L 117411 6485625580573708 117411 117411) (L 129661 49370154 129661 129661)) (N (L 15967659052196 17480549957667 15967659052196 15967659052196) (L 5912387943877872708 7190830493237302 5912387943877872708 5912387943877872708) (L 32407669449 42018836 32407669449 32407669449) (L 202021 27965562936 202021 202021))))) (N (N (N (N (L 69253 214313 32797419576 69253) (L 23083 14183106911304 23083 23083) (L 28104298181 8950049110786102 28104298181 28104298181) (L 33483510473 8596276678510612 33483510473 33483510473)) (N (L 19667467 217441 19667467 19667467) (L 12531150963858 7189452882466846 12531150963858 12531150963858) (L 6020685853350202382 17344989544526 6020685853350202382 6020685853350202382) (L 33349227 31985818672 33349227 33349227)) (N (L 11795 13424767036446 11795 11795) (L 8668024526163094 6415947788740648 8668024526163094 8668024526163094) (L 126663 13075795155976 126663 126663) (L 65399525 14318927126564 65399525 65399525)) (N (L 23264053893 13770115026996 23264053893 23264053893) (L 98881 14041883908140 98881 98881) (L 124651 12250870472716 124651 124651) (L 26130208839772 49894442 26130208839772 26130208839772))) (N (N (L 3412485 219447 62487662 3412485) (L 14642600485 16520106008652 14642600485 14642600485) (L 8177645701662856 8882978900992054 8177645701662856 8177645701662856) (L 62248651 7331013663420436 62248651 62248651)) (N (L 9434640309031940 207213 9434640309031940 9434640309031940) (L 10840642020722708 6767927609027614 10840642020722708 10840642020722708) (L 15192072783 29980432396 15192072783 15192072783) (L 123505 31993184366 123505 123505)) (N (L 19253270423560 17343522076702 19253270423560 19253270423560) (L 16257413685 13216713310248 16257413685 16257413685) (L 63071 6485350165793800 63071 63071) (L 65400563 25276473382 65400563 65400563)) (N (L 13838863879 17480966798388 13838863879 13838863879) (L 25953398944 6767930561817652 25953398944 25953398944) (L 62247653 49879052 62247653 62247653) (L 13449173917031518 26355992624 13449173917031518 13449173917031518))) (N (N (L 43330181 200005 43330181 43330181) (L 16243074880652 33317503043 16243074880652 16243074880652) (L 10891856397 8950875086690368 10891856397 10891856397) (L 16806894125 25276006436 16806894125 16806894125)) (N (L 54345359 215971 54345359 54345359) (L 32931932821 8950045889560606 32931932821 32931932821) (L 16520780028104 29979920420 16520780028104 16520780028104) (L 16593399697616 64045172 16593399697616 16593399697616)) (N (L 38410927630 17343524698152 38410927630 38410927630) (L 33468803753 8742239532539944 33468803753 33468803753) (L 113245 49352712 113245 113245) (L 13237654830231608 49368102 13237654830231608 13237654830231608)) (N (L 14105727527 16518894641206 14105727527 14105727527) (L 52791941 8950048842350644 52791941 52791941) (L 61198023 42015758 61198023 61198023) (L 220075 61921328 220075 220075))) (N (N (L 6977933276680327 216399 6977933276680327 6977933276680327) (L 29647405 17488612752508 29647405 29647405) (L 31867640517 16519547371592 31867640517 31867640517) (L 32408705709 25277579306 32408705709 32408705709)) (N (L 27959302280 217471 27959302280 27959302280) (L 5588619149531696150 8882975679766558 5588619149531696150 5588619149531696150) (L 45591 14318369022008 45591 45591) (L 16807945781 14315683864612 16807945781 16807945781)) (N (L 18979 26217594924 18979 18979) (L 34007775917 8949360573836332 34007775917 34007775917) (L 114335 16239308101644 114335 114335) (L 32831083 12944002281514 32831083 32831083)) (N (L 24874667685 25795003968 24874667685 24874667685) (L 8106588688450694 16516863017012 8106588688450694 8106588688450694) (L 16267907625 25550724110 16267907625 16267907625) (L 215325 25550745656 215325 215325)))) (N (N (N (L 99973 201009 14320007159876 99973) (L 31452124834 26894712904 31452124834 31452124834) (L 31325523593 14043226085430 31325523593 31325523593) (L 8742248285587656 13079556412436 8742248285587656 8742248285587656)) (N (L 53287563 197987 53287563 53287563) (L 16654588003474 8878302755313694 16654588003474 16654588003474) (L 32132402831 17349552955488 32132402831 32132402831) (L 32409245391 16379168218162 32409245391 32409245391)) (N (L 14433815 13770109259806 14433815 14433815) (L 8739122741 8738116363905064 8739122741 8739122741) (L 111193 25543381000 111193 111193) (L 34021427893 16792828307492 34021427893 34021427893)) (N (L 24338844293 24201969716 24338844293 24338844293) (L 83919408 8739903607184428 83919408 83919408) (L 124579 16236615327756 124579 124579) (L 34021431997 31988440106 34021431997 34021431997))) (N (N (L 5511685 215355 8389851421921360 5511685) (L 25412589221 17482178690124 25412589221 25412589221) (L 20747787 8954172279420982 20747787 20747787) (L 62772907 15968190386196 62772907 62772907)) (N (L 53811845 215409 53811845 53811845) (L 24877819557 12528176360478 24877819557 24877819557) (L 15192072777 14313537183764 15192072777 15192072777) (L 15195742769 31993708654 15195742769 15195742769)) (N (L 19253279336456 12392097146920 19253279336456 19253279336456) (L 17068585 8950047231737896 17068585 17068585) (L 12182189159523402 12662652035080 12182189159523402 12182189159523402) (L 66973427 43540518 66973427 66973427)) (N (L 12529537205382 13770115551286 12529537205382 12529537205382) (L 38467 12531129150516 38467 38467) (L 64346853 31712139276 64346853 64346853) (L 34290392767 96304 34290392767 34290392767))) (N (N (L 69127 209221 69127 69127) (L 12867087 33855422531 12867087 12867087) (L 5984022775292528652 8951012525644864 5984022775292528652 5984022775292528652) (L 6561189211801688108 16239850215460 6561189211801688108 6561189211801688108)) (N (L 54861453 201607 54861453 54861453) (L 32930876053 8880226900676638 32930876053 32930876053) (L 56986261 43558438 56986261 56986261) (L 32408981712 7329778860313636 32408981712 32408981712)) (N (L 25677872783 13424502269996 25677872783 25677872783) (L 17068248624308 6415948325611564 17068248624308 17068248624308) (L 32815693 31174217736 32815693 32815693) (L 33485089513 31182082086 33485089513 33485089513)) (N (L 7663276581 17343528368182 7663276581 7663276581) (L 8036082504795268 8950598598168628 8036082504795268 8036082504795268) (L 62770855 8314938333350926 62770855 62770855) (L 206089 13081443332146 206089 206089))) (N (N (L 19141125 210263 19141125 19141125) (L 15179471401 6415121812836382 15179471401 15179471401) (L 8318658068976836 8742243827507272 8318658068976836 8318658068976836) (L 34019318445 15965777612842 34019318445 34019318445)) (N (L 40708755 42778691 40708755 40708755) (L 24878343847 8954169058195486 24878343847 24878343847) (L 48711 114364 48711 48711) (L 16807938613 6486178557617188 16807938613 16807938613)) (N (L 84643 17343525746732 84643 84643) (L 33873296044 13217250181164 33873296044 33873296044) (L 24202299617360 12941310052364 24202299617360 24202299617360) (L 63091 24740655146 63091 63091)) (N (L 31321313959 16518897262656 31321313959 31321313959) (L 14114132551 8742241143152692 14114132551 14114132551) (L 33483510503 16380774112270 33483510503 33483510503) (L 210207 49377336 210207 210207)))) (N (N (N (L 99975 197939 54622288 99975) (L 88621 17344202864712 88621 88621) (L 31325522569 8458429970553910 31325522569 31325522569) (L 8742248285573288 16237689069588 8742248285573288 8742248285573288)) (N (L 53302923 201065 53302923 53302923) (L 15718443571 7049265148880926 15718443571 15718443571) (L 8389164252630158 17488603052128 8389164252630158 8389164252630158) (L 34288293583 14318389207096 34288293583 34288293583)) (N (L 48053911 21231584798 48053911 48053911) (L 8739122729 7049403930012712 8739122729 8739122729) (L 31765065 5851894024521736 31765065 31765065) (L 126583 8177090014781476 126583 126583)) (N (L 8033879178167428 16518894116916 8033879178167428 8033879178167428) (L 25954187937 17340426141740 25954187937 25954187937) (L 27576901 23927481356 27576901 27576901) (L 17419646122172 46687280 17419646122172 17419646122172))) (N (N (L 18106885 211265 31736256616 18106885) (L 31859235499 17345008171086 31859235499 31859235499) (L 53843595 8458018995867712 53843595 53843595) (L 121453 49883156 121453 121453)) (N (L 8134155 199029 8134155 8134155) (L 24340417173 8949358694788126 24340417173 24340417173) (L 54894285 49889363 54894285 54894285) (L 15194169905 16245755795536 15194169905 15194169905)) (N (L 74459148 13426111840296 74459148 74459148) (L 25952612021 8950596987555880 25952612021 25952612021) (L 113307 35676168 113307 113307) (L 64868023 12944001232934 64868023 64868023)) (N (L 15829951136902 14182432414774 15829951136902 15829951136902) (L 100933 8949361647578164 100933 100933) (L 64342693 11703823127566 64342693 64342693) (L 17556546632894 32798992432 17556546632894 17556546632894))) (N (N (L 18619911 214345 18619911 18619911) (L 29123087 34124382275 29123087 29123087) (L 28105348805 17480549974080 28105348805 28105348805) (L 34019333837 12666705834022 34019333837 34019333837)) (N (L 42277513 215421 42277513 42277513) (L 8597655513548948 8880501778585630 8597655513548948 8597655513548948) (L 32806908100 49325616 32806908100 32806908100) (L 65923827 12942121653284 65923827 65923827)) (N (L 7821947101064334 13217267744812 7821947101064334 7821947101064334) (L 32269867 8878854390179884 32269867 32269867) (L 129757 5991532539160588 129757 129757) (L 17144231350488 12667215437866 17144231350488 17144231350488)) (N (L 14107824677 13769684059712 14107824677 14107824677) (L 27037191 8739767241971764 27037191 27037191) (L 119401 25538617358 119401 119401) (L 206093 16380515114034 206093 206093))) (N (N (L 52761223 210267 52761223 52761223) (L 91699 8455815409192990 91699 91699) (L 8318657665534092 17069842153548 8318657665534092 8318657665534092) (L 8882986311850156 44646442 8882986311850156 8882986311850156)) (N (L 76309 11841668929566 76309 76309) (L 33200369319 7048716735240232 33200369319 33200369319) (L 60951 54568528 60951 60951) (L 65399539 23933772836 65399539 65399539)) (N (L 84517 17480964701228 84517 84517) (L 34276212407 8950047768608812 34276212407 34276212407) (L 120549 8385306809617420 120549 120549) (L 66451179 15968196153386 66451179 66451179)) (N (L 31317117577 17068653080640 31317117577 31317117577) (L 10890807817 8953897133076532 10890807817 10890807817) (L 33481412265 21513658388 33481412265 33481412265) (L 218399 49901624 218399 218399)))) (N (N (N (L 83603 214325 64059508 83603) (L 6051088909 27405621283 6051088909 6051088909) (L 7614145052117128 17066889363510 7614145052117128 7614145052117128) (L 28628523 13080630158356 28628523 28628523)) (N (L 20191755 212331 20191755 20191755) (L 7664323093 8456640042919966 7664323093 7664323093) (L 13040393805 8954181137791096 13040393805 13040393805) (L 16524813913294 48316472 16524813913294 16524813913294)) (N (L 14954005 16518888349726 14954005 14954005) (L 16255315497 8949360036965416 16255315497 16255315497) (L 127705 12941309003784 127705 127705) (L 33353331 32792176676 33353331 33353331)) (N (L 14438951 17343527843892 14438951 14438951) (L 25953925304 8953346303516716 25953925304 25953925304) (L 28625445 16243066198028 28625445 28625445) (L 130687 15967641956400 130687 130687))) (N (N (L 51712645 219457 32811051116 51712645) (L 31855037069 32241664067 31855037069 31855037069) (L 105037 7262025213843520 105037 105037) (L 16805844557 32787982356 16805844557 16805844557)) (N (L 41754251 203659 41754251 41754251) (L 25415740053 13215371132958 25415740053 25415740053) (L 32401365705 26348666436 32401365705 32401365705) (L 32409246441 16386415975528 32409246441 32409246441)) (N (L 38141962252 22591356968 38141962252 38141962252) (L 33470902967 16515252404264 33470902967 33470902967) (L 128715 24731742216 128715 128715) (L 16271594041 24739606566 16271594041 16271594041)) (N (L 5513169417 26220216374 5513169417 5513169417) (L 53842629 13218323922996 53842629 53842629) (L 27577927 13490529536014 27577927 27577927) (L 201987 54566960 201987 201987))) (N (N (L 52236935 212301 52236935 52236935) (L 29117967 17487010528368 29117967 29117967) (L 31864494789 8883529998987328 31864494789 31864494789) (L 32408718029 43597862 32408718029 32408718029)) (N (L 21512132744 210303 21512132744 21512132744) (L 7664854567 17063668138014 7664854567 7664854567) (L 32806897812 27939086384 32806897812 32806897812) (L 17212950832818 12666410131492 17212950832818 17212950832818)) (N (L 7824008685366414 14182429793324 7824008685366414 7824008685366414) (L 42176373802 12530055408684 42176373802 42176373802) (L 65119 19900934156 65119 65119) (L 17144228196536 16240641859626 17144228196536 17144228196536)) (N (L 14105727497 14044996081728 14105727497 14105727497) (L 52792967 8458429702118452 52792967 52792967) (L 16267921993 12943994941454 16267921993 16267921993) (L 214297 49898546 214297 214297))) (N (N (L 13766479907972 207763 13766479907972 13766479907972) (L 5516420680164066322 6345027946043422 5516420680164066322 5516420680164066322) (L 6020685853485732934 8953900354302028 6020685853485732934 6020685853485732934) (L 17075330639 26348652592 17075330639 17075330639)) (N (L 47524499 12390729803806 47524499 47524499) (L 33201942183 8456091629279272 33201942183 33201942183) (L 126681 6483563459385352 126681 126681) (L 64349877 8597653215539236 64349877 64349877)) (N (L 5263725831013024772 13218316320820 5263725831013024772 5263725831013024772) (L 34141732534 8739491290320940 34141732534 34141732534) (L 120551 12942115361804 120551 120551) (L 26130210416748 14319197134890 26130210416748 26130210416748)) (N (L 15965644998792 17480559688768 15965644998792 15965644998792) (L 5911824443228325896 13218592358454 5911824443228325896 5911824443228325896) (L 32407669417 6274108103346196 32407669417 32407669417) (L 207141 8319479455993912 207141 207141))))) (N (N (N (N (L 71301 219433 31188416616 71301) (L 22027 26868748323 22027 22027) (L 31325523653 13768348176438 31325523653 31325523653) (L 33483510441 22050523156 33483510441 33483510441)) (N (L 37558923 218465 37558923 37558923) (L 16654588274338 11840981587998 16654588274338 16654588274338) (L 32132931275 17482429022286 32132931275 32132931275) (L 17074802255 81968 17074802255 17074802255)) (N (L 15895 13216058474526 15895 15895) (L 8668436978551958 6767791512250408 8668436978551958 8668436978551958) (L 102039 11703821554696 102039 102039) (L 33484556981 15968194580516 33484556981 33484556981)) (N (L 30781297317 14044992935988 30781297317 30781297317) (L 42966741040 8739766168229932 42966741040 42966741040) (L 120515 12663188905996 120515 120515) (L 34023009005 27961892906 34023009005 34023009005))) (N (N (L 5509637 220471 64060532 5509637) (L 14642600461 17069861826636 14642600461 14642600461) (L 104011 8953347645694006 104011 104011) (L 62248619 8597651068055572 62248619 62248619)) (N (L 45423243 209261 45423243 45423243) (L 10844765592773652 7049402587835422 10844765592773652 10844765592773652) (L 13040392777 11701391741966 13040392777 13040392777) (L 15195757161 96416 15195757161 15195757161)) (N (L 19253279337492 17480961031198 19253279337492 19253279337492) (L 14969385 8457466018824232 14969385 14969385) (L 42571 8174200038640648 42571 42571) (L 66974455 14315952300070 66974455 66974455)) (N (L 5299825683971458054 13218609922102 5299825683971458054 5299825683971458054) (L 99907 7049405540625460 99907 99907) (L 64344805 26343409676 64344805 64344805) (L 34291445487 31187849264 34291445487 34291445487))) (N (N (L 51718789 202053 51718789 51718789) (L 8316454338906252 33337176160 8316454338906252 8316454338906252) (L 14651005453 14182007217216 14651005453 14651005453) (L 15195216429 25544441892 15195216429 15195216429)) (N (L 14177456166022 219513 14177456166022 14177456166022) (L 25414683285 13765126950942 25414683285 25414683285) (L 42563 29980444708 42563 42563) (L 32408983784 11429457447972 32408983784 32408983784)) (N (L 19666394950670 17477338463272 19666394950670 19666394950670) (L 33470902953 8883526777761832 33470902953 33470902953) (L 25475661 49877000 25475661 25475661) (L 6777679273082794040 49892390 6777679273082794040 6777679273082794040)) (N (L 7661178377 17066900647990 7661178377 7661178377) (L 60136133 13768079740980 60136133 60136133) (L 61197991 5992632319232014 61197991 61197991) (L 198921 62446640 198921 198921))) (N (N (L 70153 218447 70153 70153) (L 17064489 17488621141116 17064489 17064489) (L 29715958413 17069305282632 29715958413 29715958413) (L 34019330765 25546014762 34019330765 34019330765)) (N (L 13380115 219519 13380115 13380115) (L 10915271776422934 8953344424468510 10915271776422934 10915271776422934) (L 42567 48277048 42567 42567) (L 16808995429 15964957597732 16808995429 16808995429)) (N (L 20003 17065558470700 20003 20003) (L 34006723245 7050091661656108 34006723245 34006723245) (L 12391577405141072 42014732 12391577405141072 12391577405141072) (L 64123 13081441234986 64123 64123)) (N (L 22726658697 26222837824 22726658697 22726658697) (L 102985 17066620928052 102985 102985) (L 6489131342348980264 15968188813326 6489131342348980264 6489131342348980264) (L 217373 14318932369464 217373 217373)))) (N (N (N (L 71303 203057 15969274613828 71303) (L 16103487915146 16519569137736 16103487915146 16103487915146) (L 31327621829 8458292531599414 31327621829 31327621829) (L 8742248285587624 8315214016566292 8742248285587624 8742248285587624)) (N (L 44899979 207203 44899979 44899979) (L 92725 8948671500015646 92725 92725) (L 8389164252632262 17486992433248 8389164252632262 8389164252632262) (L 34288819943 46743602 34288819943 34288819943)) (N (L 41758355 14039999596062 41758355 41758355) (L 7664855593 8878853853308968 7664855593 7664855593) (L 25473609 13490527963144 25473609 25473609) (L 66448053 49367076 66448053 66448053)) (N (L 30783396517 24184391220 30783396517 30783396517) (L 42966741040 8951009841290284 42966741040 42966741040) (L 8530729332999330 36724748 8530729332999330 8530729332999330) (L 34019326653 12668289180720 34019326653 34019326653))) (N (N (L 9705989 219451 31193092176 9705989) (L 23264578189 27700019278 23264578189 23264578189) (L 5948486421909898250 7191381591232576 5948486421909898250 5948486421909898250) (L 65918635 16792824113172 65918635 65918635)) (N (L 53828237 216433 53828237 53828237) (L 24877819541 8456777481874462 24877819541 24877819541) (L 11829658509416520 41985584 11829658509416520 11829658509416520) (L 15195230801 97440 15195230801 15195230801)) (N (L 41760403 13424501221416 41760403 41760403) (L 16257413673 7191378370007080 16257413673 16257413673) (L 114397 25268609032 114397 114397) (L 64874167 6486178826052646 64874167 64874167)) (N (L 15829951401634 14043243649078 15829951401634 15829951401634) (L 101059 8456780434664500 101059 101059) (L 62245573 31980575756 62245573 62245573) (L 17557085609182 27967135792 17557085609182 17557085609182))) (N (N (L 3936775 197959 3936775 3936775) (L 29123115 33874049120 29123115 29123115) (L 5984585725245949964 16518473629760 5984585725245949964 5984585725245949964) (L 34020383467 43073572 34020383467 34020383467)) (N (L 42278537 211325 42278537 42278537) (L 6627330676574356 8950595645378590 6627330676574356 6627330676574356) (L 64336533 22838796330 64336533 64336533) (L 32408457424 8174203796737060 32408457424 32408457424)) (N (L 25677346455 12530072972332 25677346455 25677346455) (L 17067308312744 6767792049121324 17067308312744 17067308312744) (L 47693 31711090696 47693 47693) (L 33485083321 8390120662685734 33485083321 33485083321)) (N (L 6587435529 17480967322678 6587435529 6587435529) (L 101959 7262023603230772 101959 101959) (L 64868007 12942115886094 64868007 64868007) (L 208137 8597655094587442 208137 208137))) (N (N (L 19157513 214359 19157513 19157513) (L 15183667757 6766965536346142 15183667757 15183667757) (L 7754883078391948 8953899817431112 7754883078391948 7754883078391948) (L 8882986311862476 16240655521834 8882986311862476 8882986311862476)) (N (L 47000211 11566088996382 47000211 47000211) (L 25684176551 6345029288220712 25684176551 25684176551) (L 61023 114366 61023 61023) (L 13096848487663668 12943195399204 13096848487663668 13096848487663668)) (N (L 85667 17477865592867 85667 85667) (L 33872505004 8457466555695148 33872505004 33872505004) (L 52837 13078749005836 52837 52837) (L 63083 25550738474 63083 63083)) (N (L 31317118601 17068231524387 31317118601 31317118601) (L 10890808841 8882978632556596 10890808841 10890808841) (L 32407670473 8389842563551246 32407670473 32407670473) (L 213279 13494567077944 213279 213279)))) (N (N (N (L 75403 207155 60913768 75403) (L 6588487205 17481633430600 6588487205 6588487205) (L 31329723081 8739904949361718 31329723081 31329723081) (L 8742248285049000 38821908 8742248285049000 8742248285049000)) (N (L 7118946179815563 202089 7118946179815563 7118946179815563) (L 7126927893 7190002638284830 7126927893 7126927893) (L 8389164117101710 8883536441438320 8389164117101710 8389164117101710) (L 34288291535 15967656661048 34288291535 34288291535)) (N (L 48049799 21918957598 48049799 48049799) (L 17068599 12529518537768 17068599 17068599) (L 45641 5992631513925640 45641 45641) (L 33354359 27960320036 33354359 33354359)) (N (L 8034428933981316 17066632212532 8034428933981316 8034428933981316) (L 25954185889 17477865619500 25954185889 25954185889) (L 27576869 13081433370636 27576869 27576869) (L 17419644025020 25281196080 17419644025020 17419644025020))) (N (N (L 37032581 213313 32004693096 37032581) (L 31855040141 17482447125582 31855040141 31855040141) (L 61710027 8739493974675520 61710027 61710027) (L 16806894187 8599300335509524 16806894187 16806894187)) (N (L 8134151 200053 8134151 8134151) (L 32930883237 7050089782607902 32930883237 32930883237) (L 32401366729 49889375 32401366729 32401366729) (L 12955629021876304 16383194750032 12955629021876304 12955629021876304)) (N (L 38141962252 14044989790248 38141962252 38141962252) (L 24878344873 14041347037224 24878344873 24878344873) (L 114379 12943993368584 114379 114379) (L 127609 13081440186406 127609 127609)) (N (L 86569 24452820003 86569 86569) (L 5840188786643076100 7050092735397940 5840188786643076100 5840188786643076100) (L 60132005 21512085518 60132005 60132005) (L 8989227831901374 97328 8989227831901374 8989227831901374))) (N (N (L 37556871 218441 37556871 37556871) (L 11292175 34142485600 11292175 11292175) (L 31863445189 8742242753765440 31863445189 31863445189) (L 34019333805 25276530726 34019333805 34019333805)) (N (L 54860425 217469 54860425 54860425) (L 8597930391455892 8739901728136222 8597930391455892 8597930391455892) (L 29584623764 58554416 29584623764 29584623764) (L 64349875 13079560606756 64349875 64349875)) (N (L 7824008820896918 13217242578988 7824008820896918 7824008820896918) (L 82338858 8949223134881836 82338858 82338858) (L 66435789 10189285632012 66435789 66435789) (L 17144231350456 25277521962 17144231350456 17144231350456)) (N (L 14103628297 13770118172736 14103628297 14103628297) (L 5876288089845695494 8880504731375668 5876288089845695494 5876288089845695494) (L 16270021223 16236883763214 16270021223 16270021223) (L 214291 16792831977522 214291 214291))) (N (N (L 44372613 212315 44372613 44372613) (L 14445107 8737290388000798 14445107 14445107) (L 8318658068973708 17344721109068 8318658068973708 8318658068973708) (L 8882779749193900 24738033712 8882779749193900 8882779749193900)) (N (L 10771 13423424854046 10771 10771) (L 25683650215 7189454224644136 25683650215 25683650215) (L 6165082517612825622 16386402865235 6165082517612825622 6165082517612825622) (L 33484564149 12944000708644 33484564149 33484564149)) (N (L 7125357093 12531146714164 7125357093 7125357093) (L 34276212383 7191378906877996 34276212383 34276212383) (L 124645 11701114131468 124645 124645) (L 66975475 16243074062378 66975475 66975475)) (N (L 31321313929 17343120734272 31321313929 31321313929) (L 14112033289 8954172010985524 14112033289 14112033289) (L 31333388969 25274951700 31333388969 31333388969) (L 220447 8177092699136056 220447 220447)))) (N (N (N (L 99987 210231 60914792 99987) (L 14641550885 27423195212 14641550885 14641550885) (L 8177095005538440 17341768319030 8177095005538440 8177095005538440) (L 6525512327493358634 8597238751192084 6525512327493358634 6525512327493358634)) (N (L 11803141 199021 11803141 11803141) (L 15718443557 8738115021727774 15718443557 15718443557) (L 15187877453 21510530568 15187877453 15187877453) (L 17487022118094 49903776 17487022118094 17487022118094)) (N (L 14953993 17064349200414 14953993 14953993) (L 31748663 7050091124785192 31748663 31748663) (L 65385161 8174062599686152 65385161 65385161) (L 33353319 11704603792422 33353319 33353319)) (N (L 14437895 17478939338787 14437895 14437895) (L 13288409755808 8883527314632748 13288409755808 13288409755808) (L 30722629 49354764 30722629 30722629) (L 26267917806686 16242520911920 26267917806686 26267917806686))) (N (N (L 39131781 220481 39131781 39131781) (L 12942525941900 32263430240 12942525941900 12942525941900) (L 14651005515 14044568262720 14651005515 14651005515) (L 16806894181 11704364717092 16806894181 16806894181)) (N (L 54337163 211321 54337163 54337163) (L 32932983477 8457464676646942 32932983477 32932983477) (L 54893257 27959273040 54893257 54893257) (L 32409246417 60899432 32409246417 32409246417)) (N (L 38141962252 22573778472 38141962252 38141962252) (L 33468804777 17065010315304 33468804777 33468804777) (L 104091 13494286059528 104091 104091) (L 16271069753 25550736422 16271069753 16271069753)) (N (L 14103629349 16517131430947 14103629349 14103629349) (L 30789702341 8457467629436980 30789702341 30789702341) (L 27577895 15964430716942 27577895 27577895) (L 205711 16386402865200 205711 205711))) (N (N (L 43851399 210255 43851399 43851399) (L 20759735454734 17350645315704 20759735454734 20759735454734) (L 28105345677 8953898743689280 28105345677 28105345677) (L 32408717997 22858981418 32408717997 32408717997)) (N (L 27954583688 211867 27954583688 27954583688) (L 10911011033336854 17338547093534 10911011033336854 10911011033336854) (L 45651 114224 45651 45651) (L 125557 25275949092 125557 125557)) (N (L 50676383 23110637603 50676383 50676383) (L 42176373802 8456779360922668 42176373802 42176373802) (L 48671 11291505739788 48671 48671) (L 17143959761080 44589098 17143959761080 17143959761080)) (N (L 14107824649 14182435036224 14107824649 14107824649) (L 60661447 8739904680926260 60661447 60661447) (L 16270021193 7331012858114062 16270021193 16270021193) (L 218393 31185227826 218393 218393))) (N (N (L 71179 211297 71179 71179) (L 24609384083 6415396690745374 24609384083 24609384083) (L 6020121941324106766 8954175232211020 6020121941324106766 6020121941324106766) (L 33350255 27959271472 33350255 33350255)) (N (L 47524485 12528165340702 47524485 47524485) (L 6697699689188502 8737566608087080 6697699689188502 6697699689188502) (L 111255 18826139656 111255 111255) (L 34022484709 24739082276 34022484709 34022484709)) (N (L 5263726380768838660 13426114986036 5263726380768838660 5263726380768838660) (L 17480567057566 8880228779724844 17480567057566 17480567057566) (L 124647 13079554315276 124647 124647) (L 26130210416732 15968464588842 26130210416732 26130210416732)) (N (L 15967659052168 17480549959232 15967659052168 15967659052168) (L 5912387942937561096 8457467897872438 5912387942937561096 5912387942937561096) (L 33481411273 6485214337452052 33481411273 33481411273) (L 208165 31186800696 208165 208165))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (packedGroup 6 0x891a31e1c286f613586721b49f598cbcb823938d162fc8b1e1bd85d636e63230778509891e2c23938a3a3ac86163aa870a49492568c786f21a4a3228918a8a57d8ab28caca268c9e2ba2b5624749592528b08e4e28e8eaa3ac870a26c89aa15e855e2d48dba891632349592528b08e4e28e8eaa8bec70a2998ee23bb89aa1b68b52891e2468be631f2b18f623da8a663bc8eee2e089aa2d48b1d8c6c2728c5e22a3ed6207083a2060a16313834824d8c3c20e899630b08987ba28563072fca2458c0cfda46f906a1c661832e08b4a86062ff13b9fb18bed5fa8be95e58b0e2c257d62fb1359f598b0e2fa2a4a2c18beca262ac8ad644091a6468a2c236fa2e58bdcdee3838b1d8bcc4d61c762df3938ac63798dfe3b8a2dd3facfea1ac911241762ef37b8e0e8b662eb44091a6468a2e73b38efd8b8c4ee7e962df3d7a2db3458d1e2c762d718885c58b1caba8b162d346f90fd894caba89462cf2b286e68b2c22a0ab62c72b590fe46fa2533f691ba894627f2aea27d8b0ce0258062572a8a2558afc26205e82a9413d08241362bb1c5a2b7443911241e62b30938fb246fa2af3f682858aaca3e3028eb98a9d0fe8a8d1be46e629f3028d9d8a6caae3308f2d8a5caba3908f3d8a4cc0a366628f2898ad58a2cf3e8a1d1ba46f906a1c5628333f8f4189fca92883a26246889c646991022b5627b3b3a2772af821a13b86b241591a63f7828589cc7b2211626f83a8efd89ad1a646862672af8285898caba3b1a20e3cfa25f468a25b46991c1895caba3b1a20e46891a63f791c2894c28627a8f3d893cb823d7624b3bf8ad683ae0ea46862473938ac62f68b1e3bc8d163d76243382a23f2f48b1d88ecde637f8b1d88dd1123fa62333958eb188be0ee09c622b4698fc5889ca123ac62234439112463621f82b8716886cfda885d1be41a62132b18e4e3d8620f3b18efd882e0ae881c272880cfda87fd1be3f061fb2aaa1f728e89b187cce4e87bce1287aca3a3ac61e709882ad0bec06a0be61e32a9877a26b61df1988a3209561db045a11d875cba22e78a15874cc5a34d61cf3998f613e1c2de2e88f85078cb0a2c481e214561cb4638fbf4448fbd871cb4a30744672d38c1d108c2e204584661086157313811611b84213fce1563fc617b2e3a179870c1262a161bf28f8a1523bcb9a31688ee0da61bb313841986bc2e686b61b72d98e2586ccb8234d61af077857284961ab395a1a728f8c163ad61a3047841d867c7522248775425d0fa425619b22d88d62a16197077807e0804c973538c95864c7ba01047731d48771863c2e62be8b0a0da8022146618b0b9801e00b836a2bf8519325cc32325618728d8a15860cd7a308517730e8b3a3254f8703183653afcf8645d4eaf3ab89fa3af512f45e912d85fcc42338617b02f83693e8d19a3e8617746f917d3dccf7200161732d88ce185bcc5e2a1616b0b6808a1638331859ca3626c616323288ae2a1502b46590293cdca7a2394f273c98a663cd51730318a15454cb8230750931d487763788f7f424915245c4f770738da20b590864248f763df902a45c84fa18f8ddd857c2da02084720c8615b02f8361855d19a40661530d6835e0078afa10961230b6a12133cc2da33c514f3e1914d400d196400614f0b680922db832d44fd13e32651232b88f864484c4b3118c4a2a1614b08b860d850c006377a1423dc614740aa143465916984fcc4e107613b1d780922db879984dca3a26d40030b5839216e8001212caa62364003212800213e48ef007841d238c8ee29888e184cc86a2394fab43e8fa9423d17a423612f0b680922db8329451d1463fdd17a3fd612b318812a108612736b8515848cb6a36b85160048331847cc5a1074cf3142850e0048aee0cc4ceb33a8aea33c611b46f8fd9845cb8230661132d78f21843c28e27b8fe246290dd716de0e1519c59842cb1e3488ce5841c11e3138425564c71e538d186462907130bcc2e53895962f0959130bcc2e53b8bbe53a4c2f2f18bca5714c2b30b8ae630a5a3f0e2837268f60e32b0a0e1209c8262038a15840cc5a34e5ffb317841d357cd5e35a8d667fe4d5f7ce8d5e7cf60ff82f82ba83ec2620104bd71ed87ba0da484b2df834d20fc84a27d883d2f4cc563148a852b7cbd62b78bd183dc26204b60f32a5826e2b4a0ef3f1a0eb4699101839c85222650cf21c892d3d4cac62858f522a14f8b3e290cd258cac21ec88622588921838c7b224a60df21888d9836cdb614560d76919a5a0e49a65350cc5a1094d3f3508afa34f60d33f691be3ec60cf3998701832cabe3b5828a831cf3e830cfea44491cd435c126108495f1fa876e257908a46690d582fc21e09782b982ecb4e30660b7192871582cccaa3338b1d82bcabe82360ab32b8cd22c760a7186a0a313b85c5827c4ee153609b4cc932e2c7609728c863e3a2609382498021889781824c64618b9761823c21a0a1608b2898acd821c1120468a85820cb122ba808a0cc607f0b282f9) (packedGroup 6 0x92fc65e92f64c3445907e1c860b72aca3fa8ada0b592fcab28fe910e444907a91a515f458915d889c9fe88964bb2ab8cc23c864b73948bda3aa64b32858eaa30287c992bc2168e264ab2ab8f21929c78626a64a38eb8fba46291068ea63af093825607a81f6037969e5b3a1fb2aaa167387a165835ce028eb43bf79483be835503f390833a0858a26173903e46f8fb209381ea07d969e381a1f9927c65e91a649b0ce85cd922c96e838646b133871d405d162405645f08585ca0e582558a2cece891ce2e0a1621b19895fd581ce2e3b194d1580ce8a180c60246855ff08395fb1c5a21a89955f789a906d57ccaa207d95ef8b0a31609355eb08395e73b582872ae8285578ca3291a55df2ae8ed6198a459534caba8a2525736f8f29494d4d2578a24657f925249595f62ac8a2257995de1ca873292296062b18e668798f6a3d8960233d8a663b08a928928ad636f90fe44091be46990be43a8fc6468a45e3c089fe28d827209d860e57a81ea2e689ba8d4878e57b8c86220894e57e8a5a34989ce23e95f1904d1be3cfd1ba3cf55df57895e689195fe57da48a58186ea87996022a48a222ac8ad644091a6468a0c6577866a3b38fc63998ac609ca24a07a8dbe16ca12e90489b9925cdfa3888b1d924c1fe07e8041923cdd2892648b57da24657fa3bf2888ab22a58ad643f91be46e8e2e8ef64872ef8801920ca0e282860591fcaaa3cc647b2188a8591dc5b217685ad91ccdf22c7646f2ac8a923b1a3e991ac24e8728e89919cfc209d4603469918117fc5fe2848601918cfd244491b1831cece3748efd0a1e0c60a161e7399a40d534d5f689195fe2888ab22a58ad643f91be3f6a1e6534820e0a1645f5788e661baa40e5808ece3bf827207a8dbe2b189b2904ca663d8640f2b1a411879d5e689195fe2888ab22a58ad644091a64688fc643f91be43a90be57892524958aca08a86e60ada2ca059a40e5808ece3c08efe09c827636f8dd207a95de19a89b226e89fa28d860e57a80be879879257b894e2208a5a06289ce23f95f1903d5e2579a2ce2a0a24657f8a222ac8a962b591024698fc690382711cfc66a1cf645b38ba289915cfc6469a45341b8715913e2161c664472aca445912c1ea09c55e789195fe57d8ab2579a4478fea443443911241ea43f19887158b2ca6a297a2c990ecab288ba3f990dd1a690ccfc609c626338ba261892cab22888a92892642f171a42b1aca427410a4234699055907d1be40f5f9b13b9f9985de17640f641b8a8917d436d1be43689ed905ce5a3988b1d901cdbe3a2507f420907d8f8d1ca432d1624326327330898223955e3578a3e28c982be90164133b88f61903c1f657786c6902ce1e2aa8f298f8d5e28f8a40790194d1900cabe900640790195f58decabe8de64072afa24657f8a22900ca962b590fe46f8fda82363ff387a3ad828ce36189a0a18feca222a58ad58fdcc862efa0698fccaba3cf63ef2ac8e363b5a3eb3cfa2a62b563e38c9a3e2581a3e71bb9d5d8c9d5f6578a24657f95e618c8ab22888a968c963e357895f62aea24657f8a222a58ad643f91be46e8aba89195fe38da3bd8f7c4ee1ac63db28aa3d72ef8e918f4ccea74162832aea2812b3ca1e2568acd8f3c18a25863cb3b98f298f1c97624a63c327888018a5ced68a5634f2fca3ba2c762c307d8271891d5f62a5a2465818aba8a390fe46f91ba8f0a34e8b0a1e98f0e2465818aba38aa3bf3b58f3d8eecc9e3ba8f21894cb560c961ff3b1827287fa2518edcaca1b9a1e602b82b5879caca1b9a2ce879a3b309780418decec68dea08d8ebcaaa26c63ab2a5a28d8e9ced68e763a32ae8cfe135871a41a91be3f691ba0a189ea3d1639f2aea39d8abe2ae8a34fef4208fed8e7d0fe44391be444905246e907a1ad8f428e6c49e1c6637718ba3758e5ca823ca63931cca38f1cba0158dad18a411634f8daa34e19e95e2085861689196062ae95f68e2ca96289a28e093a387441a3834628fb98dfce523928b1d8dee0c28a563773b5a2858dcc9ee3ec91be436636f46fa36d8a1e2868a5621788591b98dbd06a1c4636b5798616891960657da32b2ae8a968ca6367349891d8d8cac61bb82ae2a08f618acc2168ac635f2ac8ad28abd0fe46f820e8ab62d38b48fd98acca262aca2b18d4cef23bb8b1d891e35289195e6393a2c24948a3a3ac868619e95de57884ee8d8a35e1cb87266fb635f2b18f628d78eee143636389195e619e95e21a195de13b8e4e494a3628c8872e8d7636389195e639392521a1867a57795e213ba3228d78726744635f2b18f627e98ee21b7635b01f820200b81618d5ceee36e635389195e6393a2c287aa34f1a181f6577634b12d9f558d1c18a24863432a989b18cfc77a26a633b25a8862237633741ea2360a2633321388e98cbc13209d631f3218f098bed11244362478b08e4e28e8eaa49492568be9256494a2c23938a3a3aa8eb2891a31e1c28ac63d7a32e57e9256494a2c23938a3a3aa8eb2)) (q (packedGroup 6 0x83a289823ca3219980de2f282568728e9118ace2e3b18aa23748e8a46091a64688efd138e36e28e925240fa36e823865a3b8862a8ff9722138870e41a91be3f68e4e8c3950e8738e022aaa0d63ac8f2a948c57a1a4636f40f9252196a08e8ffa522138872241c918a461906a46f8fda5c99252138865a3b88bc228c8e9227aa2667d0a36e1a8652318a97228ffd03e4948ab219684ce8ff64e7250a525894c2da89464c33818eb1823d25240f865a40f925218aa08e930972e3b5a4e593ec1ea09164e75c884e21c394d241c89ea271918a3eea521930c65a2aca32a5ce84e28ffe4c28ea608f196a08e8ff8a3695a64df36f824e936c1ea26c64d73ba8ee62c7464325a88d918ac64228e862942ad18a42a529b93e8ead37fe386091464318aa4d63938642302a5b5190d25240f862a935a4da3b88e4e2b18f5e18586423ac8e063798dfe4a5929a8b664db935862a3b88e4e2b18f5e3498d1e884a4da873a58e0b086d274885e21758a161d887ca009a4e5936c62a9358e4e9368eaa3ae8e061a464db18aa4d63b88e4e2b18f5e35ea4da3818aaa3c864db1b486927f664d718a903e494a4da302865a935972e937a5ba5ae64d71968c0a8caa5ba93596c996ece5696dce023aa64d730282163808eaa38aa4d595cccb695c64db18a903e494865a936903e18aa5b6494643346981ea90c65b719696f6037a0d607a8246967cfba46290721c564db2a5a32a5c080de83581ea8cd465f07a85a918ac62a28d865d92fe52a1c3636f873950d3f5d0823f563378c6824518ad03e494865a8238ee218a97268cda1ce936462b8238ee21968ab22a5a4be18aa56e8db462b3b8a1ce18a906e4698fc68b096a6387a4f5823c65a823a3ff5cba45a5c9608f196a08e5d0a39f289a39d823ca962aca3fa91691024698fc609ca2c207aa3fe5ab465f494903e196a59e197a08e5bd950e28b80de083a5b3095a5af834a265823cee292fa08e5be659f494903e196a5ae3b8a1ce9679726936d6ba38da4d9967e08e96796f996bd25240f865f95a865e5bd656b196a56a8ca974195acab2288a3fa8e7910e4419702444918a0378bca4638fba94ce53209563375438ee22b1a33695a65733278b1d8dbe5723f684ce8db659f2aca3fa443911241ea59d8cdcabe349971613381768cd65ab24d9709969c57a1b465a337d8e1a8b6645b2ae8ed6916465f5c9972e2f28a2a197a411927ce9245f8f3f46f8aba3cf608f2ac8a1e9278e2a823865e8fe8bca8f3608f9278e662ac96c296995168238fda46f90fe95ba5a1969e59e41e9112443a54e968649f2b18ab23d78d2696890fe44391be4448fda41ea59e873a49e95cd51695c9719968ca1e2a58ab28fe8ad22509719967e49e18ad6c218aa4698e7ca962ac8ed68e78ad58f3e2223a4503f40f96d98ebc64e5a763673ec91bb46f91ba8a5503f8d98a3a494a36640f96de96496ea3b88e4e96796ce8eb96b2873a58e0b086d21349cf18ebca262a58ab218d82168eb8fb23ee91be4628fda441a0ae8229502255894a5b4a3ce5b5659f2898a962ac80de2568bc6822910244191a64628fc642a8fba8b088025a789e6381a3ae1858eb1964cab28eaa57b43f91be46ea2df3b5a28140fd03e5ba8a3a3b88e4e4ac92aa8b7a212289a5923ac86f6185a57940fd03e5ac8a3a964659b2a58ab288ba089965ccc23c965933958a96963969e8b0864e07d8fc64698fb60918e020378eaa30296cd963ce5638186723ac503f18d903d896ce4295fa54a415e25a415658b2a5a5873b5a2c78b189ca960c9c60a1657f3b5a3dd8d9d2525b8a3665b664132ae8ed638b8e92904917d8d9c66628ca3be5baa57e5b7a57a8d9950195fcab21998a322f0a3aa4439106444918a4638fba3a489ea8eb657b3b88a962aca1ce5ac82168eb8fb63ee91a64628fc6441a2c22b4969e95d96d224ea54e5b565772ab8cc23878f218cccd6e23e8c6a8cc657305d828995bcac6349a56b3d78f6639986f5959ca223b5a2c58d1caca1ec89728d1656318ea55f38d8e91956c18a5b565574698fc609d61cf2b286f2873655304c88a1953caca349818a3d78a0a8f1654b3b5a3f1951c9322b292aa4ac894e25096d25b58cc206288620aa8922239825e09887c2950c15a01063eb3b58aba8fa653f26aa33e1e18ce594ec1f6933872194de52e1c3653327a8e9194bc27294ae22a41b50473f8918a411a4998cde3361c365271e88801948c24e947c1ea946ca3a83565170b685a1944ce4e3ac650f255895a25296d25b389625b564ef168a4ee169650b40b8f8300190fa3e065072a5a2af2afa2ad847c2e28476503083824d93fc13206f64fb35e8f2593dcaaa93ce44a26c64ef0228329928c13209b63672888abe0838666928613f1eca36542fd1be42f425b0b8a13d091c25a272824593ae2a245564e7393a2de938ceaa8d5a305937ce42936c216935c33a91a85ce9079069934ca4609c64cf093a4cb8e09071931c9ca27185cd) (packedGroup 6 0x40f96e62a884e228e96da98b910642aa382200880680a89e61da86e20928e128cc63fb03ea3ef01c807a26b63c708b80ba28563b725696d987fc78e26a5e2f40f96e678ba1fe261897e8ebd6de8d7e5fe5b461ff78b84e228e92525b6a1fe302a35e033a3aa75f9d72441a3828eb96d224e96d61ec883684b9c9e0e89d0d8ebca3a878a33e8e2c1ea384a3ae091635f5b6925220fa6021de96d65b4893a688a62675961ff5b6903e13896de8d79d725b7895694396d2064a1fd8d7d6da28e9d72255894a5b496d61de87b220e5e2f40f96e62a884e228e9e2e24c898625c897e5b796d65b496da2148c8698b910288a90b289a88961da8f023c2a4d28d3cdbe8ccc1ea26d5e2f1388a3a40f92aa4ac9e2e3028d9a3678c428cc8cee1dea33e20d8dea1ed8b1d8cccb5a2d78eaa282883578bc2c25b6903e5b996de78ba55a06aa1fe5b4a30b33aa60578bd6de40f96e62a884e228e92525b682c2956a3aa983910242ca1ba2ff9f7a0e783b278b9ff60ca832684b858602289b5890c84620fa6021e7877a5b596d2214893a34488f9881c22201061ff2a9877a8cf88e22378b5a2198ce186ec83e980876a1dea5f9867cab68cc615318da45d84fcbda8d3610b37aa24183fc64694e60f3310a109257c7522575a3f953a56d46fc22a8ed51a72a8a1fd466cab28e251972afa205424cb3e4244f7714a8f75462caca83f51872aca0f145ece42926516f289a35d458ca228fb51432a8a2c144ec96e84f51372b0a3c50becb460be511f2a8a20d446cab28fe51132b2a30943ec2e28544c972c88c9543dc2e286e50f32cda19d23bc2e223b50830e19a3d0a2cabe0a24adb2ac8ad913ec2d613e476f1d4876d1ddc7521dd43030b2830123fcab623f428f2af828d3d0caba3d04f4b2ae8f49242cab624249072ad890523ecab623e49032ad89010bfc2ca0bf42f70b282f5418d08241850df44490dd3ebd1123eb4fd34448fd142bd11242b400745e80053e5d17a3e550ef466916d422d19a42250eb4669141404d162404509f462909d074d18a074500b462900942ed18a461503b462903930fd1a630f50a346990a142cd1a642e50374699035419d1be42c505346f90513ded0663de50e74199135426d066426485f43e885d3e6d0fa3e64ae34658ae11ebd1961eb4f734658f7130fd13a30f4ae34468ae1438d11e2b84a5b43d8a59437d0f229650b343a8a59428d0ee29649ef43989ed427d0de27b4faf43889ed217d0b221747af42787ad3ded0a21eb41d33eb81d1001cf7a001663338b95e50d3c2ce0d34acf2ac8acd98bca262b4cab22b4633f28d8aa68cf4f472ae8f45825ce3682565db2aaa5d9893cac689363230b9a32185ec2de85e61a30b8a1a186ac67e86a615b0b7a159876c2e287661070b8a105849c2e6849612315ba1212f5c2de2f5662b2e6a1017fec2e27fe50cf2b090cd836c2e68364d430b88d410ccc2da0cc432f0b6832d435c2e243543270b683250cac2da0ca43230b683210d9c2de0d9436b0b78369105c2e210543630b783610d7c2de0d7435b0b7835921dc76621d479b1d78799248cac224847cb1d887c9109c2e2109441b0b88419107c2e210749272b08925247cac2247492b2b0892924bcac224b4f6f2b18f6d3d7cac63d74f672b18f65145c2e6145451b0b98519144c2e6144450b0b98509143c2e614342b72b282b50aacaca0aa42af2b282ad0accaca0ac4f632b18f613dacac63da62133b8a211879c6ea8796357396a355855c2e2855612b0b8a12982fcaca82f66272ea83ae20fa12e72466232ea8ead987ceb23aba4b6392a34d986ca3e3028eb5985cef23bb8d1e8c1a2f63ab42bb2b282b996fe5be0935d3333a8c8674c66131ed8a158bbce4e3aaa2ee3d7660f5b796e66a5897e982d6d233a8c866a76607321a06197de6025b58846210897e1daa5f65b466031ec897221165ff33a8c86760655b252a55a94365fb5b496d697dcc86214889597cc216822ca262ac82568e1a08997bc86223965eb28fa5e73028ea9978c0ce09465df08585cd976ce16929624f398a24d975ce1637ca2d9974ce2e38d96ea5aca5cf3b8a1cd79cc33a79c65cb327a415971cac21ec8a15970c5421519ded919e4223f762bf2b2a2bd3f6cfda46fa46592bcab218da4ad96fc2165ac65bb2a8a2e52b5caa22ac8ad64408fc74698fc68a3caa209c51a33ac8eba37ba305138c4e25b98aa249496e24688a365b696ce443cab28a38fbb4439106444918a4638fba94c63ab2aca3a9468d6e228c925219984e25b996da2aca3aa4439106444918a4638fba94c96ce46896de2f08e9227aa38a07a86da87896d233a8c8680c51a313896e65b896da2aca3aa44091a6494910e444918e441918a3eea5325b391a23f190fe46f90ea2a889861b68ece09c82763c081ea87896d2220888e6748a5996dc17a060804194cca3219980de2f2a53195ad17e8ffd1be3f6a0ad429ca5a42991be43a636f2ac8ad58a2cece89260d7))) (q (q (packedGroup 6 0x5ea491989e1ba441a38242e910242c90fe42f8a9628ca16609389e627a8e8a3a48dbe2ea8bbe98996ce1da8a368cfa6025b496d6214889635388f9859caaa28c81ea07da49a5a7a1665b366272ea8bbe20f96cd988c19e03b9189983c6da80a660b19b9ff5852c3528526607045816197ce5f23a065ff08da28d93fd10242c90fe42f8a36304a602878884620f96d65b4879e1da885223f889a059a4fd96fcdbe825649b42ea49a96f876a36f89b997ec0922db833197cc9e21fd65bf2ef8e9594ee11a43f8ad9926d0aa42e8bbe1fd89e23a4645f28c8ad98e2cee23d7635f9758f5d8c2c85223e40bb02e96d96efcfb61b8e22a45040bb1b89bbe06d80ba2a58a2686e9102441a22a42aa3828c2a31f28e80ae07a81f622b969e2a98e1226d876a92696ce84e88062ea840186eca9698b5bbf5b686e26ef80ba289a62e440910688a90aa8e0a1ba8c2e38a09261bb6efa62e44190aa28986e202e8a3a02b81ea07d88ae5a78a6238489b61daa1ba5b387fa1e787a26a596d6067892186ec0f630588462828eb51b8dbbe02e80ae185867e5ac821682296d902ed6da1b880ba0338a3a02b8a96289a62e440910688aa3828c2a45e86e8c0e26184028b0969e38483168d7a4f986eca262a5a62e441a382440a30a5b4a26a28e80ae5b7a31e9268eae300a53a9468aaa86e653b2a5a62e440a22a8a396e593ec9aa26c81fe1e6649b3058ead8c7ca9636f8e028c796e58e2c0ae27982165aca2c28a3969e5b98e122aaa1aa8e296cd917c6e202e8a262a5a62e441a3828c290aa440a22a28e8aa625f896a5b396d61e8a2c25a78e1226a876a98887f58e2ca3a395a2c25a78e1226a8eb61da8baa1fd630b02b861619fa5bd02ec0ce28e80ae07a81f622ba51a5a78a8a2a98e121a296da26da62e1da910242ca26a8c28c0e26180b98c2d6d25b996de321a2ef2258a563c046e35b68a261b861bb8f189a91b8c6e26ef80ce28e80ae98b82c243f8aca42fa2ee86e8c0e8c2823e08596b219f8e5671284023ad808a3848e0a0cc630b02ba1ba30386e20b08aca6efa62e43f90be8bb91068e080ce0938616100a30a84e86166efa62e440a22a28ea2c25a78e1226aa35f3ad8aaa38a8e4e8d7630b28e88462828eb986ec6e20b08aca6efa62e43f90be44090b28bb80ce28e80ae5b7a30a08f82165ac867e3959c4a8e2a1ba3808aaa26a8eb62d4a3c702387998c2c6e20b08aca6efa62e43f90be8bb91068e0824e02b80ce6efa62e44090b25b7861686e96ce1b882c25b4a30a1e787d61e896d6062892206f884e04c88998c2c0ae6efa62e44090b25b7861686e96ce44190aa88a96d228ea2c25a78e123ab8baa1fd876a26a8aaa8c296e586eca3a305884686e8a0a5b98e023ad62ef0338a3a02b92aa4ac81ea07d824222ba51a5a78a66384868a26da38a303a2ee10096ea890a1398e2d6e65b496de33a8c867fc46e36ef80ce02b8fa65b38a2e1b85bbf2a596d91b8d6da02b80ce3e996ce03680d62a988ae21e92ae4a9a62e0b090fe42f9e2e8e2823e085820a5ac867e39586e26ef9186040800700181498e2c0ae3e996ce0b09e2e98b91068e090aa440a22a2a988ae28e824e8b0969e38489aa1da87f62ea86163848ead8d7d6ea91b96e578bc79e1e896d60629bf32188921688ce023ab598333f8f4540fcc6a2394fa71de84e122bca3a07a81f691789b11b8c166062829a5b5890633d8d123da96e9138cc1620f40070018fa509fe0f236640bb84e840102bd03e5b98aa21388a3a4949e2e5b380de28b80ae24c80ba25d96d65b687a298ba56e44196b242aa38239588022ea8eba185867209181f65a740bb1b8903e49484e25b98aa278b96ce03780ae28b96de2f188ae1daa4fa8d740af4949e2e5b380de40f96e62a884e228e96da660894225396d65b48aa621880ae237a38a26b81323ed81ea88a827d02bc6e25b69e2e5b3998225096d625396d22189252037879268980fa02b80ba24859831b896da4949e2e5b380de40f96e62a884e228e9982688a56e5ac8e568f180fa01c807a9269bf11b8de2e5b38a2e49480de40f96e62a884e21b88932069a53a25d89825b596d25b682c221487a298b90fe44190be42aa38223e87fa1daa38a29aa56e5ac822a0ae86f234496e995bc63697c653b1b881b678b96ce28b9252037903e5b98aa213896de2f188ae1daa60a93ec9322a9a38a5b6a382441a62d22bc93220190aa4418ad25b646e378b96ce40f96e61b888ae5b682c2250894e5b596d206288622498cf634996ea3b1a3aa43fa3b78a88f4122bc6e278b96ce28b9252037903e5b98aa2138a3b606796da98b910642aa38222b8baa20088061e787a21da96d68e28a6224848af5b38a2e0378a3a3678d9a31088ae8e28aa633b8b5a3ab89b6185a4f98e2ca3a26aa38a26b48af5b3876a01e8b5e1fe879a1e787a222b89225b5649b07d89b6917ce125a763b70379a951b8de2e5b396de8ed9e2e49496ce03796de2f18a2e) (packedGroup 6 0x5404e7b2a58a26071816606295020838e7922bc0ba5b696de5b389425b5886245988ae5b88a2624c82c22a5818a2498cf634996ea38ba36e656d0fe8a88f455b7c0ae45980ba24c80f630496b31de883d459d6da28980ba5b7a50e9568166540820e3e2ca9639ee36e43fa11a0a348af5b680ba24c80ae65696de30388ae5b98d9e33096d2253893a5b38f8a5b548af02b80ba5b6995a5b789322a4916639e80ce03d96ce250894e5b596d221888ae092ca9228996b2059818a540820e092a0d20a34e7b02b80ba65696de303893207281c604c816639e96d63e2818a5b39502253820e5b488ae09ba2020a3595b256894a5b396d63e9c0f63e956b32498cf634996ea3b1a36e43f91068a8a3823d289ea09251675b68a9239e96d602e80ae45996de3038f8a5b3894e5b4886228989320b0818a2498cf634996ea3b18f424abe2a68db5167943895a06796ce3e9ca3e305a60122bcaa622b4f8b03d8a3e9804e7b02e893202b894224e96ce5b480f63e94c970cd83f9202d0de47348033e2916502ec0ba6a442372a5827102edc6e68180ba02b92aa4ac823603380e603b80f6068a1665b68a26917910642a96ce202a38243f8ab209586565a7995a5b98c9625d96d61e8880239e8e7e4368a528924c978eb96e5202c96a26096d65b787a2921423702e80ae07d969e202823a08d821667e9a15202dc6e5b69a0632592ae07a81f207b81f65a7880a8ec4c9707d969e917910642a995a0908c95202d6da2a59a0671ba45e441a38242e910242c90fe2898ab202b861619b82565ac8c9620296e593fc21e01063b302ea31f0909d39890ce2e867cec68fc6167081820e540a2be8ec82a971bd6da71ba59978be4d23bf5d334408a9690d5c73340a19d71bd6e25b680ae07a9c6e18581f65a78a3a94688ae3848aa626d9c7203da13a1b685b171cd6da86e910642a9c6e0908616289a31d71bc1ea2899a0602e80ae86e81f6441969e42a8a3a94688ae1a28e122a989b671b876a303898625d96ce84e96d610087a203387f971bd6d25b79d325b95c4b38789b9709cb661e65c07218891d6a5cd022414ff381f8ff21395a6f21488fd681c0ba75c59fb19b96b14a9c21e07950272e68369036cbd234e40bb02e96e24a986565a7902603681b65b68a9686e9102441a22a42a92ae09c995b28c81ea2aa8e1e65689ba28d876a5b387fa20187a22ef96d625d96dd4abc6da6a252a740980da06c81b606980ba5b880ae0db92ae4a996da2a5a1ba8229106085820a084a3825ac824607d81f25a7866e69699fa681810269b8f821b6902285984e5409d0260909a9396696d969cc9ba84e85b1679e5ae09359bb3b88f65656c1ea07d89b2387969d409c0da02e96e25b68a9686e910288a9026325823609c4c973bda1ba441a38242a910242c90fe42f8a9628c92ae4a9824e07a81f607c81ee8598aaa5a796de387898625d898226e96ce5b596d21da80d61e8a0e6214813a1fd889623e8f824528c95409d6da86e910288a96e697f80ba5b896e65b6a1ba441a38242e910242c90fe2a58ab203681b628c80ae09381ea07d81f207b969e20296b219b86da7f6480b42f8a324ab92a638da0963a48dbe3738dc22ea880a5b380d62ef87e21fb8bb25b790da25d898229396d65b4889a22588fa04e8c323afcf82438480b28d898626d96de202a5f5036c0da02e96e228c80ae4aa92b25b682c286e90fe441a2a28e08ebe18f96b208a902609289ea6a5819e03980ee46286f295296e9409c0ba5b896da3af86565a7863e5ac861686e910642a82c2036a60e28c80ae4aa92b207a8aaa38789b226e89f628d876a5b387fa20187a278b8e7e5b5a13a6a4818a24885aa03980ee21c84fe0104ebf86e91068e090aa2a580da98380ba5b88a3202ba08a09189e608581ea07d96b25a7866e3878aaa26e9a721da80f61fe96cd2cfe30e88d91ce660499b3998f611f5e11a89940db033a60e3bd80ba5b88a3202b836e4aa92b25b682c22ac8a9686e90fe44190be42a8aaa71c8d4a409861608f863e19596b25a78e1e03681fe98e96ea38b995a5b39c262668b3e1f5a0512cfd0da701899266e99e62cf8ebd709d6ce18589aa1da9c0678ba13a93e8bfa1005c0743687f639f99e5656ca36304a241036c65608f824202b8d4a43f80ce28c836e656a4fe70989ba71b96ce1398e76036901e4368ff678b82f684e9c05409c0ae5b6a1ba440a22a2a582c203380ba5b88a324aa92b2409823608596b28b091865a7813219b81be712818298d502702b9c72352a60e5b6a1ba441a38242e90fe2a58ab20338ef602e96e228c836e09381ea07da4fe5a796ce409a60a5ac64f71f890d9409ce3628ca0963a48b261f890da26499ba3afcde21398ebe4095c735b6a1ba440a22a43f8ab20b080ce98380ba5b88a325b7a626090823e195969e93d96ce2ef9c7207fa5d267aa05e43687d678ba05298fcb521e664f738796da2a58a3693d663b08a86f2399a14a462a637)) (q (packedGroup 6 0xa38c7c20618921a37c73275768db03d8839a35d52e24e9531325c2168e0a36a09585ce0338c95a34c5ce2ea8c95a33c4ba173682b03da829744dd126fb852e72252572a29255a32c25e08782ada31cc92a2f52a709792a5a30c50e36d8dae3ca686f3b3a86d02ec21a41880ba41268bf3a286023c268bb3318d9da2dc02e10768b3083a7ada2bcaae3368f2da2acbce0388f9a44c68a72618e79a28d1028ea689f085a7ad57bc1f62a595eda26c25e2a168970859199a24c93aa23c852240688b120a8871248116109688328ca4d9a1fca96458687b3318f2da1dc1f68c46847418a84682b6873085820e54867db085a7d993fc22693f642713ba425a1bc4ee90a9061a15cee2a15686b27ea36327fa361463d18e3a4664329a8a661bba642a19c6ee3d8686307d9bf5a17c9fa3d8685b42e8e91a15cf2a1c9a40da14cc863b38f01a13c4967d65063086a0a127bd06227b684b21d8a85a11e2364126843374a289a0fca92580683b43791b18c4c21a8c4a0ada0dcef23db68333248f01a0bc47e8418491a0acc12261883d580cdd258068272a49161a06e81aa0aa8267ab682b10b84466be682710e9b11a06ddbea069da9a08c42e1129eeda07c43e7d4681b10c9ad9a05c08aa04cb6a0cc680f33fa049a02ccc612059e708399e58a9e36a471a29520be2a62b4481720b881628568072e28b86285675b2d3a759a00e03a7ec853278767a39e88ad19ffcb6211e83319fec20e085976a1bb95219fdcaca2b187059fcc21609367ef2ef96d19fae2222b467e738b8e3661067e328c90ba8e08e9227a824d9f7c97607267db08395619f5c46e096504f41391d1578c21657867d3825a7cf906a295580d60283167cb085a7c713b8e42909e57e90985c59f0c13a3e067bf2a882759eeca229b067b718895f19ece79644067af07d91999eace1a3c9514f40c914e326674b07da749837ccc283767a719e8e568aa67a33cf90fd9e7cfd2417679b2ab8cc2236679788aa2c19e4c4ea8d5678f43fa78b8a8a5499e1ca3e3028835985ce4e3d8a6163da67832e383699dfe5ba9dee26a3f7677746c8fd24506773199925188cc67a88c676f82ba236473a76b39099819d9c1f619591999d8c20e98c675f04780419d6cb4a3c94c6f31b8ebd88be22e8ea6173313a1719d5e28e9d4e0ee8ea674f82ba11a43fa3a99d2c622093674736fa74342ea0959cfc966249673b1d98a859cdc6761ce6733250916d9cbcd2624760cb38ba0c99cae0c23d167270838e4257967233008ead9c7ce4291b671b19e8f623daa5123ae8ef23bb8b822d38b1d9c5e3523d767138ff90fd9c3c0820cc4c072fb8c062c7670b2d68c422c767071998bc23a567033058eb99bfd1068e090fe9078216093825607a80ce16983fe13aa6fb0cd85c99bdd0fe9bce11a8c366ef1baa3523d866eb0e79f41426d09a3ff4d2b34b8d2a2c766e72d787999b8ce361898e8d9b7c7ca28566db3b39065463cfae463665f997828d9b5c28e3f98d0243289059b4cafe38966cf1aca6cb41891b59b1d1aa96e51933fb91919b0e0ee8db66bf463a6bb8bea36d36acdaa38966b73308cb61e666b328288459abc7b224766ab4409e2f88aa26a78b65f32a9a34226b8dbe1daa5f19a9d0ba42aa5f19a8d1b28bea62d9a7cd263d765cb32da5c99a6c85241966973308982367669329f88e59a3c7a28c2668b02f8369837c966837513f2b8913d9a1cc3641966833938eb9468ce4e468667f31a88e999ecee299dce4e3d7667307aa28d99bcaca2828f6e0a48a8599ace4286766673008b1d6a5c7a26a566634329109997c9e623f665b3108ce5995c6f20ab66533038ead993d0ca4728f45992c0861e666472ae82163908fae4738f498f8c8fa8f88f49990ca120ab663b303868a3ab663742a87f9989c66e74e660f08a8e661bc86055baca2e36f89ba1da88065ba87f9982c9e609565ff0d58e6a2e964a728d8e0a92965f704c88e9974ce661bc8f6d96bcc163008799966cec6921ce2e921655f0088201956ce121a28eb1951cdbe3ac650f4328fe5936c656093a49727a8e89921ccfa3d2645f01e806e23863b32198b1d8ebe0b221988d9881ce5e1408db9872ca563d261671e28839847cb1e21b8d1a247462b28c865618a60d33b19c6f38b8f496a4d50287296d1685c02e0805a07047a11d67ed502872a0955bac9e639f82555b9e4163d756e33b596df38ba3f15b6cd123d156d736fa4d9245cbd224588755b4c63e95756cf1ec89215a7e4b69358f29540c21618f82554acce2e91b52ab1e888fd459c8662a14e7b03d8c1207281c620f80860438161092c22e88140bb88d828d02bc0ba02b96da459824a5b4894e24e96ce5b580f630488af28da601092d1665b680ba24c96de5b389425b5886222b8e7a033824a5b98cc22ab88e606489222498a0e349a5465baa58a540424b2a5886228992aa4ac824a8db81ea07d90fe5a7a11a5b8892224989f61ef8d1a925a3415b8c166062828a) (packedGroup 6 0x4ea0e56e0c77aa0a51bb46e90fd6dee7128db5b77975a35e3655b6f3cba35e3ca5b6725e8cc23675a631f590fd65bd0ba8e0996d578ca368cfa1e236f81ea57842cf0b382d61724d734578d71687cbb22265a1b8c3a11a43fa3aa0115a1329388f9680ca922b4598336fa56a825597b28c824d65bca32937a095658ca5623e55e338d95e1655cb5a3894f7b26a8f7a26c4fff82a8f2d36dc50e36d8db23d84faf26c89aa0778f7b023820136ae72a82b4c972618c1221147df9358da91f6e0be1aa82ba4628a7e1f089211aaca0e08989220bfc87201041e724a8926283816b29f82b902aca368784047079816a011868219d975a085868e5f38e3628c931e4c8931a185836e1aaa5b673d996a65b95361f685ce72c904a0f283da0f5a2363eb9c8e7549a1a0a380aa0148b2e0bf8b7a1f881763de8ffd1f6c4a61289d5a6dd828e2448fe65ed90ca7be8852a4846ab08586161cc82be069953682b9f463f8a36a17384a26f241e71a086765d682161a397ce38d86161c9872e079953682b8fde3f8a4228da85ce17186aa73c84961ad46ab3b08ece1aa97d273c9cca2aa8f2e128a1066dc41e71cb872605a80461a086765d682161a397ce38d8a3218586ee5f58ed6079a90e5f58e36660a9163d241e706681e505ac0461a086765d6868e5f38e3628c86168e487da05a95361bb97d63b587de07986eea4297d51f7d7d638d8a3218581c60f883ee03d8c965e391c69068f4a33da91105ae39205a868e1a097ce19d975a38d8a3218587de07183e20fb8c963f8a30d1f7d75a0858e3628c8616059828e3f8a3828da825617380ce1298496072810e73a8d4276147db8e480461a093224c6a5b654d86161a086765d6868e5f38a3238d816a8e4821682b8fe28e0a36a09585ce03384a612581c60729d5a733810e350416f28d884505ac6821a397ce19d975a05a816e1cc872e7d1416f072816e73f416b1a086765d6868e5f38e3628c86160db816a1cb9d0d05bd95e658821638d8a3203383ee03d9502740978e3ec87da436416b085931e4c599b27d79cf666d82be06a819654d9a626ea816e05aa31282b81f207b8fe23dc909e3e387de038404701187321cb9f461a086765d68216185868e5f38e3601182be54da0ae3f8a36a173872e1cc84a265581a66f2595701187321cb868219d975a0af9536185868e5f38a320858e3682b8fe28da85ce1259ede42e800e655830a3258baa3a459575a8993e650c4ca5f2593f1078c5a3138d95011c0ee011800e1a086765d682161a397ce38d8a320db9956056808205580865e896a268081c60599a1213297caa0a978e6d989365ed818a64f953665e9a1e65d87de843593f0858e3628c87ea1f49502650993e8dc5b67724844a10b9d6a9f59cd5684da1273f9c8273e87ea2d1877242682fd680c1565a8815a5e88086020807e03b800e002819a9019a0228d898626b97ca2aa8c8e132a3d1680d6a25e3898a6d983fa0da8b9a6db8afa1079a026df9a121fb9cf9680da021fb9b796dfc49a12a9ce16dbdb7e74084aa75e5b670f68d863609b6e7299b661129b81729c4aa1289cb56dbdb6e72984ba74264075a897a25f3897225d978e5f28bbe32384ca7419d022d28ce62be8c19655c00e002821638d8a3218581ba07281666559536063897225d828e5e397ca3f88bbea16595706e8166072821638d8a32185818a5ed9efa214a92243190ba8e0824e07a995628d878a90189b5655cab60858e3628c86165e399561e8872665a909d7bec9325e8898225f97ca5e38d022ef87a2241a85a43159575e3821638d8a3224ca9265ed8ab61e8885265581ba05988fe431909e29482a25f586ee1d059572a78e3601f8156021819a5a8a8c62a79efa1bb99565f5692725da41a1bb818a0ad82b206e89fe29aa7ef01f808626b641b660a41a28ca7ee5f242a334487a2214a3e1079c2164c8931a0598182062817a0a982a25ed80423448f4a47191ca8e0a36a43285c613a81e607a825203381ca24ca92224188521e897a225f978da48c93224088fe34087a25f289865e365b7a32a5b5a47e4d63cb691b93f82a98d7cee2972a35da45cd1225d97b5a44c1c60fb8d99a43d1c2471a4228da86b6173849666ac4ae6e959573b58aba34488523d291c290890a21ad995612699a9a42ced604c93224c6810e060818a0a982a201097b63448f4a470a22a90886b21ad84ea10281e65a881ea057827a2a797a1a41cb4a0fe616f107a12a85b65b796da0f97bec1565a8815a5e8800e27f8a360ad978e105818a066840a5ed89367be68c726d89ae36f8aaaa3197d1a40e642a19a40e26b89b23bb879638960fba3282b60ac822683e68ff9058f69a3ec0ee03980419ffc0829ff68bb25b8d2636667c3289a36d438caee143489b2538a922898ab2822824e01387e203587ee4368a4e265889a2258c7a9f090e139ee8ba39e68f73048d99a3cca7a23668ef0478d41660d7ca38d99825f568eb825a8e7888a3a9)))) (q (q (q (packedGroup 6 0x60e5c3f51f948e4de92822f0863a0ce9e754a8e40e39692a2776a90a00f9c3e879851a7ec668b109847d35cca222b68d724425ddb70f82e20b782e67769ec1691caaa2a14b672d78b663c95a2b69183a20e283ba68a5a479a283ae0df9a45a44e9127d6668b9a29a31a44de1e1119b3d783deea783842e7d3690f16c81de1465de3a439de26be843e6b65de31109de1a43db3a784843a7bb690b4a88ee23d9a90a3108aaa3cb690b903a4163b8a40e27e9ecda31cd7a87165cb1a08739955c0360068161937d48e2ef9419906cb620ca5c3f70f92a2901cee29026373811a37250789565016373256894e512604751f941a251945d70fcaaa70f5e0318ea3cd70fd2a29038ee23d98f2e31089fa8849ece901a372879873a70f82021a782da0119c5614b9e01799cb6a0c95de31149da94a8e40e3b88f66884a1e62b186c61b2a41a4a8a5ca7db9de295a82be7799e662a5a0ae3f7a22a09d8aaa8118432111a8c676b5de3955a5ca4a886ca1b1a21277886225a95de37dba1e61b18db61b2a40e3b88f663b88ac6778a90a8769ec1778c42e10d9de29379fb5a42db227b0844ea318f1e7ed442331684219f5c4ee7e85f031139f01972d2a218fa55790687327fa64df3108b628dc83316cbdfe69ff9b2d70fc9fa3b88aaa7b39c3d4a8c6c61b2a1e636da41a1cca90a4a8a1137ca9f4214a85261489f9270ba8167755ecf2aa8e1684489a94a8c6ca87992a27b384ca5ae5ecf4a8a1e660d8ee23d9a40e4a886c68798d164dc8ee22aa9efa70fe4de00d9c3d4a8c6ca9038e5a3b88f66879a90e7b392a24a7a7d65af5ecf955a90a90687321b29ecd57bca2257b5ecf3b88f66a16840a1959ecd57bc65608395ed955e90e90686ca3b88f66903a21287996c24e393926118a96349a5ca60ba85a95582be558690f1b2a212879a90e13296c1a43ca222a5a36e440a22a8b0a90b1b286c63b88f66879a90a5d7969a10284caa169ebda42e1e61b192ee4bca40e3968ee29f58f65955c40a05d828a7ac9f023f7844e955690314c9c7978dddd66b9844e78d641b90686ca3b88f66a16840a73a68df74e852272768c784a8c5a435d0d62a160472aa89fa0b69c8e0cc8aea2bca4dd6d2df0a7db842e10d8432789a0469ff9b499fae7ea3a4685b31684199fee7ee07267db1329d0d937caaa3b8a416385a4de3c8668b0e59d8d906c6ca879a2121b1a41a9a296ba9e396999f5defa8b663cf2888bc28f3a36d9e3ca969d4a2c19cac63e74e668b13b8746980c0461a7659b0ce9cb195ac4ee5a963672a591958c4e7da9eb5e6754f84ee5585de75f384ee60e50638d99061776df221259e6570fc9fa8dca406905802a8c45bfb7769c3e77985426fe5c3f14f853a70f5ddb7e79c321519dd9937c9fa3de89aa2d7a405906e1e61b18db6747640700e803e90563d32d883258dcc016006a4158d9d04290886ad8d8ca9e05182798d7cb9a9a2631308080421d789ad878ca228db51bb46ea36d7d7c40a7bd5efb2aa8cb63858f21754c9022908ad173ec0ee0725ce307a80a9729cf663da8e628d45bcb2a38ad1687c6ee96d5a1b36fa289439cdbe8cf4f932a582751f8cd9e2448d8d1ebc2de0b683f9011e3921eb8f3a0118a261a3868219d86161f8820627a8216a1ca7fa0ab82b65d892f24bb8a6a2a0818a060a5b68ea8f9e03b910642e8e8a3a48dbe2ea83fa3e48ed302289b91f8c7ae68680461a3868219d86161f88e2a3b486ee68793324cb90e5687c7e238a87ae19d86821a39a1a3b486ee011861638d92f24bb90e796d919a07aa362a404ed354f8e3654847e31eb80462899a1a2ac868e1a086163b490e654f8a96a3aa3aa46690fe440910607a90b242ea3823a4950203387e228d996e687872675347e354a87e26f25a1f2c98baa36f91f247e953e2998aa62aaa85e54b954226d8dc21da9a1e54aa60254ca8d6214a0e6225813232181ca2619539723c08a02489ad6eacb022c38d391e5c79626a50ef2bd80162c6820238989b1439c7ae1bba8de1d04f9f0da8e622e68f6d3e4c67603b80921e480861e283fa072836a2628d1e3d94ed31eb80462899a1a1a3868219d86165d892f24bb95221bba3aa466a5b644181ea00280ee42e8e8a3a48dbe2ea8f920ab8a6a2a089b226e89fa0248ed13e4c00a27f8a1226d89b20248a663b4c3fa4098f6d1ebc0461a3868219d87ae5d8a3be5da4b7b38ba78d1ebc0461a386821eb97ea216d1ba8ea47af0118a26185836e6ea885a1eba366540485b085a36665e47af0138e360858a262ac86162a5a8ea8ea81ee43f9102441a41e8a890ba0b38e922c99c8e42787562de80a61f880e23e38f923e787ae3dc90ee439885a2f390a29668ed23785c8f294a3f16eace3608580462899a1a2ac8682185836e55182be2a5a8ea466a3aa07b8dbe07a81f2440910642c90ba8e08e920959baa6f2d9864275bab0338baa4cf93461e780a61f8979a0388a36578a6023e389b621197b25f18f721da8932) (packedGroup 6 0x3076b372b9ab35ae5caf22c08c19a86cb021d88b0e1d9aa19ae4caf62c18c1dae3c63a5d66b8b18385fe3978515ae1c0de6a66b83195863e5d96b7f1098aea2be8c1dadec08a0cb483320c8c29addc0f60ff42d30b482d61af6b73022aafdadbc30616c690fa4385a1adac1de1456b6739a8e5e82a6b630d6835e030a1d5ad7e0ae58e412b04a84251eec7ba8616b5b03983520fc6b570b682e211f6b5319d8401229d83e19d9681227c89e29088a569cce1e69c6b4f27e89fe1826b4b13a86b9ad1c306124663f207a63dad0c1de1578511acfc65618f9769acecb620cb6b372be8cddacccc4e1096b2f27e89fe1816b2b1ba8999aabce36aab6b2717f860e0888515ac8c3f685d8401ac7ce663da6b1b7d0a0063559ffd27cc9f22a16b1736baaa1ac4cb5a2d789b9ac3c9fa3db6b0b2bb8b0a3376b07214893a344a9323d16b0324e9bc9abfcb620cc6afb06181c5aa6ce2eaa66af731a8489abce14e20f6aef2da832dabac20e98c9929ab9c65619996159d0e74246a6ae325d8925ab7c63e38d90ba8daa0961718dbe13a85a55b9cd265b96adb1cb9d4dab5cee23cb6ad31208eeaa2168bb2b087b286156e70bea8ba29e886e2fd96e5ab3c7b62e96acb1ba8739ab1eac2aafc40aaaf6ac33b3a831329cca62c76abf9b286b5aaec3060fd6ab71a08735aacc93a6246aaf38b984d936ca228db910642ea3829366aab06282b1aa9c7b205f6aa32da8e2569cc9b228d9a7185dc0b60da60a385da0a1aa7c40a1ad653f28da53daa6d9ae8fc6a972da8f3141dc63e195975d180c6023a147131358d021c48d764579075885c4d638b8cfe8856a93340a88d57dd5f61c66a8f94388fdaa2c4ea16b6a873218ef9aa0ca321988e91a9fcbe22fea351a9ec41e2ba8331a9dc7622856a73053815601069e777f9f427ffa9e66cd6a6f2ba8afa3096a6b8f483262da8f21a99da8e80f83ae7895f030b982de1824e9710c9f013a1ce862718e955b3c9725b36a6338b8ed633ea3e1a97cc863249511a6eca7e0aa69a30b7a9a17fbc2dea6e5e0338d9e01357cd5e7fb506313b9061a14ca9aa14674b085a74967eca3267e670728ca7058f5ca1e8f55a9328c9a91048ca620486a0f1a0aa0d170c542170681f10ba81d5b4ca325b4550328c9501956ca3a95641d326581d1217c75a21769671b1aa4da31cb82a31690b030a965995c116a42513b047841543cc22a99542fb2b191390b2c2ca0be406301890f1a05c59aa0565db28da5d9a8ec4ea1ae84061228562121492b1ac905e908a236470aa390bfc92a24987c20bf6a5b3988e5a8d4a2da3d96a5725087a223e49172a181230488915a94c852a5a6a3f1d787622c08af228daa3da93ce063c96a4b0d88609a91c9822376a43062892da8fc83620e80f63075c4f1b08749702dbfa71385227026a1b34d892d937ca823cb5a2b937947d420da2aa869082767839e6936a3b8fcaa3727aa265a8cc6ca1d26a2f0068036058aa2b260a799a89c68e0cb6a2324ca7869e6aa2224e894e5026a2350d8942501679b1d787669e65b3325daa216c3c75e1d98aae33088e96bddb0e6cc84366bd6a231d987629cb6a1f33186ce3c96a1b68a9a66773837a79467871d787629e16a1728e89ad9ece7b286e6a1308a860da83c3061006a0b198997921cc306168417f05f88722486a07a568cde3118f5d999cbea9994f0b2e08c522c74efb3be8a463c267cf3fb91d25b659af291a2ad669ca329f396d1662d9ae66299a5a80cac22b2a9ff002800e06369fb62f8d1262551ef47ba5064b262171c7a2163d147031c28701662c42e66269f70058161906c08290669f30458415a7bcb560208329a7acb8e0d769e70e8844649469e32e385de0d769df2d583eaa76c0760ca69c70f7a9c5a75cafa33969d315d8605a73cb8e0d969cb36881ce13e69c72e380b60d969c32e6835da6fc0be0d669bb2e3a9a1a6dc0b60d869b302d8359a6bc0b6a6acb8e0d84a5f29c8a5ea1e69a706d8d99930c686930597365c99d9a68c36200a8b1d65cc6c21c0cac62b287020b09971a67c70218162c72a88ece8b1699b3518d8da65c132a64c406121698f2dd8bcda62cac22b18d7a34f698732c8b1d09bca9609b69833ae8eb22f6a2f5a5fcb9a85642f701782f5170c53a78645bf17089ea16f697b16889a6167607f017a07da5dc82284e697307d864e466696f3448f41a5ac7a225088fda59ca123d78f622e685f60da696336b8511a57cb4e2e08c5a82e8dea2c7695b3108cdda55ca3a2aa8e0226a695334887be247694f1e388d9a52cb4a2d68ea9a51ca1e2508ad1680ca1e68069432878ad9a4fc976364693b02f8f9d270c9c22799a636988ad1a4dc22a1b982be0ad66a728a8bbe9a9693347291ce432a2fa23e89c22b4692f2a5a2ba8db692b6c49dbe1149f51a21e88610669273008eb57fcc07a2d4882a1e65fef7fc9f363589feda48cbc22ef9665a45c91e06381bda42c45e0208161903c1aa06d88dd776c622)) (q (packedGroup 6 0x9b56b6f1b3ab6db56e35e0ff5a3f3b89a3d201c80698cc20e886a50698c6d5782181619e5c1ea87e48079e58a32886a506201ad535de86566d94807017a21a941987e2a79196387851e2aa8a3207a89b226e89fa1daa30e3f890ba42aad526278bbe25487f627888060908e91b54c282b53ac4d9e5e21a9e5805e941987e619977a2a7a1fab4dc1ea4656d2b39bad359e5ca32083865607da7ae940987e3ed8a9e9e54e7b017a21a39ba6d6b4aad4e147865639e6d2b39b86a2b4a9d39b53cee27be8e663d7a5064f393c65dea5d6881a2d99b5e50661963af03da6d5301caae25f80f68cf877a37c883e2fba3ae3016d4b26c89ba28da139a96ea5a3d8480324c896a62384ca2006d471e489b9b50c95a255985db4fe4221ad5b773b89b75b4ec9426246d371a99d3ab4cc656199960db4bc43e7326d2b199863e5896d27727837272e6d23534ad1f9de871582ee24eafba0ba3c86d1b2568a2a2aaa499b45c4527416d132568ad9b43c3fe0fc8bfa0cc5b772609b7692e5193464a3d9b42c9ae70989b19aee6ba41e66bf38ba49e3a48a469af649f38ba49db41ce2a3db6d032ab815e336ac8db3fe20682c8f31a68cb9aa686cfb6899c9e0de9cb9b3ac1ba0728972063518707a9185b32c2e60b78611b28c1ba072816624c88fdb1eccc61b4677b41ba22a9345b6707d99e539ec98674e86a63049b6639e66d725fac7991fce1e91f5a732aa9a71989cee292e632f3328491657cb5e2d689a9411c21a411a0ad200c7a205d8801017e21a017a5066294a5b25187a205da6d5017ca5a941820e886989e657a32e24c896a25f988e61987a2017ace90bdca3218f8e36463405f0db887a75386d61b6851e10a815e0c19ace727805e0bd8ffa3ea814a040a6d58cbd95e9418aa2296a21a627820e3b39d4e1b6815e75c81c27438166359828e9de8f01657e21a9418a5a627987e083a8521f5919d429c84e4194a5b2968982429a50628c820e88697fa18fa0ae2a88fde3f8a22a8e0a32e9898255296d0a6941a21a61f8a5a5fe484728289fa3048845296caa22af8eceb3ea0ae26189763f78fe63fb9866623a42243288529a386b6296849e6576c5f02a858a8cf50a742989822a8a50688682823b38aa6b178666592a30e3f7a22a89aa32e3c081c20728c6a03988e621a88620636c5f429a5068868aa63b389822a88abeb17977ab28964a19b9966748a30e1b68fde0578ccab3290a1b28d1968c381ea3f880aa42ea38294c9865989c0ce07250a7941a21a61fa21a9418aa228c8abe3b390a68c38fde3f8a22a89aaca242aa7be8a3a5ba3c0893226188920908e7e2019865429cece2a8820e2afac5e5deacfa24c898625d98666238852429a62659250a728ca08e2f280de27490a69496cfb3b38abeb288fde8c35bf325a9bf1b3dca329bdac6db3cc93a05da88db3bcdbe26d6ceb39b8c2a75f8bbe2f2964db39e7529ef6ce32be8ce19b2e6ca3c06cdf8bea945b36cc6a6bd84421139ea9b35c7922376cd325f877a2376ccf2ef980db32c84e23962af91986b5405ca928ab44bf3f78fe690890161ab84be13a83361826cc726081c9b30c71a94a8275b2fdcba1289b89b2ecae245a6cb72a7814609d6cb313a86b1b2bc9822386cab0ce9cb9b29cbb23af6ca32a8a22a89a82763c08882223997e4286c9f388ac9b1e389b9b25cdfa36e6c93437905db23c86225a88e5b22c1ea9f85d773229d75200cd0220044df1378721025c78a8fba7ee7238095b21c4d68c0e302899668f24da68db20ca22b1b6c7f2518d75864c77a28da19203a8839b1ec15e0726c773b395f63bf6c7312a871d98de6364416c6f2a4a36d200cd762008905925c9ca9256c6b46da5b986dc9ae86d89b18bbca9a8bb64639188275b19c9863676c637439a260e79c9db17c20e28c95f1b16c70a1b59d4d69bc93a69b6c5739aa611b14c17623f6c4f3b8ac4b1bd8f611bfc6fe75768332a6a831b11ca9a8b96c433868df62c76c3f8938c19916c64a9166553120847e31aa5513a1cbc23a155935648e89b0ed0aa1fd6c3710186b5b0ce13a1246c2f2ef96d1b0ac9e28c26c270c186a1864c7628646c23131871db07c65618f9749b06c66e8526bcb935abc9b05c24aad9a5c5b04cbbe5db6c0f41c871db02cc8e2286c0727390a1b00e2da3d76bff0d58609afecdbe18585a5afdce3618c8e89afcc0f6afbcb4a3066b5b19b8306ad6650b94284f9ab0ca9aab06beb13584c65c8670736fa705af9c4ce1359679061c1860106be33b3aac72a6aac5af7ce163348f31838c9728386bdb3b8a879af5c93e05daa91061c24a0d480e6061abd31f080c9af3c40611f650f24f81760a3a50eaa46bcb3cb8f2a37ca0a998ce63262a484703d8845af1c85242f9066af0c9ce8c26bbf349aae1aeecaf62c68e25aedc18e06e6bb30378255aebccbe2da84859b4cae69b46bab77b9f9614b9c459b3e6ce8b96ba72bc8b163896ba30da87be2e6892dae7cb9a0ff6b9b2bc8b02) (packedGroup 6 0x8a16f0f122858e1216f0b390ad21bc1e2de474af0341faeedbbfc0c60d86efb8c18eee99d65e307aa5e1bbdca92289a6baba96ef338da83dbbbc4d61c666cf3b3a6cdbbacece13ba6cdbb9c90243f52af28892ae5b86ee33ca8eae3ac8b869356edf085863e093628718ba285bb6ce2e19894d1bb5c43e7bd6ed3905a389bb3ccba2c7663728787a298d6ecb2d28eadbb1c93a6f2ae3e43f6ec33938f69bafeb1226e89b22348a369926ebb2e3a1593dfc7723df8dddbadc42a105514733288e13e1cf860d980c22854303451830120ac82aba85e1bbad9c0278685367776eb7bad9c3614c9c5dbadc54614b9fadbaccda213e6eaf08aa1cabaaca820ae6ea718b87159fcc62e9fc6ea32d48c25ba7c6ee4a86427390821a9096a8f09782a9270c1760a289c2aa36e9b1c98699424cda24246e97ba5853a14b9fa1ba5dc521489c410dec37a0e79e59ba4de1e718852e7ec6e8f6a287ee8084e9b2d38e9a38960773558d6281d6e83003ae81968c93e9686b33acc8491ba2c1da0996b37acda1c5ba1e58a5a46e83047adddabeca9e2a898ed9faca229fa5d0325caaf9721dd027216223ace848a0c84acf2888bbe2b3a2223a0603f7db9e8e0e283860dca03e6a39e26b9fc076b9ecb560cb6e775d6833a5856e7310296a1b9bdf8239f9f91b9acdae14364732aa9efa91c8f21adec59aade6e670279d2f01280e16b6c11e1094f9f74b9ad9089cf9ea4e82260ae659738786c6965409728d8095b98dfae78685227f56db343f9116414907e1ac871613aadb13cfcec68c0871a27a8f3d240d0be8a88901b97ca321988e891cfc6e61cf671b1ba8e6628ea719891e2a242f8d128918f49b96ea163896e57158845ab89851600baa79a4ac45a105607f161aaed77dc3a281f4103040814976ec0b60f380f9725ddba77d838a7645c877209c860ed9c956ffdbfe14d9df974bdd2ea4a84466ce5d2f114844a6c45adb7849adaa4a5d0374083a20e69d2d740dd020ea9cedb94e1d69b76e4f1c286628246e4b39085cdb91cc5e1066e4307d9195a93c6cea936e3f2ad8a8e9a66e3b2aa8ee23c85c7b71ea00a14e9e39b8dc1da0806603980869923dc9ce23d90a1872ce663db49032418902278a1c98e6cf428e686b5b8cca0e0aa6e2f2d28c25843ca528436e2b43fa2a2445907e907866238b82161738f46129871db89c012003845a1078b0a145476f1fb876db88c50a14380222bf8369b87c68e1d26e1b1918715868cc4e868683f288a83d8b4e0ae8b4ac81b85ca968db56eb07a82425ba6e13186870d2ffc6f68844be72ff8be68d46e0f2a4a62db82d10289aaa932a4ad8587fce0a28ea1fd94ee53a8c3618f19195fd318c93eaa4412329f8121211c986211412b3188129862c5ee862a18e10964b392da4b197cca2a97c5c3fae69c3d65bc63e65b50ef00e90eda57c2e2a576113147a111578c63e57842a324d82a11aac21e1aa67b7085a7b59bbce669bb495f015895db81cbe63aa6e0336688ba3636dff2198c65b7eca928baac6db7dce028cf6df328e8e0288c6def2e6a1d1b6fc21ab6f6ddb8ffadd9b7acbe61ed8835754c1767544f3f3cf9069a8de11a8a8aa363d16de73b1861a8a16de319f8eb5b77c48aace847d6b6c44e6b66ddb43fa62db26e812b268331b75c7661d788e9b74cec63c06dcf32c8d35b72c17660a6dc7393a5123aa8c0e1a46d3b2f48d3545ec63645e663398cad3a61a6633256a631b70e2368c36dbf3908285b6eca3a8d06c2b037a56d891c93ab0a59af66b820e8916db73b68ebdaa9c972aa94bdf2fd8bddb6cc6161814bdf2f78b1d04bc86a04b6daf33288e6219812a1224ccf3338d29b6ace668d0878e27facca8d46da71318719b68cb9634e6d9f28580261f26d9b2ef8d6db65c96ab64c8622496d8f3368f31b62e0ea3c06d873b3ad833228f01b5fc86225988e59cfc8629cf647b2b0a479997d0be8468a569976c8b0118739926ca222efad122569106b22a499b5ece2a3d86d7710284ca7af6d73199a3cdb5bc0cea836d6b04c903d754cf5e33d9d520a26d6739986ea3da5d533f9a11a43290fe754672f21889669cb6d5325da72db53c1b23676d3f1ef91358c9caae8c96637250a636a516d3b256ad39ac1ed3e470664f2a5826f9b0826d98cc94a61865b31ef8a15968ccfa993a309958c08e20e5b772a3ab05464c956aac4e7b8d5a2d923ecbc295848073b8a299200cee2989a5a23d7405f98c805e8868a32941ad5112fc94623e405f017a21a2018e7a12fa5064f393c65fe9b7618f8e3682b919262744bf886805e2018e7a96cad6202b8e1e147ad4e19ba5066278bbe20084bdb28c132b2844bf8c3989e39980ae10284bea169ce9b58ccda05786cead144bf3f7a42288a84ca10286b693481ea8d089f627f9c0612f817662365b328c820e941964a19980de96c6d2b2a59e0139ec806886805e39b8e7a9b5897e02aa33ea8f8e1eb578c06b4a6d5f005803a0804e7b201a21a39e9b82))) (q (q (packedGroup 6 0x31aacd2b29808272f9ccab5a9ce62cc8f7e683836e6daa16a2d58b6e7369cd21fb8d62bfd909644cb006bf28addbfdc056b26c7ee1dc5b6b10ab00271f8c6ab34aca60209cca3df9a0e6f99b6a734a13a233ac9a15daff56dac42ac009c7e31aacd2b29808272f9ccab5a9ce62cc9b6a4259132bfdb0070db83ca0f99ca27368b7e1fb8d622f35b6b013842ac009c7e31aacd2b298082732ad6a7398b321dc87ee73683e6bfd4f7fc009c7e31a842aa779cda2c8acd272faca67328f7e0f39ca212881926da4f7f10a8076b5a9ce6b34aca6a779cda84b8322734851e158858e15d9cc26f99cc6368806639f8f7e1f981ae735700310f9ce9bffc42a2daa70ebfeecd2b296ff70909cc5b4bed2e7516ff301ea6e51dbc04a222876dbfadcc6bf7c2426f96fcb39f9cc5bebdd8a75f8e7e74e6efbbbe9ac210b9abdbbec44610c9c7db72dace743843273a6d6b164a811b34ecd2113844272f6cd373784327416ca76b19aca10d9ac1b28d822a1ec62e8ae507b41eaeed98de52abbb62471c2a24663c64e33ea81498fae12e26d507bbce9079891e4466225d3341f871565bc21665b595b2d18772426d09a0b24ed30248ed1613c6caa1e584b43c8a82974584793f8a1560dc7a2214aca2839582b3b58f41607ce4e9385813393aefa3aa43c30ce83c15ffc33a49656bf934a3f14e1cee688148ab4e181ea22aa51a611983655796bd5d7c2c2017555f4e181f65d788aa1b181ea60d8a9694698469028ee28fa538724b98354dfd95a8ea492f74ca3a90a1c20e0a148ab612983622a8aa6607937e24b984e60d981e4e1a506557538761198364e186ee5afe4465ff53876129836289ac6e440a26a88a90fe29a8a662ac938558cc2be1d253872a88ece9ef8f0222388824e190654e2c2be1cd53873d8998667a8a124e0c1a60ae537f289ac6e445907e440a22a43f8aa66078a3a4e08e1224b984ebf797fe4df86161a2acd21c8537f2a9981e28e8e12bf797feb2d96be414871a1338ece8a386b258c81ea13a830616a492f289ac6e43f8a6a2988ec64df97fe24ba58a557492f8a882be891982a06282aa283afae24b537f4e1937e34248ab22a981e60d984a4e29846289ac6e44190aa440a26a88a90fe2ac8aa24e1937e3b3a28e9efa5ba3c081ea07b81f204e8dbe3708dce220888e2248c7a26c906628d89ce60487f61fe80d6b29538b60d984a289ac6e440a26a88a8a3a8a396d696e48ab60d984a22a9383bcf975d22aed6a60d984a289ac6e440a26a88a8aa2b72955ebfa97fe22aa44661148ab218982a21a93824e28a3a384afc626aa33e924876a22c88aa604818298d80ce06f6dcb2898862083adca3e26d6b612ad6a60d8a26b1b90fe846afca60d8a26b1b910288aa26abfa97fe8a381eabf19846bfbc662a4b6feb2a882be75386c25af8ece9ef8f02bf9c44e7436fe328e8e12bf7c6869446fdb07aafc5b5ad84a5d798362a8ad6a24ca7b1b5ad75e07d98362898aa2b1b910288aa26a09aa4d2b5a6fd7198a496a826fd31c8a4ca0916fcf38489b1bf2e30e5576fc7384adb9bf0ca969ec6fbf393a1a5beecd123d26fb792489b1beccfc288aa2a2440a3f2271a36dbebccf63d06fab09d8fc2846a2a2aabe26627aa19d8fad84e288aaae8fa6fa73b5a54abe8d1c2908aa9db5aed6a3c06f9f1029cc9b34c4ce58c6c0f2f4a665971cc5621d61938e0ac0d79bca3e97141db1e08a7e29a897e02aacd2076ae36054a192924478329f8a6a25f878205688dd77cddf279b83727cc49132448d3dadecb6aade6f9b15aa3217a0c2e60b785fd1dbcb2a1db5bcf7ba9e8212b9bcdbe5caa61de88d9362eefa3626f9380d9ef612c9e89be3c4d21999f2d8a0e282830a265be2e81a11f80ad37fcdfe8db50d784a8c4e4356f87381a6398aee2ba8ea6f8307d8dd2a206f7bbde9c81bdfc4427696ce32b9ace1bdedcbe10e9ac5b68ca162f4ada1bddcec653495fb27a95f9bdcca2e9fc6823b91a85a3d7681f2e1a8062098a3a30a61bf3088c1e395a1bd784de12a08a81e7ab5e1376f9e1210d9da9bdbca3a2aaaee1bdac18aa4d65c300485197f5e03a39fa02d711dc469709fd5777ef6a14a853e7776f6b77b85327e567ab32da7a9bd9c61a8876af32618c0aabc9081bd8d0be8a8a30a2788f49bd7c67a3958605b60caa2b606f5b255a62dbd5e2debd4e25ea146f4f9ef86b604cabcdbd2caa23b3a30e3f7a22a908a26a9ef86b61108f01bd1ca1e253aac283ae0ea6f26f43bce91cd24aced624a6f3f07da755bcee2fa8ea6f372a8ae41b70ea9eb70905dbccceceaa76f2f3b386b1bb6df6e1c99f41a93c61a1c566bb331aa4d4acca224ac646f9ae8719342cec62a48a26bb6a36e91b90fe440911638f8e3a8a8a26a41f8f423c08efe1c58d0a2cc8646bcaecba3776f273b3af2308a8e661bcadb1bc7d0a243289ce2426f1b96e81ea13a8dbe16a6f170348ebd843cabe1e8817684382a1af6c6ceaf66f1318c87158a1cec6) (packedGroup 6 0x518862638d875e517a83e51a8aaa26a89faa159dfb896946d702dbfa702852614b9df9b4bc3eab9f6cefb4b9c899d5c75ea558a3a51aacee38489b651781ea9d5704f395b049b3bd45e1d7a95651a8a3ab3b704b2b2822aa9d6cef2a493121d7801a00f8202b3ba6a9c11ca7228564e7287a4e5c10ca963f6a30dc0fc15ac0ec0f20725aff6bf844610e9eb16bfdb1610b9afd937ca6a93770373409899c0cc0de8cd500328c8656400702f2aa89a9329ccbe329702b022858e0c870272a5a3ce27a91999aae3aa07da6a9a9ec45a158aa79c08c3e281f6387085863e65ea386878569f5a7afd31d7a9555a7ca3a5a76517289a71d93be51693b649f9279f5a0e29e89b2accca36550e3438832d704d25270485b6c0882be5bbaca9704d25218d86ee494833ac098216704afd2173904a8bea3aa5cb5c131bbb026494833a16db02a79e85b61a1872670496adc0acaca28eab61c09d2520ce8e428a591c68daa5ddc08d25218d82de0ce9e7a7a387267a2701f0e69e59c06c63a18796a59e0c3f29e0840191ecaae91e6e2379eae227e862f318ba2f1913c4d691370173038d9dc04d1ca432a68dc03c6c61d26fd33908e365d06cbb3808f29b13c62e57f6c0727eac4d82ecee282e68d307dafd193dc7a22518cfa6589c6d797c64619896a5612c3767ce538737d93855d1c6c61cf573f3958c0e19f8eb95cac6da80556c71c79729546ca7e236471f1c7a50654656ab00383314b5c80e84e471f4b58a968ea910288aa2c25aa871e5b1973719c96ff395a1ed4b5e3aa43fa2a25cf92d65b897454b5d73e28992d6bfb80ad4b5d2d61c796c61bc8a968ea910288aa2c25aa866e9bb52d71c796c61bc8e665cf8a968ea910288aa2c25aa822a2899252199a92e02b866a18391a30afa936a5f98491c7c71e546a74e5ca471f5ca871ebf296a91c7c71e0af972aa1e80ad1c7c71e5caa3aa43f91168a8907e4b5aea602b471f5ca96fe02b862e0858a268ea90fe441911690790ba8e0907e09580ce8bc97361c791a2133973e4948e365b48312a3456ff5caa3aa43f81fe2a5a3aa44190ba8e09e5e5bf8a361e289b636f8e12a3a973d797ca262aca2a21479e5e5cf863e44392da49480466595e5f1a1ac054b6c21638d96d293d95014b5d2da4b59a1e7976c0728e8e129449e5d97fecba37862d708584ee8b565f731aa5f5797e2965d151a35caa3aa445907e1c5972a4b692d6185862e19686465b192525aa91a28e79745468cc0e468a65227d8dee3839e5e8b6a5fda98ccfaa989c6da0ee83aa146a63a98ac0647068bf374a8bd913e44e3d0700b0119251843c20e84370071bcab1dc00c24209c6fff723a811b94c2de0b683f595fd172b94620308da20289950573908ed695f90563d260df2aba0dd919e466bcb4bdb3948bda3ae6ff71649e65bface52392a70b367a70a3666fdf085917940dd0363ed5a376969a4a0dc9a35829e41e82947732aaa956380a51a3aba1ea1d78b52023ad5e2818e52392ae362c7a4d61dc6fcb188a89db29cafe39aa9cb14586059bbc2be1d1663f2aa8a3a380a61d970cd1631965ab387ae3973bc72a73b642b1baab1e347a6ed83ec02a00f8232a9d5e8728e8eb9798de760e89e45797ce0e37ba3528b6a675739c5b60ce861e13b9cc27975cd37929ba612b9ead730cac6ad85c1313b9e62143a32233c8dae7049d961519e85728c5dea705be79a581616dbca269d2569fa558e022aa8b665a75b6b161869d16fe42a16f5ac30d7a9c22e78f69683c35ea708e628e25a0b0ad82b22848a82a1956ef0d7a9be0d68b02002a0f9584c03600f82669ce51333878aaa87e89bab52a6e697085ad44acafe30951278f49e663c950970379a09422de663b4832140ac2be43c500308395f13dfcf2e15f8f213ddcaaa3b89b6d2f3c9c690b4b372cd894296a4b375bd893a5bb47733128f210d3c8be98f40672d4a649000c40a732877273180027348b363dfb00271f8c6a10a8576bff80660f883e66839cbe7369096c01406773985762cd87ce0c8a15e0c9800a004808a01d9ac22b98aee2d59be668388927368066421900240a834e7398bce0e59ca20d985b6176a9ca7304bcf8cf96111dcc0027348b363df87cec009c7e10a87727328bce0c8808a01d9be60909a0d1dcdccac009c7e0009cd22cd8f7e1f38bce0db8c6a10aacd272faca6020ad6a739a70e2d59cda3588e7e2b7912a422aff603d9a0d019c0661dc4bcf3dd858e0199be5000cf7e1f3b00271f842a2db809284b83320db851e6da9cc644c9a0ea7783ce7369cbe7288b223588b7e2f39cca449ad6a158900240a9ce67308da200051336da91327315b6bc009c7e024842a2db833215d9cc944cefdec009c7e10a8b6e85a9cc9425d12a422aff53ddc58e6f98f761dc434f14d9cc214485b61769ca20288b7e0e5834d3ddc592739856215d9cc23dd9cc53dfcf7e683b00271f8c6a10aacd2b29808273290960c8858e15dafe9425c42ac009c7e)) (q (packedGroup 6 0x6f49379475c66238daf12085906a907a8cd3eec93621487a243f911642f907e9a3ac7223f4e7f25e8ccabe5474f4f3851a3a2874e3ee8a9639f4fbb4fa8942252893a4eb93da4eeaa2a4fc90e68a24e7f4fa94022eece2e3b58a229e8474f14693ea288874e49a8e8a1d88ac62ee93da2529bca2a58ad244190ba23e935208a8e6639fa1864eb4e7f3a293da2528a223ee8ad939cd0ba8e0a5312eedbca49a93ea2c0802a2ee93ae261866639caa2a97393ba4d483661a8893a79c4e734eb93ea288875e1d893f22a48a3620e80ce8a2a34e37f4bbb49a93ea2508bca2ee93f2680910642a80de9394bbb2bc8b021f38c2649a93ea2f2802a97393520d9833a18e86a279d47f705d82891d3c51a3a29baa1fd93ce1d793daa0a93ae25099a24ee8a8e1d7a82a4eb89421d38aaa86ea7b244092fe88a8e1e226e44a26e474f47593ea1d393f22509a0244091068e090b243f8ece2ee8bb228ca28abb18e7e39c8dc22758899668d3da1d78766a8a89824fca1ba4408aa688a88de27bc1329ef47f71d79baa4f6a82a4eb851a3a29bda1fd93524f693ea18f8e361e88ab627b93ba24d8a9e4faa7ea4f349ef2c38036109821638d8a321d78766a8a89824fc8ece2a988de05780ae1b6aa9e10299a227b47f71d7a82a4eb93ce4fa8a3225087a21d7a94243f9102441a2a288aa26a42a87f66f7940297393f22a5a5ba3b3a28e9ef8f0236f81ea22489ba2a993b96f7ced638bafb96f6c51a6f2dbfa4fa5bab14693ea6ea9bca4d48e3618f851a4fa8e8a4f3894a2a5a7e96f2dbaa352851a3a28b0e00d8b026f287ce251ab961098d3a3409f128169f7e1269bde0699d796f2c51a4fa8a324eb9bca6f69bfb5d792156f2ce8a1468d4a4f3894a2c393ea2c0940234c8ed633e9c6e81991ce25fa2fa6f293b96f6c22a2b28762399a1856eac51a4fa875e1d88baa2ef93ae03d9ba96f4c6f2bab5bab28d88416e1c6f2873822abaa5b7f28f868e9c053bf754922116ece128cf451b3a2851a4ef85ba52b9b7e86ea7b2440934a88a82721d781ea5025b7f250894a50c946e52e45bb16e925f006803e497afe2080546b1bba6ed50dc4ee710525f3938ac61d78a3a26b8a663d8a8661baa0f9492dc0a6fe852a14c9bfd16ec51a492940249293ce3a293be16e93ae28f946e8ea910288aa26a49793f26eaa679497c75e8a3a34e96e45bb1d7894286ea7b2a558a3a44092fe4fca22a497451b492875e14693ce28985ba48594364d4a71ea5593f14dad0feac045bb492851a16e93cd497ce1299c89b516eca26405a30e8468fee43f91d23a2946a2b6a1364da451b3ce8b022c38d4600d8e8a344802a146818e16e925e6f6872a6f4525f2c380361099f1a1269f661ca9f5516ecd122c380361099b866df9d09146cd120af85ba146821676b45bb1b99d59146c2be3448b1600f8b0200a851a0da925e76b9d3674685ba72d5daf3b5937abd0a96d497c6161a38686497937a9eb92f1497ce425b691c68daa2d645e925d6bfdafe7709dae10c9add4efca962a893bd932c37a77f83b20e39e59901ce4eb124fc73f191c188bced63b394cd884c93ab8f90feb8361373a2894224caa229e194294dac75ea5594b5492d24a4da546f261a78551aced633e8f414dad46e4da94628e793bd518c75ea5594cd4efc75e84d536b51a8aca4da822a7e7536b1d78aa24da93be4de939e07a946289f536b8a1aef652b524b4da946ebf4924a51ad46a440a3aa48d546f1d7946e941a137a55949d51be30e3f7946b89aa22a1d7a28e96e81ea518cdbe84d545f1bca2114efe22e4de536b3938a3ac128ac6a9d875ea55870a006803e4ef82021b5936a26b53bf28e8e4e384a1f295689aa26da5224daca6675382963d85313384820149cca32bc4a4ca9fc52278c6a5013a2d45e3a2a5064894e8b3a293be1c0927251b931251a945e289ac6e43fa2a299a936a3b1822a7e796de5185f9f28e8e56a9d543728eb04d4c4d27251b945e8ea90fe8a8875e5b8a9565185273517927251894367e79312085a5ce4da5f9f5178a263a293be51aac6e445907e49ca43e518543749c94623a293be88692254c4ce8a4ef86621d7a766466931207a8aaa712540b28e8e1226d52735178e4e3a293be941922649c946abbd936a28eb04949ce5064898a263a293be3b8a1cea4b862e4da4e8b3a2927251a52bb3b896113a2d45e4ae936a9d594623a2a87e51b4e8b3a293121b1a4054aee756518945e2a5927251aa1e64ab946d49cd45e2a58e8a4c4a756518875e3b3ac828a2910236fa22a89aa28e9ef8f0207a813231a89b626e8a362a9940a50d910ebd192724ae9dfb1b0ab453a2cb1600f851e145945e77e936a2c5a7562bc851e7e78e26879946e36f8e8990eca9690e4e8b9d594622888e2e195a8e63a25f9f147875e006803e7e78aaaa0fc20226e5f9f9d59462517a84251a5dfb147a756518862613b9dfa51aaba6374a83e7e75dfb9d59462a119226ba79df9a0fe756) (packedGroup 6 0x7a8aaa4ae89ba387934908ece8a08f82360a3923a2a58a222528ad2440a26a146858a1c7a85208e471f2bc8b0e1628cde2a58a222528ad244190ba440a22a1d794568b0933a09c8276b2d81ea04c871e4c39dfa28d928a9c189b54b2c666c09458b2a58a222528ad2440a22a16292ca09c530f288894a2b4910642aab9650a8bbe443a4e6b5b92894b2caa62a58a222528ad244190aa738942a2efa4e6090a499162caa63b385894aecac64ae526f3b5a48548ec28e08d8e8a08f926e48e92caba7930e52e52cb0a38e8a08f94b63b392ca4ad94494b2ca221d7ab0256491014adcaa6162e3aa162910149bca96288875e1d9a58ab8594ba43f9102846a22a89aa0ae557a1e652d8ece9ef95923c081324ca944946bc1ea34ccdbe22642a33f4a28d08fcb0e0a3947e08d851a3a28b020a8939a34c94ae3b58e2e33ea486471898a42a90ba28c8e8a2adab9668aa04650699ee9498e921e8823e42742a33a282360a382a2146949e3b38aa6527875e1d98b0e2bc91ae23688de0578ce146bcaa251f893225fab9668a941a46b815e06c88c675d92c946bc7a21d7876623a8c6a3c0919e46b90be4579c71162caa21d7876688aa26a09da5f63c042a32c3947e2bc9446214893e2a782a252b939a5278cde32199f24d642a32ad8ed6a98428f49b82361468e8a0a8949e3b38aa21629236083a30e3f7a22a9ef813239d9446214828d39dc75e1d992b5162d49e2a88ece2ad875e0af858a52ba242470a22a89a8e769ef8f0251188922149976428458b0af875e2c58af21bb8746990a86a26a89ae1628e250a8c23649b8e8aa8a94464e694ae38b8ed626282a250652939d894ad49bc2363a2926e4a4939b2b1ae9e3b88aaa5845293a8a8a96288930e516893aac0a7b243f934a846a41e1b1a30e49382be1cf874a4e786160118e3608585ce0ce92914c3ca96508526f49ba3a94adcaa6a91526f4408a9639d823a24e939939de22a1d78766260827604c8aa6237423b2a5910288aa2c289a90fe2888ab61d78b0e00d94564c38ece8a2a7be8a38dbe3c0813207a89b631a8a3650187a2443926e0119dfa10792b6113acda110999e39d823a436539b2a5910288a82762a5910288aa2c21d78a22564933a441a38242e90fe2ad81461c786c2653ae3e88b884a4e6a02a4b6898650a594f2a5910288aa2c21d78a22564933a051871e1b099d5564e26a88a8a963b3a7bebb18f0222499e1508ce2e87890fe8a896d9507c66a1ce52bbba792b94cacaa699f49cf1b9a6ed0a3c2823a28ab62c3803600a842606381760a38fde3f990a243289ce65399521278909212c66aab2474f0ce84c278f423721282361d3932a28d941e4468a96440911688a907e09caf1207a875e26b89b62aa8dbe8a29399507d32a28d875e50793794cae4464ca8e6628d8662c1295fe48d541f49caf1207a90729d189b54cad5de52b530b38d8632564498b0068a361d789892a2c75e006898b00f8aaa26289ad212c236146884a523489b2a8a28e3f591b68b9484b28d875e006803e21281ea2268aaa262d9a226a489b2898ad652f484b28d875e26b89b62a28aaa36fa3aa8ba94bd08dc51a3a2875e212889a2aa932a08d948e508894a287ad12440a22a2a5a7b209c898a4cc42373a2851a1d3884a226932a08d9a2a81186621c442373a2851a4ca8a222528ada3a2851a4ca910288a930a07a82354c2caaa1d789ba36f8e1e441a38242e8aaabf581f64c2532b2aa875e50794b251f8a2a2508ada440a22a2a5a7b209c932a262c1ea712489b212874e1468e8a226941e52c947e52d89429109a01226c51a3a2889a523942252f894a6808ece2a4910289aa8523c0ad865138c6a4b48aa6057add5226c51aae5875e2628aa66ea8ece2269a2a80b86626f2930a7ff857e15e89b9226caa2446a28a4408dbe88a8899262c51aae58e8a262a37267aa05e68a8bbe50a94063b3a2116f2eb961478dd2ae9a0728929a296eac662527a49a50a530b198932292693090bdc2160bd59a338782014d6cece2ad8852a0e49c3897add1212c74e1468e8a212941a508911a43fa11a27087f648649c350694222a592ae50c911a445907ebc4935a399a5ce08a86f250a88ff3b3adb1212c74e1468e8a2128a1e25088fe2148a8eac090fe44590be41faa529a3816633d99a2bfb94c6ba993922709bd249059a3ac090fe8a88ed68fc89d2bb148ff3a2851a1d388fe21253bf7bd9f5a10da03123fc94228788fe668944e5158a96a4b92ae18ca2464d88ee2399a5ce4ef59a32c38036109875ea8a898245186da668871d23fca1e3b38a92680910288aa26a3c08c6a23f59a31029ee523fc75e9ef8132b2ba92e198944d212c75e23f9446a8a89825278ece45192caaaf8849475d052aa7484b2a88ece1d787663c08c6a2125147260815e45148ff1468e8a1d3893621487a223f9236b1490d34348fee1fd48ff523866223f9d3243448ff57794ae24d88521e8a68e23f8cf605991d6))))) (q (q (packedGroup 3 0x2a5894a98ba58a43f94c6846a1e60a3458b08f823a1468e8a162a30e84690fe5238a2686eab0224ca79a513458b08e851a490823a146823608fae9e5318ed63a28ab60068b0e2c5803e2c08af216293921b982be5d1a2ca8b382028268a8207d984e4b4aa2e6c3944e2148a9e8d881463f09946419458b146823a3a2823608fae9e53182be896933239082163b596da47091c6908a36aaa7917a4b492861a09c4d0a3e0ae4e4423f146823a52f8e8a5238ece1d78a268ea910256492b6513423b3a2823608f8a222a5923a2528ad243f91028a8a22a49b823a8b08a961d78272) (packedGroup 1 0x3a2851a08e858a52c948e252823608f828e490ae9e5318cfa2898ada43fa2a2240a296059a9364e4428f08f8236146823a16294b23a2948e)) (packedGroup 0 0x23b2a587f684690fe9f04237)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,359509389083567217708036),(17,25952604724),(23,25811808799),(24,43515152909),(25,16039071025805),(37,29580667013),(42,53842580),(43,25814925356),(46,8322452569614),(54,4331880542538669210),(64,9434640309557764),(72,16453804856975),(74,104107),(75,7224499296082059),(90,13975596903566),(91,15970888682632),(95,27971652747),(97,1912739255315243537540),(116,28937616369683),(118,14114521433243),(120,31588443803),(121,8388202041261710),(137,4602480794112179866),(141,105667),(142,25468447),(145,37595654152),(146,6838365632402564),(150,31854777994),(155,6678160353292),(159,300165313096909645905939486882),(161,17077693471),(162,74989070),(168,112523796),(170,11016497343630),(171,13078217176214),(172,13078217176206),(173,13078217174158),(174,13078081645710),(178,20075359784997),(179,10915271776421398),(180,82375715),(189,4264468486327351),(190,17555867407561),(191,2198916836179791387780),(192,12849174750972420),(200,12392635386500),(201,15692245061797),(202,15691170269828),(203,15692244011652),(204,15692245060228),(211,16039741299332),(214,24471752326),(215,30917873831),(216,30914203270),(217,15829951401606),(218,30917873286),(222,22290909705),(239,2143142811835331269158),(240,5334236069668079624),(261,45176458),(262,61429931),(263,31452124810),(264,32127669901),(265,61429386),(281,8742592823282856),(303,6020792505978098246),(311,22005416226861),(312,8775229330510472),(318,10774259140945426),(322,24474904210),(323,32528492723),(324,16654588274322),(325,32527967890),(366,33474056885),(367,8391306798118),(368,8597928077978133),(383,13081444705446),(384,26198391443512),(394,17078481461),(400,8318657934759108),(407,8597655513548821),(426,1922197201079376878724),(440,109378101),(447,17480564687006),(448,114241),(452,3982991629779512),(463,6803527684145311),(467,5992758082032681),(475,11406962991569417),(476,34022453428),(477,22278552193540),(480,27567404677),(485,16798345965701),(486,15695473642116),(491,31182898824),(494,16934840380551),(498,15833181032070),(501,108281366),(502,1922197203003926977668),(503,2319542588088194263202),(504,16593130200719),(509,75013663),(512,2356526184165360102050),(513,17557486934716),(514,13484010926810186),(517,8671397023158934),(521,8671397021059734),(522,8741766837915785),(523,26332602871888),(524,8742248280051849),(527,15970888681608),(529,33215058601),(530,17549419966133),(534,33342007),(535,14256965449455114),(540,4402140566990183081),(541,16108059989642),(550,32827412),(551,11688643994617868),(553,4546431737973992488),(554,32260022326),(555,31192879752),(568,16245767637132),(571,16448427742887),(573,7516304312351366727),(574,13237654151786025),(575,6367751110682802753),(577,11759150178274318),(578,11759150042745870),(580,17487022105231),(581,4512023977605018767),(583,16383207118022),(584,14321487285390),(585,16383207117966),(586,33317919),(587,49684),(599,2021137678232226313),(600,27836912270),(610,66425539),(614,34291154103),(624,26336638064732),(627,25952349855),(635,74521213),(636,17209454072986),(662,7775923224086),(663,17418432641197),(674,66433219),(691,2183901962205182025),(692,24202299093072),(693,16802689044),(694,47270113360),(695,12674635349135400),(696,7011619336587609122),(717,7191378908192300),(719,17076642335),(729,34017217212),(734,92601977),(750,8743639365712),(755,4298616958903318),(756,16455554414746),(757,27030023335),(758,17143556845752),(759,4367979984651125922),(761,4602520039787431074),(767,8989434380905630),(769,8915760659911330),(778,17074703667368),(779,4476028846138249758),(783,7516304245514867754),(786,16318115461274),(792,22967492581902),(795,79369561411658638195984836332548),(805,8494304110137992),(809,4367980190405057186),(819,1206541334166902364538018),(826,17349582624940),(828,12531150968997),(834,4477018226328098),(842,4602202692574348450),(844,64289300),(847,34154340046),(848,62740106),(855,8319482697146936),(860,2183725627356782640),(866,2356453950447467725986),(874,8743240101407),(877,17549015738547),(895,3419218110326792),(924,56537420329),(925,32400311948),(926,2356363878522562372770),(927,16588961583789),(929,13237654560993321),(933,8316591343426061),(934,8883468424041140),(939,33484296376),(943,276136600307031751799606276),(948,32806881925),(958,51035564140),(962,4530145099213014178),(969,34021169340),(973,8847524773337740),(975,8744167825439),(976,51304526958),(977,51304524910),(978,26267917806702),(980,2355930650802384614550),(983,34291182830),(984,34291182782),(985,34291178686),(986,34290130110),(987,17557085609150),(988,7009925527627107332),(989,8989433307691170),(990,16797136939154),(991,8918857740808885),(992,7298155903778819076),(993,4439649723675660455),(994,6677608541198),(996,74498572),(997,203529),(998,207625),(999,16243072505901),(1000,201485),(1001,33474581161),(1002,207629),(1003,16797136939187),(1006,12425522539954744),(1007,219929),(1009,100465172),(1012,219933),(1013,221981),(1014,75282444),(1018,75297842),(1019,221983),(1020,1034821363151667218948),(1021,203557),(1023,1197068930767223180581538),(1024,16808962591),(1026,215849),(1028,217901),(1029,32817695),(1033,32125832838),(1034,17549418643098),(1037,158489),(1038,215861),(1039,7754883078363245),(1041,8116428886559),(1043,196407),(1044,211771),(1045,17074515509),(1048,8322452575263),(1049,14539542089475146),(1053,8456780437053497),(1054,29672001),(1055,222017),(1056,15965241806889),(1058,15142489247909),(1059,203589),(1060,2237907218665072132),(1061,6694807135343118),(1062,22343102517285),(1063,7588219999861902358),(1064,14680279577830474),(1065,14545112125716562),(1066,215881),(1067,219977),(1068,213837),(1070,215929),(1071,211791),(1074,217935),(1075,16383070510219),(1076,87858719),(1077,8812409392289963),(1078,7444104811786046486),(1079,15102492042896458),(1080,6415949295078020),(1081,53842549),(1082,201581),(1083,8883533781231779),(1084,17548070436506),(1085,62216363),(1086,24472539303),(1091,8328099959337),(1092,16934035078791),(1094,92336737),(1095,51036093044),(1096,7335878509758284834),(1097,8914589604466853),(1098,8742454443479208),(1099,203625),(1100,2337880962503791962772),(1101,16593392077966),(1102,45176463),(1103,276164999178890799391201314),(1104,74512949),(1105,32400312493),(1107,5534368496761215020),(1108,8742249091680424),(1111,217969),(1112,8743639365687),(1113,8812271953353370),(1115,13043277855),(1116,8670640292572295),(1117,6561611630813140517),(1121,10252244262924),(1122,1792762621681473227908),(1123,572496579138410235064342),(1124,4330716830105901632),(1125,24133140),(1126,13033810964),(1128,8985302347632287),(1129,17078435348),(1131,64301693),(1134,8740416827447),(1135,1792817403956320604804),(1141,108327981),(1147,26217626668),(1161,6334017715732),(1170,8597655107217461),(1172,23129511976),(1173,17419631389277),(1175,34290894529),(1180,16257412628),(1188,17480951316511),(1190,4566420531510606008),(1192,34291942078),(1193,23932512403),(1194,11757088458445326),(1195,17077420636),(1196,17078481505),(1198,17557481424577),(1202,8330248737300),(1205,16039070763685),(1206,1953810393606384010170935),(1218,4265292310277680),(1220,17144072184964),(1238,4405824181542477),(1242,28325466644045),(1247,17076640865),(1248,7366612117959830),(1249,34020880053),(1250,13288409755807),(1263,31724753965),(1282,33471687316),(1287,13288409755317),(1293,12251945527828),(1303,17557489020575),(1304,17488218487932),(1306,34276208799),(1307,33483494083),(1332,8743779074616),(1336,193345),(1344,37612711432),(1350,8318658068973723),(1399,33354305),(1400,27567387191),(1401,17076600342),(1402,33352735),(1403,16265800223),(1404,8601760459286),(1405,99910192),(1406,15988977695),(1407,17068063),(1408,2256065243977379893),(1409,8744182514232),(1412,17209723291294),(1420,25953398943),(1447,17419511101602),(1450,15692245060235),(1452,15970889732744),(1455,26288991300628),(1457,33868019756),(1459,27836125838),(1460,50497638455),(1461,29584583189),(1462,51304524879),(1463,51304526969),(1464,100204153),(1465,8988604112405666),(1466,1551522717984595011465749),(1467,3429150839850746015),(1471,33468542645),(1482,33873296556),(1485,65367733),(1487,17143552896681),(1495,25811284511),(1535,6344753740015655),(1540,2356454056207012955298),(1543,2356454056204054389922),(1546,100204142),(1549,809131751367611575382086212),(1553,1163753641468051568006276),(1554,4185821531942964773),(1555,8918858411901613),(1615,16589356357258),(1616,8456631705690669),(1621,8883537143519924),(1622,2538022350375428),(1623,31869745368),(1624,11760047558270534),(1627,28960484291127),(1628,58550957),(1630,19257708522516),(1632,32915090975),(1634,15349720893485),(1641,17077424183),(1642,12938333148711),(1643,17077420575),(1646,34291965118),(1657,11825856020),(1662,16270781960),(1665,32123213455),(1666,8985303285055118),(1667,17557471449255),(1668,11759150581194310),(1669,24198321796),(1670,32916173409),(1671,4600510672747445892),(1672,34022478008),(1677,3320501219773927944),(1679,17557486935744),(1681,17419640345754),(1688,3419218116623894),(1691,11758256690334734),(1692,8915690192988820),(1700,16267636232),(1701,11759356336706062),(1712,17549015732391),(1718,61429391),(1725,4257883673818323468),(1727,13079560656941),(1739,3429222032945999884),(1740,34288803523),(1746,25548641325),(1753,11825867295),(1754,8742585427906725),(1755,37606420021),(1757,8743236705869),(1758,6678160371231),(1759,17144220058281),(1760,32400315049),(1761,34273574542),(1775,73726517),(1779,8175716446837864),(1780,17555458440846),(1785,4566138222613435524),(1788,27836910734),(1793,16383207119558),(1796,6802426153430572),(1801,16863704746628),(1807,2291726594403672869984),(1809,4402140564700557365),(1814,4185966406041653301),(1822,8597653223958581),(1825,15967657738281),(1827,29584607877),(1829,4185825808123712036),(1832,16449639108775),(1833,8988400770710690),(1840,17552505393319),(1844,12942122228784),(1849,2355857465655110167081),(1851,6803734648614960),(1854,14316375971973),(1856,14251951460487),(1860,6626916073285685),(1867,9293627405898246),(1902,13766353031812),(1910,8738247354118709),(1911,6627330270226997),(1912,8316453934667821),(1913,8738255413493811),(1916,6697697403760681),(1917,5263905602373962253),(1918,8316799010820748),(1920,4265087366884905),(1923,8175716446294061),(1924,16243074091053),(1926,8597929985124405),(1931,28672829470740),(1933,16239844940324),(1943,8738116886360620),(1944,4185825793624263717),(1945,16860476166309),(1947,17144221635222),(1952,25549696675),(1953,33484820664),(1971,34022738648),(1982,34022744805),(1984,16929735394966),(2007,49370157),(2022,6697698986061365),(2023,17140997254806),(2037,16798740181561),(2043,8530729735639207),(2044,31326309001),(2046,33733826186),(2063,13080903896105),(2077,16386940523057),(2079,16861146204804),(2080,16173281397397),(2081,17209723263627),(2082,3419217036585992),(2083,8330913534486),(2084,8738942892437561),(2085,50497644599),(2087,10844765593299476),(2088,25923497519638),(2089,14539263309539862),(2090,4566173758381447842),(2091,75001375),(2092,4566173758384342178),(2093,16265806389),(2094,4602590340760058056),(2095,25543124622),(2096,196383),(2097,26130210142261),(2098,17077386766),(2099,16999530720926),(2100,26267918594670),(2101,17078481439),(2102,33735927442),(2103,17418428455620),(2104,31998186126),(2105,5984022775561750540),(2106,26195162865741),(2107,181021),(2108,1145021352219998379661474),(2109,7118946850904203),(2111,6056052023318),(2112,16524812852395),(2113,62215823),(2114,1178133293932505727583386),(2115,2291986424548069919),(2116,12668319590960),(2117,8742249091680456),(2118,211743),(2119,1145039672863351646028962),(2120,32930355365),(2121,32930621074),(2122,53303467),(2123,26486067365),(2124,8318658068945035),(2126,27432946341),(2127,1197059743847644161737890),(2128,148836232629342489267663277060),(2129,191283),(2130,8668436978553479),(2131,26488164517),(2132,2864293521990912599081),(2133,62215821),(2134,30914203279),(2135,13012184418957),(2136,8812409388370586),(2137,7614145052086405),(2138,15693453019797),(2139,7826072018957450),(2140,8882986295580325),(2141,30917873289),(2142,31320526479),(2143,8882986581084332),(2144,16455825723560),(2145,16934840405142),(2146,25682597543),(2147,17066527),(2148,37732249648),(2149,24206191245),(2150,8812409388348557),(2151,51304528502),(2152,31854777999),(2153,8777846443307177),(2154,17143951617705),(2155,64317077),(2156,17487022118121),(2157,4548370808365475988),(2158,92324432),(2159,1135521152922278378164374),(2160,8811378326984331),(2161,8742248823245992),(2162,17557083487415),(2163,34291150495),(2164,17487022116011),(2165,15904052170390),(2166,32123213453),(2167,19257710881800),(2169,34291942071),(2170,33484826808),(2171,33484796085),(2172,34290888885),(2173,33484290196),(2174,34009868948),(2175,33480358093),(2176,13027257364),(2177,17212682104501),(2178,12362464788),(2179,26130479638620),(2181,8743643546168),(2182,31752735),(2183,8738860575),(2184,3393051811661551748),(2185,33484271767),(2186,213789),(2188,17143955554999),(2189,219935),(2190,4566420599288202402),(2191,1145021226120241752917146),(2192,51304528505),(2193,8950866227009601),(2194,8606340933729),(2195,34291176167),(2196,16035842445477),(2197,17078478879),(2198,33320501),(2200,8744182540380),(2201,74989078),(2202,213885),(2203,24274784544860),(2204,8177645703238280),(2205,16389007903),(2206,16791661087),(2207,17078478945),(2208,8743777746454),(2209,17078452791),(2210,16808994913),(2211,74512916),(2212,17143558676681),(2213,100204087),(2214,17419645328060),(2215,17143558152393),(2216,211839),(2217,81591863),(2218,17144230548152),(2219,75297834),(2220,6673319869972),(2221,181057),(2222,25461304),(2223,21516594315),(2224,74496053),(2225,17078469151),(2226,15212553781407),(2227,13287462878874),(2228,8606200393247),(2230,4602202831495201954),(2231,100204145),(2232,13081980202549),(2233,51035564124),(2235,6857161249587763780),(2236,42979328567),(2237,4494221511301360290),(2238,220001),(2239,25279622709),(2240,8736751126),(2241,4602449191089046690),(2242,11759150178277958),(2243,146463),(2244,4473985259880607797),(2245,146201),(2246,73709588),(2247,24738015753),(2248,24474904213),(2249,17418427929740),(2250,17071112760),(2251,8493546444507276),(2252,32805849109),(2253,12362721288),(2254,15146121791628),(2255,64068297),(2256,32805853844),(2257,27836125855),(2258,16380481000975),(2260,8989294401258658),(2261,34289608370),(2262,14042977610381),(2263,32125832847),(2265,25443860),(2266,215863),(2267,47270115416),(2269,33325623),(2270,17078447647),(2271,8777913827689634),(2272,215833),(2273,8328099950100),(2274,34291969262),(2275,25953399457),(2276,50688673),(2277,17418834507931),(2278,13462462548210753),(2279,33342017),(2280,17075307039),(2281,92601921),(2282,180321),(2283,14114515931808),(2284,4367592540483716258),(2285,55465276526),(2286,17418840037084),(2287,33354337),(2288,5912916810046411272),(2289,15695473642133),(2290,17418840553660),(2291,2183901753897938985),(2292,16310720352421),(2293,6777679272678298168),(2294,13237654829437496),(2295,42176376373),(2296,1173570164624520418374),(2297,34276196511),(2298,8599853326224020),(2299,29584593541),(2300,51304526966),(2301,4259569428766956105),(2302,7755432154174086),(2303,108293663),(2304,13042216479),(2305,8989228222475422),(2306,34022717621),(2307,7754676515717769),(2308,8743641198648),(2309,8989020060222626),(2310,16309645560461),(2311,211767),(2312,213819),(2313,8734904183327),(2314,4602166747720937122),(2315,4300609823728662),(2316,109390428),(2317,109361172),(2318,31769108),(2319,83948097),(2321,31769153),(2322,74525276),(2323,8743777786945),(2324,109085240),(2325,74744376),(2326,17077404213),(2327,16245767606917),(2328,99923980),(2329,75299378),(2330,42966741033),(2331,6678160376368),(2332,2338025220634566034594),(2333,4402140498267818132),(2334,17419636415130),(2335,17419644008629),(2336,13700725567154),(2338,16593392079502),(2339,8606340923957),(2340,6838228192924806),(2341,25854794035223),(2342,7748892108296760),(2343,1736988809896566747177),(2344,38154844180),(2345,33480358089),(2346,17419646130381),(2347,13033558548),(2348,603209015174944096787180678),(2349,17143962128088),(2350,17419646132941),(2351,38269120560),(2352,8918790362464949),(2353,21314997874214),(2354,12666706874889),(2355,22070777883668),(2356,74511892),(2357,8918925657080994),(2358,4265293525314068),(2359,34019047579),(2360,14254899285201924),(2362,196465),(2363,2254616687183403767976),(2364,19549138301020),(2365,6893260554543341129),(2366,4403550420479348917),(2367,6836922120737924),(2369,49695),(2370,275947262060640302925351940),(2371,7775924272662),(2372,17556950855864),(2373,17078469175),(2374,66450068),(2375,66449941),(2376,6768412300234901),(2377,5912387943879447048),(2378,164637),(2379,84195348),(2380,25876135973417),(2381,6330930716692),(2382,13042229279),(2383,4403973803595633324),(2384,3699788614817092742),(2385,17144223985781),(2386,100204150),(2387,17557084282527),(2388,1569562788739218667510346),(2389,27431622797),(2390,33484794537),(2391,24198319748),(2392,3898442266671648901),(2393,8743639365663),(2394,4473915853198091820),(2395,3419217036333576),(2396,4566174034208326818),(2397,17419645328053),(2398,92601969),(2399,4439367835044630166),(2400,8743771454998),(2401,17071126559),(2402,33341983),(2403,17419504545461),(2404,33350241),(2405,17418427925173),(2406,13079022693929),(2407,73695800),(2408,4476539340888646),(2409,13219555268757),(2410,34291964085),(2411,8776947720344196),(2412,8671259586043542),(2413,6838846671109764),(2414,99678836),(2415,50530153015),(2416,4602484306071098538),(2417,16451657373322),(2418,13288409754281),(2419,34291936927),(2420,17557083483807),(2421,4602590134737405090),(2422,66439881),(2423,21318890188326),(2424,9861881797832726),(2425,8777846453809353),(2426,17144231355081),(2427,8318658069502604),(2428,1778638961920136043339849),(2430,26488166565),(2431,586654635782144363358242),(2432,17067308312628),(2433,14041903602308),(2434,19253283287048),(2435,17548210693279),(2436,8671259586040470),(2437,2356453947417630436002),(2438,8777846453801656),(2439,1197059743811014392115362),(2440,917894588508015175471750),(2441,17557487739597),(2442,16524806543015),(2443,47270115408),(2444,4330717392616596032),(2445,74768961),(2446,17143962102441),(2447,8918789685604514),(2448,17553179361439),(2449,2292128675074182199),(2450,15695473642125),(2451,13042198540),(2452,17143962103977),(2453,27425327757),(2454,8460705125734572),(2455,14539608926469646),(2456,181071),(2457,4494115958587740834),(2458,51304528439),(2459,2356471858051344581279),(2461,34291184366),(2462,34291970798),(2464,17556947710136),(2465,7444246582619846738),(2466,8246085593143434),(2467,22967089928777),(2468,8318658068952716),(2469,34020380877),(2470,7444245549811277389),(2471,17557085610703),(2472,51162429520),(2473,7588327068161577540),(2474,8605529323573),(2475,16383207118025),(2476,8706511870202504),(2477,8918239394499204),(2478,17419511098029),(2479,4476744296083512),(2480,38277527640),(2481,110164596),(2482,21663444424796),(2483,16807671858),(2484,17350658477748),(2485,13769684058143),(2486,14539748247905354),(2487,2273100658525167758470),(2488,6777679134029016629),(2489,16313948932740),(2490,12651910679049),(2492,211487),(2493,180767),(2494,5590347444507141142),(2495,437583886994050174089580015671),(2498,2264094128876231427234),(2499,15692245060237),(2500,92565023),(2501,4602343361617167522),(2502,8989152121286306),(2503,8744176234551),(2504,17143958958249),(2505,33320479),(2506,24738066999),(2507,17555867409094),(2508,6678158021151),(2509,13288409755305),(2510,17209723291290),(2511,16593392081550),(2512,51168733239),(2514,37604060725),(2515,25456159),(2516,146017),(2518,34018282172),(2519,3500820990655270020),(2520,33354271),(2522,51304522295),(2523,17075301919),(2524,11842330325548),(2525,99940917),(2526,84211220),(2527,75299444),(2528,6486454134968454),(2530,108330614),(2531,49717),(2532,34289608243),(2533,34009868821),(2535,161565),(2537,17143548969655),(2538,17418434214069),(2539,13033826838),(2541,16800312885),(2542,38283821660),(2543,74512908),(2545,8734904183318),(2546,17060359733),(2547,38553840719),(2548,17077430327),(2549,12668289183285),(2550,42000941),(2551,16589218977928),(2552,28947167342612),(2553,17479206497888),(2554,2183901135422660664),(2555,29584595589),(2556,19253281713684),(2557,58556086),(2558,7755433225818245),(2559,31856872077),(2560,16792832002101),(2561,16042700681366),(2562,8918232810738852),(2563,31993691761),(2564,16860476164740),(2565,32928516757),(2566,12942121703469),(2567,4331669505019564182),(2568,34290096299),(2569,8744182530615),(2570,32399263913),(2571,12942524358284),(2572,26130210396717),(2573,17556546639550),(2575,8600131428492420),(2576,16808985141),(2578,2310066204541503747210),(2579,49305127),(2580,51035562573),(2582,62740651),(2583,34291167934),(2584,42018869),(2585,17557085586079),(2586,17552642490527),(2587,8606189382175),(2588,12531145402391),(2589,6054844590623),(2590,25461303),(2591,17077420599),(2592,13248581629667860),(2593,16249252828836),(2594,16249252829860),(2595,11759150178277902),(2596,11759152459979278),(2597,13033827860),(2598,8811378326978195),(2599,13033827893),(2600,213089),(2601,8493479469601440),(2602,529875341137308364835844),(2603,17419635882157),(2604,13033826847),(2605,31452124819),(2606,33071927958),(2607,1155105406016475394101),(2608,8916789704091827),(2609,17074570515112),(2610,25543392915),(2612,4474296098824),(2613,1903695920945711835166),(2614,7614145052117161),(2615,12666437397043),(2616,27971654791),(2618,16270803511),(2619,62740111),(2620,8847524773337796),(2621,16593392341673),(2622,6837403558417545),(2623,4602061611485199522),(2624,8595164399159828),(2625,8354455671621768),(2626,34291142295),(2627,4404040798364592804),(2628,25275996205),(2629,1125845330192522447229062),(2630,1792258148155000427652),(2631,2337772631475696007330),(2632,7048435559879264),(2633,4494257382739767465),(2634,25412061834),(2635,13042221624),(2636,6903391588219657802),(2637,25952075406),(2638,8989220301000335),(2639,16593399697615),(2641,24202299088457),(2642,17144229513944),(2643,8319278155668170),(2644,16592452820682),(2645,66450116),(2646,8882986581084364),(2647,4421988339404604587),(2648,16860746704530),(2649,17419509793461),(2650,11758256689549838),(2651,51304526927),(2652,13033034262),(2653,14389802781321),(2654,6944265306727588),(2655,32122162831),(2656,1178142553473661280545442),(2657,2236333553466789681826),(2658,32140284639),(2659,6489131755068493864),(2660,16241059239979),(2661,16241059190285),(2662,4584152904346225870),(2663,2347174807462878985366),(2664,8531073467240615),(2665,16593398612617),(2666,31316856454),(2667,31316856457),(2668,24471752329),(2669,30914203273),(2670,13971570371726),(2671,24471752335),(2672,32125833383),(2673,31320526473),(2674,2273315703205259193490),(2675,16036109831814),(2676,2272378919229405612694),(2677,8460566881474732),(2678,15691170269833),(2679,31317904009),(2680,16037322248359),(2681,4185826221005805624),(2682,31320527015),(2683,16034767653517),(2684,45176461),(2685,14041901505162),(2686,4584397127699979840),(2687,27690344069),(2688,58531461),(2689,4602555018950068428),(2690,19257710881812),(2691,8176061522465416),(2692,8668436978551967),(2693,33477986452),(2694,17487013709454),(2695,17418840009389),(2697,4493620553433827972),(2698,34020367043),(2699,17418425292941),(2700,17411979958944),(2701,55465270303),(2702,5664837106085992570),(2703,17074697114307),(2704,16383071587487),(2706,2273099319247519165574),(2707,42966740533),(2709,11759152459977801),(2710,4602484304986602658),(2711,4329518228758108702),(2713,15968463032361),(2714,4566454058410397861),(2715,17074032578728),(2716,6837678436326022),(2718,6662170105681028),(2719,4602519490029769378),(2720,25854794584129),(2721,26130208842317),(2722,8597930387777587),(2723,11016496293518),(2724,26130208047661),(2725,4566455164511287461),(2726,26267917533727),(2727,82375725),(2728,8883537143490725),(2729,54366859),(2730,14250475077274),(2731,26289259739679),(2732,2217327018047162325568),(2733,6803665794192032),(2734,8175443047174822),(2736,51035544109),(2737,16809237037),(2738,17549419966647),(2739,8671741968487078),(2740,8918926451890852),(2741,17557485631676),(2742,25954187449),(2743,3886432820818228833814),(2744,16593392080014),(2745,12392086159417),(2746,8954164493467679),(2747,16860475116164),(2748,2300968191668512165929),(2749,12942525929581),(2750,33876394077),(2751,16310720350852),(2752,24202298039885),(2753,100463658),(2754,17349986081484),(2755,17557083501246),(2756,31869745300),(2757,8883537127237285),(2758,16386422268472),(2759,34288008375),(2760,8178604548117156),(2761,4440069732822771878),(2762,34291155639),(2763,14937676148402),(2764,6626573416470666),(2765,4548370673212692648),(2766,16310719302276),(2767,8949361647612473),(2768,16654991451797),(2769,8316455413437068),(2770,42191352874),(2771,14936870577318),(2772,8176061789849736),(2773,25278367372),(2774,12600003089031),(2775,5161067333748805663),(2776,15284762661031),(2777,4566349675407170210),(2778,32527967893),(2779,4566240478411182740),(2780,16310720350869),(2781,15969944687270),(2782,32927468181),(2783,8742248270090378),(2784,8878992902910521),(2785,15961199514153),(2786,3429222241132948626),(2787,3284962043658266665),(2788,17074703650979),(2790,17074703664808),(2791,8425038900449928),(2792,7297070828166278),(2793,17350658459316),(2794,3393193098364350517),(2795,8636763336955020),(2796,9857681311420950),(2797,3716606468991553670),(2798,17350658451619),(2799,17555867407502),(2800,11759150581194317),(2801,3811454284592108838477),(2802,2337664474162647882402),(2803,12942524356651),(2804,7294592625479815),(2805,22967492581919),(2806,8989433314503341),(2807,8918856801286317),(2808,32807469),(2809,16515248194097),(2810,16515785065009),(2811,8742248823246024),(2812,4476031397501948553),(2813,13237654554444343),(2814,6627124107602489),(2815,4439682292277400214),(2816,2356472141043391890594),(2817,8989430085938334),(2818,3064198385737501530636),(2819,603190079448037519117337754),(2820,1848139513402002538548),(2821,313772882721724587718111466628),(2822,8668436843811463),(2823,6767930576764985),(2824,42966741037),(2825,4474338967370947237),(2826,3419217041059369),(2827,25854793257527),(2828,4258589430529481356),(2829,82400890),(2830,7587727005259697220),(2831,4602484787643795656),(2832,4566279105339288226),(2833,51035564109),(2834,8989227819822238),(2835,17067551),(2837,8142874720169622),(2838,33870135361),(2839,27567420085),(2840,22053720105),(2841,32408457417),(2842,113310324),(2843,47277458008),(2845,8605527999024),(2846,8918239392398004),(2847,6633282058657239600),(2848,47277470305),(2849,15183658518),(2850,13288409748020),(2851,16247378778764),(2852,11091473624769610),(2853,17212950538930),(2854,11406965541704196),(2855,15766341905044),(2856,4582847357196212289),(2857,4168023755380042898),(2858,16593392343725),(2859,16593123117196),(2860,82404986),(2861,74488365),(2862,17419647432892),(2863,22322158641),(2864,12365094924),(2865,16588950542472),(2866,16930540701334),(2867,3609291587867426870),(2868,16240655489549),(2869,7754883078363269),(2870,6485625594474541),(2871,29493698797129),(2872,17349582638764),(2873,32817676),(2874,3626534476444143750),(2875,8316453934678061),(2876,11759152459979295),(2877,16808985119),(2878,11429486858281),(2879,313804447231776306632085826210),(2880,34011454125),(2881,17557083487351),(2882,7755432699439236),(2883,2226153655237198024836),(2884,24204447887433),(2885,8314513383508493),(2886,3887602485956077457976),(2887,16525848596),(2888,8743228305428),(2889,11429486813737),(2890,8330248744489),(2891,31320001161),(2892,6767791527198777),(2893,39106591),(2894,4584117925593069722),(2895,16593398374030),(2896,3681987379683697216),(2897,16797134039173),(2898,16797133785748),(2899,16593130177165),(2900,17555867407558),(2901,4511425703684676228),(2902,4313616686946524808),(2903,47269525),(2904,17413589785257),(2905,34288009911),(2906,16861684124292),(2908,4265433113081897),(2909,44622381),(2910,34291154039),(2911,8495681052187276),(2912,26130210415149),(2913,26130208045101),(2914,24274784540764),(2915,4566455713055209645),(2916,16383207119502),(2917,31998188174),(2918,6633563740605292617),(2919,2273100658525167765142),(2920,1163920077342099568669846),(2921,83919405),(2922,617739736643976169898208916),(2923,4349224923859868300),(2925,297897265060095076944317444),(2926,33484282516),(2927,17077661215),(2928,32004639),(2929,2356454056204053867700),(2930,22859028525),(2931,4584117926534683309),(2932,26130479634524),(2933,16247378249356),(2934,6678158274079),(2935,3393052018089203844),(2936,4494257383142420137),(2937,8744167829045),(2938,8776811894903492),(2939,17487022085799),(2940,34022458039),(2941,34022464201),(2942,16807674456),(2943,8812479994763946),(2944,16593398635205),(2945,8777846451187913),(2946,24274782175789),(2947,47277458000),(2948,21998971152944),(2949,92324440),(2950,83919413),(2951,17137103098528),(2952,6486455583007782),(2953,6662239900486277),(2954,24275052692023),(2955,8742042127143080),(2956,13696692466830),(2957,24199899780),(2958,34291968236),(2960,24144415),(2961,65886379),(2962,10915890251713558),(2963,17066905076281),(2964,31186834083),(2965,16655527532197),(2966,2328711811237892155540),(2967,25854794590273),(2968,4402140566583830581),(2969,9293627406424585),(2970,32931145907),(2971,16798722585136),(2972,12392616454187),(2973,6415947799750695),(2974,16035841395332),(2976,3393052017814214795),(2977,4584394506690121759),(2978,21247109770),(2979,13494286078537),(2980,12943195449397),(2981,12668313299493),(2982,8738875113827508),(2983,34291942047),(2984,8741766838717096),(2985,83919415),(2988,10774465299375634),(2989,44897325),(2990,31316856463),(2991,16799419672717),(2992,34290916542),(2993,4299171016777293),(2994,17143961078456),(2995,2236405857767107429538),(2996,4602589652758660258),(2997,12942107236901),(2998,25953595440),(2999,19257716928020),(3000,612894588597052188140859554),(3001,12428825505865230),(3002,8605527993909),(3003,83944001),(3004,4406374601616949),(3005,16802677303),(3006,5992634760847917),(3007,30922330279),(3008,113566273),(3009,33350209),(3010,8736112406036),(3011,8315973302561420),(3012,42981425719),(3013,141381939357200504312589455876),(3014,6851957818337289749),(3015,2010854102992338743497742),(3016,12437631417513025),(3017,12437631417514561),(3018,567765169850665782503458),(3019,82377266),(3020,82377261),(3021,32795167),(3022,219745),(3023,32817717),(3024,196193),(3026,32791071),(3027,5666526436174920314),(3028,51438215757),(3029,17078477389),(3030,24204447889485),(3031,8774197058561174),(3032,7444423398232464973),(3033,8738597407),(3034,27833757343),(3035,2338007311234037280930),(3036,19251268447764),(3037,8744167829535),(3038,5992634760847405),(3039,3068225480511735821),(3040,25876137046581),(3041,17419511098025),(3042,6768341562759232),(3043,12943989465641),(3044,31993189542),(3046,24474634901),(3047,25277579309),(3048,100463661),(3049,33352749),(3050,8744174894604),(3051,16798739153017),(3052,19602128552540),(3053,2254473557844936955014),(3054,26267917806671),(3055,8989158834270377),(3056,25468981),(3057,33474046612),(3058,25456181),(3059,17140734323348),(3062,33474046485),(3063,41640816169),(3064,34290893493),(3065,21503433229),(3066,2301077830372430021794),(3068,16313948932745),(3069,16861684125861),(3070,16240655538221),(3071,8635318484949157),(3072,38141981193),(3073,34288004767),(3074,6803320015444008),(3075,17411979963040),(3076,26334344288841),(3077,17143558152361),(3078,4473915844742371369),(3079,11415094316069),(3080,16861145404036),(3082,13011110677141),(3083,34021159108),(3084,6332004454932),(3085,4582918413139369536),(3086,14320670939269),(3087,14321218568325),(3088,25443852),(3089,17281662946454)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s40943,get4 s40943 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s40943 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x3f8a11a52d81ea8e090fe24c80aa28d82565eba1b6033ab022f9a2725f058133b88a963ee93364ce84b65e18eee3b08a661b7a30e0838a264658fde52d81ea88aa42224c8a3602a82761ada1b626c81321018e4ebb09b7e2f9a4a675d9e2aa5684853eecee212d97863b886ee550a5065f444b73b8870a1b584b66ed97d23eea5065504fbb3b88fba41e97dd3eecee274c97e639393364ce8eee3bc8a7a2b1a30676b8f561bc9766770862e6dc829aaef97c228e98122858e0a8d487b6366979624c898286e8fba5eb5dc30a59b7176bcee24ce8eee4cda3063bc8a822998ac674faec2347a2da76b82ba82f89fe08a850a842981d76bc1a60659ada3678b6276b5d333b88ec2446911641faf12bc8976557dd5f63c05bb712d9bb674c8ee21c286d618b9fda980871628e9dc174cc4b66ed8ee21c286d65d69d328ea5dc35b5906d75ece6e1989d796eedfd26ee9f2d74ce2b674c8719754c2c27535bb73b8870a1b5a0166ed870a79d4eff875917112dcee21c286d612d9d527709e721a49e621858e4e3b0871641ba26a2a88efe36f8a3a3aa83e6a005e737989dc21c29bb6754867e79c9e771bc82c179cddb20b05e637708ee21c286d63bb850e175a015795cb4e3ae5e531499c61793c4ee58b5d533b8870a1b586467545e3f8a3a79ebcb5d537f69d521a65e2b3bb8a668b6ab123675db32a0822a76c82b977dc6d67185db33999db1777c03e006875e080aa15773ed5eba45dcb8d79e8975ec69a7f656d72a88ec2299a22a89a82725b58efd75de14e2daae5912dddc21c284b675e86f61858ee275d5d7b1c28ee275e5dc33b8870a1b586467f65d333bc9dc280d849e12a9d327bd5dc33d5a0156eec49e12a9eca6b69bb976ede4a12e9f5576cc612a5fab1d76bc47ea0696c5764cb62a415d4b2d88b5a17044b712d86f23b8870a1b58eee752ab6a07d9c55752cee21c29bb612d8ef21bc8a8208a82ba6b68e6618186121b59ede07d840a0659c565b1847e0f2808a88844b73b89bb67648f567528eee143870a1b584ee12d9fa9767d0528f75d4b3b89d49766c6468ae5d933bb850e3b8870a1b5a2e2752c6468ae983d6dcdd4a7649b7212a9cf1764dada732849e73c5bb73b8ac5912dc4ee7e9829a6ed84aa12dae121ab9d8f414906975ec6d68055d771b59d533bca0167f685de3d59e8a80daf9212e9d33109811e6f55d1b95f860d0c0cb3a0c08c99745ceceb2486b5742c68aa495d0311a90f53eacfaa40b5ce310aa85972dc45aa165caf2e68362725c01e3505c730fd83aa4945c6f177a9bd717c3cea6d5c4f0a682c1712c3e6b9e5c472a988e56aac42a10d9afa85a9aa96c4df526c484427ab5af7b369af610c9ed56c0ecda7cf5ae36b88446113843276c5ae36b49ae210b9b016b4c4361129ad163ed8fa6225c0b2539599700c65a5865bff2b98aea34d5b532828f5a247488b2229b4e814888e815488b6d4a0622229b596d4c8862249b5163ee24663e5bfb1479e1a17085d61a545c371185c2700853e7175be3777ae616f7e0ce1bd4adb2b68a92b625bdbbbeaf79276efbe86a868a143482f2a48a2220ba0d123dc9da23d5a1f0af9a1d043c10eba05bcb288a6bd200ea2a2005baf28caedd6eacaa2b745b9b25fb03d6cccef29705a0b1bb9a09656c06a6565b0f399a8216bac626bbc5abf03a9d012d1c44677d47772d187756a9c46285c5aa3699aa7969dc07676e5a67158ae25698c3daa784e9b3698e99693ca96abe5a4ba86823568dc076c085a2b11ea419680caa687f59f36cc823567bc23692c59e31d7ada9668caaeb3f599f085aadd65dcab6af15953057a32d653ca1eb444c9703d8c95651c662b4c458f163808a080477701a8775612e77e82b51739fd836a03091715d1c3dea6d55933948bea7a1555f74e9d0e0ec955ea719a25557dd0e74e838272e54bb25ea29d52dca9669854b31309cbd516c3e681f5457bfda3e9513c08a160832105bc086234816e9b9544b112844e6af452f0e1838268d43bf14b853678e43930e483be772838a78a43bf0df83727dd43937a49e4e0e89d990e3c38e0e483be0ed83b269343930e39a4a79183ba79d438f0e383920e1838a69d43930e39a5a0e59f390e3c3820e4838e69943ab0ea944a72583820e49dcd0ead44e798839a0ea9e51513dd9276383b6767544b0dc837e6125423a409c0d501d13a0ac939f09884154e6d39a7a784aa6e6539b12984a26f8536b113936a12984a26a9536b6ba84aa6a8534b7959f8612e9bad4ccd616582885a588532b08aab894c4dcae73c84a6752530fa32850a7454bcf13b821a188ae426798a462f352b7083a2814a2cbc21368d75431d0c6471a4f54a1ce3608590d949bc9aa16689ad48eeba6a0f517b1d7801a00f8202ae989b53a2c1f69364b17b8a9119240cd12834484307aa4ad1c7ca1e9a390be4da458b2a38852a4caf623d290fe2718ad1146ca3e210428f2f1a52508fc75e006803e28e8aa626a93122a9aa15) (packedGroup 6 0x3bb8ec2465a30e3d381ea3f78e263d489ba88aa4223da8a36bd38cca3b4a6e5478c2224ce8fb53c1c2223ed91e23c1933bbcd933a5e3d562a1095594cecec213bafca085862256e8e3690b4f072998ee24788f0648ec03e006875e48e4f07478822298084b63b886de3ed8aa23bb8a7a2998f0627d89fa28d933a3d38e264658f6a07aaebe11d8cca26e879a002800e005807a8b6a3529e0835a2e98d86a454f6b3bb8ec229991968c381ea3f789ba88aa42209d86b604c840612182dab52a14e8b6aa7eb804f4f2a88f4e3da533b548953e18fa72a1ca9dc13daccbe3b08a66465a30e07a8fde26ea22a9088b6e09da9961ad4f4f2b98eee3b8aaa22d3ab220d783aa58294d6586a2d25854f0747882223b886de3ed8eee3bc8ec22998ac686d81ea68584263d4933a3d38d266ed8dbeaa8a28e3c18fca548953e8e09bad3d4ca663b88eee86d90ee3bc8a8229e8ac69058e268b6a3523de89aa3da80120758f52a0187b6b808799478c4b63b886de3bb82221438fb63b08a663939e867778a3a478978e00e82da0b88f7a36f91f63c1caa28c38fde88aa26a09d8f06678c13231a84855e3e3065e351e3bcd8e4e3bb99e23aea30630391e248059e33bb8726bb0a2da48bafca480578f8b6a6821c9aec1425c06a3fc455313b85bd088c4b63b88a6639986ea088acca7a089fe19e90ed088c4b6b5999f23998eee3b88a668b6855227f9cb2088a1b53a3df5a6f58e7f1289e89088c4b6b598eee67ca2da399855227f9cb20888d263b88a662b19bb6080930eaa88072ad484b6b598d261548eee67ca2da39989fe72c81ea299930e088820201c8ac66ed807e1ba822e34783623ed8ef268584263b8aaa239f8ec2aeb908273994d692394e539fcfb62a891951eec00a957455367c8e7e15487babcd8fb51eece7e12dad6634786ea3998eee3b88a662b18e8e1ee8a3686dab6a181861201183613a3c4b6b598d263478fb61ba8e663a384ea919a30d3a3c6061848046856a9b640597b65e3961605d9095154c4b6b598d263478cf61ba8fb6154953254d953e2a88a668a2ac8236f91027c4a22a28d827254a81ea1c789ba678952d39fc4b6b598eee8b68e66715455312d8fb639f86ea3998ec29238dd22a881f628c8656450a33657c8fca27a903a42e8e8e154854e0eb84ea18186765394e7f3b88ef212d86eab598d2673995ae29e95babf0894224e959639f95a5739c6de545841a9cd840a53b84c27ab45bf0ce85bd478dce64785f87332815e2394603180a5b97d9ddfe1499de97cfc95683aa85176cdd0e1279d8575deb7a75d53831439fb112ddf3e4e084b63939c572999e856fbcc8662744b712d8fb63b886d67d981f66fb8eee3bc8a664e09dde2c78e4e71597fa7e182c276c822a1bc867e7e9c3561835f874508fc28468a8243ca30e55e5c57bcf8fb56fbd34eb579bee0b086f27155f7f13a9e3d7ddc4ee07d9e3d7d9df3e3bb85b61438ee21b5a2fd7cfd3823ed84b65de8a3a7c4d6d6a285a170039a154e0cee21b58fb62a884b62a08a7a3b08a667d989fe2868a367cf81f65e0977a7c4976e2ac90fe440910675399d688aa26a42890ba8e082c209d8f024b681322208c6a5d2977223986f24e05f3f12d8fb62a89f3d7d9cee212d8fb62a88eee299a1b607a9f3f09ca22a4409f127cfaf3e6285f3f3ed8aa209c8fca8e0903a3b886d612d8a82374a28a65e90021959bae081957a15497fa43c86f2c0182ba0baa8ee065af897c6cfd646da0c57c4d782b2097797b5d1b23f4a2c17a7d1423f2a38242eaf817a1ca3a7a15e931bb8eee3bc8ee229982be687a86aa329a0a1d0800a3de9ada1b7aa72aeb8e254c4dcc24c45e874c38e0a3aa4ad3b628ad176ccee21b584b63bc8a820b086f208a9db20aea0da0659ada004a222be25e77250ac2979cc95ab0a5e63188a09d497c4ee7ee4be73938a662b1925e28ea1ea26c89aa3aa8f7a1a38be64c381d6795e81e3085e2b3589f41770dfea1cca01576bca8240a5d5b2a08a660aba8ca27f8f7974cc6eea32a86a3de5cb319e9e5688c533b657930e3634feb3faa30d4c3cb522d389a93edd33a3ed4fbbbf295653edcfb63ee81f64c38ee274c95be2f3983e1baaec272c992174cc4b63b898a573dc1f672cca3219599e53edcfba12d8ee29e398a63ee930e9e386ee3b8aec2648949652781f63bc8a7a299ad663daa8fe60f89fa6579bae3eda22a8b0826a69381321e388e96dcca822998a3a87a8eba2e0a1094c3cee24ce84b66298fba3d59b723b88a820af902a60f84ee4c35bb72b98a663de89aa00881d61e1a6dd6dcd5be525949e07d820e2f3a30e60f8fe29c6a382648997b19599794cee78e3eecee23ee84b65e18a824ce95423bc82be40a82b26b69cce73d849e1259d5a8d79cb14cecfba3b88a7a4ce97960838a2e5f494b625689425f797c2b548d26604ca0a3da57af2a5916d4cecee25f48fba12d97866048ee24cd933a3bb8a661ce86168c3820e28999e6)) (q (packedGroup 6 0xbd4a2953f1cfc68a54fb33ec94e646694d9479ca92a1489569a851df8f79d8ea93519bbf28a26bbd94d6537919a53bafe29c794f5466c2162a48ece47791e638dac828a2863e43f91024418dc2373919a907905288aa26a42ea38207b81f29ef8f025b495021ad85ce0418c3a7744fb34cc828248e967259f8aa23ec9195777e422bcb4fb349f927638d8aa23b3821a6128dc2373a6f245f8fb23f0919e3c0a0ae3f78fe2908a36abcb86b613c8c3a18f95025b481f29ef85ce0419dd30289daf2df8ebd59cd3320a0923a2a4821a880a0ae07a8fde846a22a89a90fe09dac822a48ece96ea36eb838f0236f8a1a223a34259c53330a0923a58bacf658d523b48e933258b9daebcd960976be2c6bf896394ccc2824cc923975dcdbe61253334cc901675d53333b3821a76ba0ae89da2023f7933207aa4221a1af2e13a8a3a38485a616a86c25155daf9c9968575def36bf8961548edd767779dae2a89dd249e9282592a20a82b81ea3fb91d299a96863939df259eac4a2998eee7a1a30628e8e12bf1923a93e5df382ba11a41aaeed774e37a086a20207aaef65968e4eb128a667745ddf941962d76bdd76405964a82b8fde908af2e13aa26a2a8a20a07a9dae8875dd328eafcd76bebfa8b95d7776b96162a4a58675d962176be27a147962e2a8a58658e9d77088a405756c62674ccaa238d9ce728c9601715ccca0578982122812a7115c3b321a8bd70dca3603c89869fe5c3306281c1190c8621904ecb3b2a6863c04d6f93a8d6d6eecaa28c6aa096c6dae27749eba10e9b196ede38266781ea6eb5b73148852a78e59e37939615655c72a4a857ff28f8e4e979578f2f4a37d5bae652bfa8eb950dcaa278b53671cc9d0d1feca2e42aa38298287f94d7d83abf097614ced33a589863e594533b18b866258d523b8aa8a3e1a4857e3aa52032b9a9d5478cde636e503f2ab88e540aca3a2854fb72a9a5ed20eca3e20e4f6b0f4a97d356cb6211da1692f9c6ee0afaaa92d3ca1a86d47c729e8a66a5344b7bce91b10abc61618f86065d6422312d8eee3b88a66088ad5e0ab8e661baacca7a089fe19ea1b50abc2220b882da3ed8aa23b082ae4c6a3aa43f9102414a22a89aaf3209d8f0267892950abc222b578fb6bcf82ad153c4ee1889c3670c872670e42af0b981f650d9371088c2ae3edaf3e12d8a66088854e777a719153cfb60ab8aa2153a776831454f3ed82aebcd854e56e422315382ae3ed8aa23b082228b08fc22d39052374a3de1f14b4f07d8aa23f28fd640e91b6798a0c61f1ef3655842230ab822212d8fb62a88be636fa2c23f5ac69153c2ae08884b63ed8eee3b88a662b186ee76baf3e1f18e4ebb09dde6dc8be628e868e36f8ea275da9c2153962e2d39081153c1f613b8622153903a9b147c7bcf81f62a8a2c27c687c52d3e3ee68742af12d8fb62998ac635686ee0ab8e4ebb09dde9c69b7228e8046a709f1280f96150abc4b63568a663b8923a1bb8eee3bc8a820af902a68782ae0ac9d5a980800a27f9ada655a6d2389aaa22d3a7ee6bf836a1219c71356cd5a08884b63ed8aa24ce8f6a54d935e8ea92024404f6b47890163da4fab3eaaeb13dacaa229e8ec2299a30e3da91963f7824289a9a8ea148f0206a81b640f97a14d7caa23b08a6654e953e54d8a327cfa24ab20952e36f9102441a33e88a90aa8e0952a09c935725696ea926533b7578d5b08884b63ed8ee23b08f564ce93123569d4e76186de3549d8211a849e73a4d5b2a8872a1cb9fda80d8d5a354a02a3c081b646c9a8a3f4b0014ced1e254e5313743872a7d6520389aa2e636f8be5478d0165f24f6b7709d5d08bceee399ab26b598b9a0d8802208ba9c93d4caa2918a5b93c1dfda71882426a247c77799e3d088c4b60888f061f18ee2299923a7a44f4f3bb8ef28b6a8fd3c1ceee12d822276b850e1f186ee3b88a662bd82dab578e263c1a6024cb92ee18f9fe93c1de1a492873274c47c712d82221bb8fb63b0aec276b8d261f18f06b5791423f0a22a41491028f793724d98a26bf0ab02250935e02a93553c1ca6639384b608886eebb08eee34982363c147c712d82221bbaec234982363938eee29987c63c1de868b647c712d82221bbaec23479dae0b782da4bb87c63c1925a1a38c0eac84f0718da59a1cc9df11f1c2deb2297fe79f422312d8fb63bb8a660888f063d38e4e67c9e8628e87c6a1c8f6a47d8f513dae2665b58fdd3d4e3068b6a682bb0868e1cb93111f1cf4e12d82223edaf367dd8a3a2998e4e7a199f23bb850e3b892028c1a2da8d4981e9a0868e5369d767308ba642087b61f1a3f91f5c9ca1f54f4f3c182223ed8eee3b88f4e3d4af365e381f614384eebf29c3654395ba6858dd27fe9fae389aaa22d69e113d4e6023d4952254f863e7f64f533d490165d64f533b0a0ae3f7a422bcb86b63d4af3295a4f538b4ae713d3c4b63c18222478a6021ce8f563bc8f4e548953e18f9bb93d3cf060888a663b8923a478a6023ed8aa2) (packedGroup 6 0x5aa99ae03ba9de0cc8d9e3638ae62ba897635159af5aa81c606e89769c38ae62ba8b56a6656ab9ff9ac6abf42cb3f686ca1f8810e75796aa0b29d0e6e2a85a12a9d855aaccf23f654b300b90eb00481613fde1261824fdb1f8810e7578fda1d286763fd8cc63c99a3681f815606e4fdb3f6874a19d9d5e6d19b2d3f6c74a19d867a75785de17587e204386e6879842a6b58ff6b3b842a6b5a81a3308fda8d69d113f6c42a6b594b21309cd11f8c66ac03410f43a9d5e043842a1f8913a1b9872617586763f654b3588961653599ae5864fdb059a81a064acee330a81a04c842a8d69d123f6840a52c96153f6cfdab1894d53f6ca963f6828945ded5e67150eb0438cf21d247e31b9a1e63fd874a1b18f123da89761f8a70e73e83311f8cb562d887e13dae9fe0ccaafe2d58f123638d9e06883fe0d4835606396aa3514f138f4a2520c98d8e1f88ae62ba8d45043dd5e1b98f123da8cc6a8c86ca3c9866a19d810e68da07e00281569f7818d3dacf1275786e6879913a3fd874a1b1a5fa73a9d0e76c9d621259cbaa5f8f6a6aca82a75f9a261fb95065c0a58a5bd4ff71c9866a19d91253c4dd5e6d1913a0b2c70a3528ef66cb9c9e73a9d0e0db8676139874a407901a3fd90ea0b2849676c9d6272e8b9a1d782de17e85ee3c491767605b4733186ca297a4de120a88a04a8eea6915b2f4949c9e7439b160e685de74e5b23b1892516c5ed267435b035a896ae96294f96b8e35abaf5adf85783226b1c07606e4f133c68f126b15ad7a7c841644e81c206e801e003898603e5acb25d89212f3c1f62f35ac736ea571671e4d691c59577a0af6a08da5b540dc0025129036741544b0009cdd40dc42e7264d5b6b7962133cc2ae1b286c633c90f6719a9f2356944a72684466b24d5b720ad166b14cf310282ae73a4b7b062aae11f4dae26b545ff105913a14ec1260aa42af15086ca1b1853a97e82ea65587321caa95626b8a1a28d82ae17f97ea5f5979a38d863e2ac82160af95466719fde82b97ae3f887d242745ff13b862207da74a40d85490abc6c61b2853a15087321caa25a26b89fe27ea5faa5585b633c85fe3b5885a5f382ae356a0460af953526bcaaa97eaffec0b45ff89696a6a1f96a1150c6ca1b1853a1ca8b7a150a8167089fad150c5fe1b2854226b96ba96282be53f49af1b286c614ea5fa1cc872a2aa9ab626ba122acb45ff1b285422de86c614e99561cc872a5cb96ca2a585fe6c09741150c5422de5ab72aa89b96acc0760f383216abc44e7a9594b65284321109c29652daae10d9ab5356df3210d84326cb454314e87321ca86ca1b19c661509ec26529b166ac9dc270685267ea9b21150dc661cc872a8489c2270685426d18d59150c5427705c1b7199dc27c885437c185427065f236d19ab1708e16a2bbab69356c4321109c223569f616d1db4610c9f321509f696d1ddc21509f6a6d184369ffa0417b0ddc27b0852a1499f767c15c6710684165aacaea5aa5b4b2a59b039eea2c16bddaf66c05b17a058d5a7c884366c55ab37089ab210da7fe7195b43bff89a96c5dfb67f9852a810594b10c84427c88f1a7d84b7b1b286c614ea5fa65587322de994a6c5a9565d85b175da82be5d699ae548594b1b1995614e86ca1ca873217f994a0af998e5f5a506551598f3b5aa9e90891c25b7594b5fa840a3b586b6417a2360af8f1f8c3953d17fd94a7c685fe8488f1d652ce563ab8eba84889febd74f1f395a226183453b65587321b286c614e8f1e2ded6ae5a887728ea8b7a5a94f1f3c79b1666384466525b171ca86ca1b1a9f26d2594b1ca86ca6bf9b16652a0716c7c42e1119b053c7c6c61ca8f1e6d25b1b6c79dd56bbcc4235ea1b13c7daee3c48f1e1b2a0996bbdf8a7d99b427755ad76c69ad6114af7d6b5dad610f9aed7d9df667759ebe10f9f897d9c6caa7c453b1ca9dc27d9872a833853a71aa1ae81460cf1ca9e257d9c72a7ee9e261489dc1703ee967d99c0d827e806309605f06c8d9579fd252775a1127d09e7e86ba05d788ecb683bab016b7e58a535598f1ca998e1b29ade6bfa0727885b1f7af843a6c7609b66f90d576ddf8a6d0c4526c75b176d09b156b9dae6775843276d60733c78f12435606301c8201817c53e0e69f91814ddc2814a04d816c64e4945c7b71ea05a14f8542703605b714854677f605314f9e25788c4461139e21811e2ae82b5faf8139dc214a9fb97c8df227cc5fab2daa70d7e6e12a87084157dde8167065f237da852a7c85f1b0f4a2517aec0760c85e93143850a2c2a8b579fdc2e844853a1509dd68489f916d0db421129add799de3611284466d65e63685ae36a125e4f1619e65307cb563075e3b07a91a578bcaaeb635df346c8fd209a499b1899f9908bc22e266532ba32822a0ad932ab29a15959cc222aca533339382223d8523b2a98a3a26a513f25f8cda2384f3f2cc913d30de19e38e8e3e2748ec62ae8aa28958f3eaabafaa3f7a26a4289baa30d8b32113888244f519b))) (q (q (packedGroup 6 0x77583b269043a70e99a7a0e69a690e9c3a69ba4f6b9d68be20fc82de95ca91d2e2c4ba7d78df22e24bdf6c5a9c6b184b8b3da8cc214b8c9e35e922200c9252435a75a12e8b1e2e28b8e6c5819644d8bdd488d0d69d68be237c80322c750d71d8876624782353dac52e0438f263a88f6a1a080462aa8df23cb850e29eae9226988da8d64f6b387869d14bc4ba361852e06c81ae1d28b063da9e126c84f6b14b8d8625d8236260a75a2f88aaa3cb80329354b070f9a9ed14bcd863c9897608d84ba04382ca14b874a3a88b060f99b692c1c74a3c98ea29d68aaa3878f2e1a794b63da452f36184ba0b28f2625d82369d6810e0af81b62aa8e023878f2eab59b0229794b67d6a4d62f88b8e1a79252816852e79e4a5f0b68f6a0c9471f1b1871d150c7621d9823625d8541286c1168559ffa3cb471f33c96a1150c91e681a12a24844bb15090f612e44233659a0610881c112ec5422aaa12a12e86c60ab871ea1684166b58d8e304a9f28c9800e0499a1627cad091c7c542b9144bb2aa84b9150c5421b28cc69378f26297871e0af812a2aa8a863baa88a6b6845e68d81b91c7c2e21c787e31b284b11c7c54218586ca3318f2636f810e2aa8e0237c8e1e980850e1f88baa9a58d9e363ac6624c897633d8d421c1800e685ad0a286925e48890d64d795562a3871e2c155575569842609a7e684347e3555a89e08587e29f199251f8c21628c87e1555d556556983a5c1ca326d9555728995566f2a311555db6655a45430438541488d5525eb9819435d80e5eb954d2c1d5566099832959982d1f8e0a29b845431b2874a0af873a0b8870612cd9f23dd410f16d810e15087e22aa84b212e8cc6ab4984d12ed0f6b918f2d12cc7e204382be16d8542879a80a2c18cc212c8032a0692e24b0a58a47a44b32c18c9e32d85b604385421f8a80a0af90d65c18df22c784b27d79ac512ccb063278cb633085b604385421f8a80a48882be435873a5c18df287984b236681b206da81a100925271ca9e619385ee6c08e1e16844b32c78d862e38bdea06819612c9ef279084ba6e744b36be9e1612c9d956bec42e7345ae377b9eca10b9f2d2c1c5b604385421f8a80a48882be435970637c8aaa8798f263cb8e1e3858eea2c18b1e677a81a6c09ab206d9ac63638be22e3a05a494a4ca69e5ac72e08b9a71c5ab33658b8236759df06cad4e2e08d952c1cb0652d8d468178f9d488c97616d810e1508aaa1f882be4888f263cb8e1e385970666b9e1252d5707a8ba81a47b522316d810e1508df243587e20af8cc232d92225c19c7247b82de09f4df32aa8ee637c8f295c1ccb625d85b6043854243587e20afa1e648891ee5c192c294191e95c1cc9e32d99ae2c7a40a2f88b8e6c0a05a79f96f379e84967b64bdf08d8bde2cd9f0e81984b27a54b372cd97165c1894e5bc5293790842e79250eb1d89aca08d50d743a8cc643d90d500bda1600b800e2aa8f7a6ad8a369b950d743a8cc2331866a2aa87e204382be16d854287990d63ca8ee66b8a81a6c0a802ada8fae1459ab628d80129b950d743a8c9e32d8cc2331867619a810e1cb8aaa1f882be16d85428798f0e37c9292435a81a662a0862a1922221d529337c94b66c0929217685e6ba4899e2a28b1e677a1d54a4e03e49450eb19d866a043872eb7c8aaa1f885b61508f263cb8e1637c8eeaa21848243aa81a06caa2eb538d962e08f0a309917602a803143ac4824a490e952dc2e677392954a4d252a68a03d43ad2523639fee80f4ed38a689829a58cc23b450d710a8a6a29d8a8293790d6a06811243a8265488ccc232790f6a068196a8b803283cad3e2c7403300ca9f53b4cf0a365498b25394b509fc97609f47e316d810e15087e24e1a7aa0b682be8798aaab7c8e1e9658f26a878ed20ca9ab20d5a57208d898a25d9222523929248d5223941921a488894e80a5ab39658aaa387ad4a15a85b6150a7aaa878ed20ca8f269028a7a19a93860b682be6ac9ac6addab4e93e5ac70b6a9de3618d7a2f8a57200a80361d8a9156acc1aaa8b83fe3dacbe293547e30b685b6043854287987e23318a5e9378f262da8f6ab53819606c8d962e08aaa6138bd229ea4d635187626b24f6b04387e23318fda16d85423c9848a3daaaee00389162619ab23508d8d6acc5b61508cc61228426b7caa6d3f6c1b6b4b8d9d3dac5b604385421f88cc6122867604a8f262daa4de29782da879891625d82363da8d8e2f8a4d66914f6b3168d82ae78d45245c1bea3b8d951f8c2da04382be16d8542879a5fa44986761f88cc232da7feabfab72003801200680760998fda06f8f6aa8099ae2aa89ae6ad891627e89fe8488d9a7c686095aad6aa671c4326cf59af29ea95293556ab7bc84a67904fdb32d85b604385429cd867636183fe17e85ee0d5a5729358df236e47e344982da3c9a8128488b6a0068aaa26b8f2e27e89feaffa4d50b2db120b287e210c9b391f8deee0b2c44e10d9af9043e1e61f8810e3f686ca0b29ade) (packedGroup 6 0x6387264a88f11048c0620ab81220d9c7267574123018812201d808a063c2ae6fda31e689412301886c697ea82a048810e0ab8332abf8b563638d9e0639a7606882aeb2f82ae743418f06ea35eb43412301886c697ea70e7ea8b569a5a35a6ad4063043818e9a5806204880820dfa7aa0ca86821d281b206a83650dfeafea048f250d9c0823678d9a9ff868205883fe007902509fc196066874a3679a2a1a0a7fd048c37e0e9810e0638062048a69609f850e366842e4208b9a0d9450f06c9c8109fc4ba0df83a6769810e0638062048827e7848cb631a9e0e04ca69610b9a321438932261897635f81b2066a64a1d29b9277186161fb84ae228450f0e9837e0638062048810e12e9da63669c820659b9212ba9c2765442f06a9c810e9c37e06384ba0438062048850e0e981ae0648d9a6e3a9c21289d950e9c50e12e80620df83a61289b8e0659c7d0e9c18e12e810e018812209f9e0e143837e68b83ba9a59e1232d83a6765842e31a81320438932261897635f81b21d28616228450f063806204381220df8496765842e06c9c8910be9c236643a71f3a64a78187e61fb9e0a06b9a390dfc4ba043818e018812209f9e1232d9e0e9a5837e10b83a61f3a64a7b887e61fb9ee606b9a550e9c10e0638062048827e0df842e12e9e0e35283a62618d9a1f783a22cb84a26e7819269580520eb43a706384ba0438062048827e783837e0e8842e2cb9e1232da696352a64a7b8806a0e98d9aa7092920eb9a5606484a26e743a706c9cc90dfc18e12e810e018812209f9e0e2cb9e1232d8c6a04ca696352837e0e99a5e014850e24c898625d8d7e06ca64a1d286167d287ee0eb88a35999662597962a2148a8e08588a242da41e173ae4a38aa38a59a450f12e810e0638062048827e0e99a5e0149e0e0df8b2e7848cb69a58d4a366850e0eb87dfa7092910d9c36614bc00a0078161143c7ce1fc87ee9929f710ebc0a22dfa8a90e9c4ba06a81ae064874a1d08d9a728929266a9cbd0dfc37e0eb9292a6c9a5d09fd2520e9850e7e0837e0eb9e5a09f9a69143c3a20e783726a6827e7a643a778c9dd60ee838a6909da209fc1ae02d90263664123043818e0488df21a08046018a6968d6ae9252c8511099db9676f849a76a412326b8749018c18e12e810e018a81a0488df209983a6ad0850e1a0804652d9a16a008e162678a8a09f8f0e1f7852e36381d62e6829fa3e83f909fc06212ea81a048810e0638df20e9ab421438046676a8022678a8a385868268594b62aaa6963cb8c9e09fa57221d9e622a1800a00480ee0fea1d608c82be0a7874114bcf0e1f78d8e2e58b92c11450f043818e01884baa0683a6494850e68d9b15143d252a6cac621cbaa650e9c74a71c89aea70925236681b60e99e3269083ba77542676be9a21048e51a04884ba018a81a063a6960438df2099852e14389aea799252193b01a5a649af0fd840202d9026a69452f018810e063a696048826637ca51a1d2850f980850eba4426737c9131048c4ba018a81a063810e3c98d8e367897608d8e023c98aaa37c8e163878f2e52d850e1f7ae929809ac5018c18e12e810e0b68b062da8b8a0cc801a0488d8e01882be2aa969e9758f2e1f787062e69831018c12212e82ca2e2a5fa14b836e1c28d4a8089d0e139901e4239b3e018a031048cb062da8b8a0cc8076006852e0b6818e32781221d281ca0f28d7e37c89ae2c789f627e8ba5048c18e9a58b062da8b8a0cc800e01d8c9e0488f163c380120af82662f74a6f6f5849a7bc84aa6e7412329b887625d8d9a04881bd2f7c9f2bff4b8b3878b0714b818e9a5810e3c98b06024a6e697e898603da8f61a0ad5a06f4b073c9852e0439ab6adc8582972874a0afa40a3b88705297c76643a452f063a696449a12e9ea832a0229a721619ab5063c4ba9d6852e2e282daa778bde0af8a5e3da8b060f981be0b291260ca8d7a1a18586002800e006818e66b8f2a298a9529ab8c253dac52e2e28bde0af82da9d6810e1ce8f6a5aaa81615a8f2693b8d7a2f890d695ca3561c156ab3da873a14b8b8a2f782be0b6a75a12e810e5aaa9ee020aa2e2f8a4d68a6816204699c63c985a635ea57236ca38a1c159c70b6ac423279b321c156ab29784ba47bced27d64f6b2e28a5e9d684ba7c6a70e0b28d7a5aa9f593b4d9c67bd4a5f14b8b8a2f782be0b6a75a2aa8df247b8ed23da83262978be295c8f2d3dacf6a0b6a75a9029a7207fa4d62f883293dacaaa0f99126513a12e16189b92f7e9de1d28b060724b8b12e810e2e2a81a69e92522f79a7a3da84ba043872e6b55afb1a194b65a75ad7a7a983169ecf6a12e8b8a14b83da0fb81ca68dc72e60cdf6e7a384967c24f6b12e8b8aa06810e1d282be47b8aaa37c83764948f6a067a9c660bd5567af9bb212b9e59555dbd64d7c49a7bd43774d783a6a7183767d0837279e43770ddb01d4d7ddfe77583b20e09a42a719da12e2c4ba2e2874aa8b81aa7d78aaa37c8f6a49492230e99dfe)) (q (packedGroup 6 0x628b0a1c78c263498d7a2df8e8a0d8a9b6002ab3a4884c2708a818a2c289762b2a48a44d8d9a27d8a0a1f08b4a8278ea23ac4b0b348ad3d1c7c37609982be10b832e062822a29789761c791366b28d2635e8a7e0ae8b0a3a28c261f8a70a3698ff5309ceae0ac9fd92c2c36217b800a080ab3aba4471f0dd826610b832e08a818a297897628287c21c78362183471f1f0822a2829f0201087b227d82be3a883623ac860a0ac85162bb8b0a30984261539ae26fe9c728188bdd153e3d201d8bdd0cbc26610b82be06289762b2871e15380ae32f832e07989269229136366829629e89f628287c21efa09e9538eb23a8818a1be81e53a8e126a92432f02b8cbe3318d263488d7a3a88e8a0d8a9b6002832e4884ea32df964abcf96553a2c3aa0e38076ace471f09982be1c7854e02b471f09982be1a9818a25d871e2d3c92644d8d9a29889f63a88f791c7c18a09982be0dd8a5e25d8d421c781bebe28076b77471f0af818a06a8156080871e2f79ca21f6454f0dd842e10a825a7d7442f099837610b854e25d8d963a2818a25d81be3e48d1aa22a1da2d34f93020ae792d3cd1a34882be0628976a228b4e494852e02b83621339cd13a2c2be06aad2e3e7849249480ae2c6c4ce7d6454f10b82660af83760628a5e2c681aa818a8fab4b83ee3e784920b9854e02b8646aea4b1b10b8c0e09982be0dd8b1a0b782da0b883f23899e1212086164b892c28ca80ad2c6c18a25d81be10b8bfa2978b1a0f48bde9c34e270628e252c6cb1a062897606f842e2fe8c1230382660af83762978d963468e8aa389aca01089f601f808626d4e8b06281be29888629928e8a061807e26e4e8b06281be1a6a782a22852d2c6c18a25d81be10b8c0e09982be0dd8b4e2c68e2734991366f487c21a6a7812d3c42a784a12a87689252c6c42e303818a2978dbe25d81be2ea82660af83762c684820558d420bf4b1b02b88762c6972e91697252c6caf65d08a963a24af7191a32921dd6a25ab96a67979bc91f7c0ae5a8a39e5ab454f06aa8fa3e784924a544730b982da786442f25d8d9d099c18a25d8f9209942b319183a5099c4ba34983760628a5e25d842e1538a0e08a9aca2988a7e0ac86fa01882660808af62c68e260b682e62d39e1a4c692ee4d0a71e4cd426725d818a0dd854e2839aca29e8a5e10b8a7e08a84ba34982b21be81c22188a62284820627f80263468aca11c8c0a0998ea9153c9760628a5e10b802612e8d260dd82aa0ad8a7e080a3466b289f6282854e11c86fa7c087de071471f0b682e6ba492f511cee1e11c454f0aa8a6a0ad8b1a1c781c6070854e1be806286d454fa4d9f0218583ee0b882da153a80a6f9454f2c682da2bd82e63899e1a153471f009847303e81c50ddc18a11c837625d8a5e21d871e10b8f93071806e0704f6b297a8fa0714f1318ba329385c64618896252f7c18a06f8156a9c86aaaf44b8b5879622582a286583452fa38886214b4b175869622582960e2c5961511cc37621d871e0628a5e25d86d21b58cc611c87da079815635081be01d848511cc3761b486d633188761c7818a25d82962288b8a11c8fda06f4b9312b9e452e2c6fa35086d21b58cc6297848606a8156a9c820206187c203285de17b9c0e4888b7f588960e8e796152c1dbc27ce849a7b448a33318976365487768f86d51c7c3761c7887622849af02b929ea1e92c1228c2e20b686d21b58cc612148770b682de06a88a20fe83f2303861626b88764c694a6916948526bd2f64f19b4a4f848a31b4815e228899f4bda78e4f148a31f882de19688a24c694a650fa45a2a781f6521a336abc80de50448a319688778caa78e4d047e3499928e8e792791c7c18a25d81c606289760708376062871e283822a6b28a7e1be82b11c7c13212e8cf606282aa0ad8a7e1bea3466b28a0a7c087de185854e1c793fa530a0b6529471f1c793c657794851f7c016009867e03e471f3b58f928ed8fc1153d2f64c6a32a4d043770628a5e25d82be07181c201b842e12e8d260dd44bb0628976249913629fae3110bc18a01086aaa6ea8e10ddc97606282be07081c601b8202bda850a018837610b931a4bb885a4d0442f07d854ebcf93710ddd3964cd81f615342674098a8621d8d2625d837610986fa01881c601bad5601082daaee8482b878d7a1d2861609994969eb9335099c2664c692ee9459341099c2da6f39cd209983a2498afca49e43a76519c025e0437708d8ac29ce436739eaed109fc3a67e89dea14f9fc5063caee44a410f0dd9251018c0621b284baa0282da331848a04399de3c98b6a0658a5e9358aaa61341237949fb1043c0621b284baa028cc63c982da1228156053a4de043aa321d087e2516827e297a91a1c1406304380621b182ae048818e10b83667279d1eb9aa322143dd8a1519bf510bc6c61c7969a216a3aa5ab90feba7a11a8c394f90d9c2aea3782ae0d943a76dc9dfe14ca009063ccf2018412301882ae1b181220c89adec0a8076) (packedGroup 6 0x2c64d0f908a26a3435cd33949629732d8420ce9685684e4e24524e277458976062884e2494d0f3899a120c186d9341cd06343912172fc976062ad91389ced6389827136ace4236a5ca319fabe5726c0ee9e05c8389688a9389c1ea38948731b3887171fcaae8ce5c731859a211dfccd623888e61dfa3b170bca16875aefd70ae37e3ad5c23bc19929706e25a5f45bdf1359bde9de8719703c3560fd5c036f788a96fee2865485bf333f88a96f9c61abc25bdf33fa44d6f3caae6a486d23ca5bc3088a1cd5a2c4d613396896eccd269225ba73b395f56e7cfde6b8e22a9089ae1335ccd6a615b9713196c56e4cae62feab216bec3066be5b8fbbb95c56dcc22a1bc8e666d2855e1844f8f2b88f8d6dade3e6485337b32866e1819336100416b062816a8d15b6715586116d2ce661bcaa116d1e38a32ba4156cedba68d29ead6ccddba6e9453b350a8ee14e45fb393822a1bcaccac0185fa34982356cbe26eb1b5b238d4a6756c4cc6a3e45afb1c6906a41b905288a9ae389a9a1137dc88237d5a2388aa42289a9a216b7dc2e8c89f296b5cfb25a05acb3ec94f1197c4ea1975ac718ba1929fc5a93336a4a969ee52e8bc5a5f062ad95695c18a6fc5a3b2f18d7568de63609c428f251828d68ccd02a955a2f191a4be8b05a2718ba59e9fc55f71358c8657d5a230c19a13bcbaf1a8a359df32f8bfa36759c70c1aa892edcbb6bc559af1919b6566ac646a3454b3214893e2a78cfe2aea2de3b594b1613c33a93188f9512d44aa1444df137a52ab2d583319b9fd95bac21618b92732a88ece1c591de41a906e907905289aaf2e1ada5ba3c084f630e8c7e377916a2b88e460d085cd028ce360858aa21988ece1c5927290b906a41b907207c81ee13da41e414a22a89a90ba8e085ce1ada7be96e8f025b4950202881063738c3a76b42f72ad8e3618f8bbe251a3da1e8917e0bd90be68450d3434abd55abe852bc091b55aac6f259ac4d67db5667083ac85598c9562ee565f397860558acc0e0c1ab21583cc8e5b1560b77791c1530ccbe2fd8d9d52ddcfe75a8d6275954b347091ca42890caaf0545b2ae8852344a96e470af1e472544b4678d0265d541f59c86c221254133b592b54e7ca6229e8f294e5c146b02533713fa8f94a5c6c24a552f79e28fc14bbe2a6bf7529f1a187494a6c5a612281ea92852971b9941d4a3c6b61278f413d3cf4ea9652631a19331496ced6be8a2dd488c406abd514f31a9df944ac6e68054ad32a48ece2b45127763aa9d43acc6aa6550b727290f1426e9921ad5083390afa53fdc6ca7534fdb10294493e4ea3a16a4ea3938902d3a2ce2eb5c4e27b2c85a5386c6667f64e171bc8f4e8734df72cc8ecebccaf2e1adaeb2104914d379caae1b28cdaab5480320186ce9898df63868ee22b1aa2a3308aae200aa5a8b6a4166f78866b7f939e2a14dafbcc9d8eb694da7088a675348c4022f7cbfaa9fa2da8724b8b328aecd2dfc64a1c84b4fa44a1567d74b1b88aa26a09d8f0204caaf52c5e7124464a4fbfa8ead272ca828734877260b0151f8c15295047df22f84911f0c2beaad47af19e87771b987451c7cc6aa8e85a517ed33219ca61517dcc0e5ba454f186a92e1c589ca271a0a641a452f3b391dd11cecde473442f1b9a5b50ddc6c2a22432f17d85fa95f42ff8f88a4e991428f28b80de0a3426733f8d0264441e74268775061c9760628a5e0dd82660af842e0cb871e1f8818611ca8fa06f81e63498d7a0fe82fea9c81560d487dd0bfc18a297a8fa0fe840225d81be2c2852e0da85daba441e7062897606f8b0a297a73e07989260bf8a6229e886e055854e2c78cee3ca8daeba4454f2bb9d927528b5a177851278644730b8847215381aaa06847e52d454f00589761eb81be35e8c0e9cfabba3318161061c9760628a5e10b832e1f882660af83761538616061931a1f081aa1eb8baa3038e264cb9bca4d047c30b8a81a11f9295061c9760628a5e10b832e1f8854e0998b0a0afa8fa061869a30383fa1f0818a2c28a5e25d8d260da800a1f7c6fa1f641870cb818a25d8a5ea3e81be10b87e215382660af837619f81868558e260559f5e1f747e30b6a7fea3e81bd153c32e10b818a297854e08a87e20fd83f235ea8fa44d8a0a7c047e3062854e0cb842e09982be0dd8a5e25d82dea3e818606f8402055a1562ea8d7a303b0067d7887602b454f0cb818a2c2842e297854e0b7a8fa1008d7a1f0d1361f08369153c3f60fc8baa30380cea3e92ee6a4932d0cbc18a2c2842e09982be0dd8a5e25d832e1a4871e1f88d2635ea9c23a2854e2c6925a2e28b164a68de695c47e30af87e12c6c6921708e16a58aba91f8c976062892629e81e695386f91c7c202818807e06f432f099818a0af89761c786a62d3871e0dd82660af842e0cb818a2c28a5e25d8d263508b7e1538b1a30981aa34887e22f7852e0104d2330981567d79251309e81a11f9251153c2da153ab392dfc2de0d89ca200287d91c7c2660af842e)))) (q (q (q (packedGroup 6 0x18b84ad1e9ce1228e9a4e303868a3ad8e52211a3aa440a22a09c81ea26da13aac84713076806669381421c48e1228e992a1e9984239586723ada61a30398d65a1865a03789ae07a89b61339ff269647a73b3aac65cb862e1c5906a41b905288aa26a2c686b69ef82723c0840604c81ea31a888e12189b615d830684e968626184ce7cd47133848a3a2b298f28ea8a26a1e9102441982288a90aa395822a19c82722858eb698681ea1e78baa30398c626d96761da80de1ff45fb998a62d12bd63a0cfc65a91a426f303868a7348eb5050c1da019814209b907a5f8af3e64d426f693991e64a97d650398f1050c0660769a4e28e9736050aca2a1e985a22aa3aa255910288a90b289a9ac5050c0665cd9da5019c0661c28ee228e8aaa380a51aa55a5123ca875e15e826d019ce4e0768aca1c2814217e99f201982221b59332b16a6760a5829a6f58a3ab718efe37a8e0a7a2a2da0b884ae7bd406767c85fa3938a3a87b8e1295686165ff8eaa7308bf293e8a6699da54e3d88d163608d7a0cf871201989b615e8582157a88a00c981d1c4ceaa2fc8aca222879a7fc800a072829667b433f8ae966e14b84ce79641430768e4e050833e1bc871241e87a69e397dd1e9e3aa08a88fd1c4da4e1c4870a1b587a65f281f61919fca728a5351e9d6ae5f484d668b47135e898ee63981f6505433f07681420cf452f606833a59b433f69387120cf852e6e9983e5f481f669e471350ea87a9e39751050ca3a3938aca384814208a86f27e78672b328a166d286063ad8ba20319c2e14089da300a3521f28d2a8724143050833f41e9a3505ce3aa440a26a42ca22a2898ada68d41431479a4e50e817222a991a51e947218b82161c58ece41a906e907905288aa26abcb86b609dac463c084f213d840e10481422cc8dde45a8f722b8833e39185cd05cce1228e9a4e3939442524949a60faeee1359a7a18b906a41b9072b3081ea07c81ee42c813a26c89b6298876a05c990a06296ce634a13a25487fa03380de5a0868a742a782002879905cd0be214893e3408c621c488968c2997605c8b2231c87a6b6d54436939ba550ed81a63b98e6510943a5ba5ac7aa18dbe3219ac63c0452f22a97ca14b99196dcc92208d4adb2558c862b69ac78bba4d21daa33168de87a22a542f18b865a58b540f7b5a85126bd92a5a198d62a8b0310b1ceea9468e0228e8f7ab5781d6935a37ea018ea909bed5e088a1ce393a3223d78a3a2b2a1ea3aa8f7a8d58692097ac0d076c70a0b181daa8a9166380a51ab7d8a3a680a4ba92d81ea29ea4d68c994a650b81322a58a1e09b41db07689ae50358cb102972d503d8ca2a5940e8ea51af02a91ae8cf540f440a26a90c940eb6e58cb1c286d664a8dae715972d26befc638481ea8cf973624b89ad5ace1263eb4a435ac8a4207d9da9290ca429e397695acd92a610852e5f551db30296b1290c62ea2549af61098d628b9a25076da0228e99f217e8e4e2b2870a26b8222b71ac5a4cca6769538dea0a58d1e8b681dab6749af28e99f2393870abf18e1287b858215e855e654981e26b84bf0b89f5d0b1c2c61c2a51ab7d8a3a07a916624b8aca64798d6bbb8a2e41a906e689905242fa22a61082729348e5608a8a42aa78a165cb879eb4084bd459ca3a9468e022ab8ee29449a929698f2912fd91e635990e34084bd0b1c2c676b91662a5a3aa440a26a5cd91da503cdbe4c5e43607da2e65fb51db5cd8a3a3958aca08a8a162a9a33e3de8eaa008825ea019d921f2516764a991e50581ea07dafc65f541db2a99a0208f8a3a02a877a49cad5e2c781da4594cb307a8b9736fadb90b1c23e0b18b960888a3a873a3aa440a26a88a8a9632c8dbe90d81f6a1ea5ba5d94cb32a58aa693c4b9708f82c60888aa628e8b96098825e3dea1ce1c286d628e8cb24c59c6132cca7e1c286d62a981eab8d89a6632a7ee1e09c8e50388eaafa8cb29a24b9708f82c6088a1ce08f82c62e591da4c5c1f65d697ca4c5931e5ba97d1476c70a77d4b972b28aa608f82c60888a86219886a04a870a1b59a0228e8e4e07aad5e63291da37a89a62c79272503abe6afa815e11f830a93f8a162e5a67549cc97eb7a51db2a98a8604a923a8cfa16222c940e122abe90b1caa66808a3a393afc638481ea48ea33e476826249c892e07e81fe07a8a3a2b298ca18b821650382c6af9abea93fa4921a28306a3e8a1603183f149ccaca08a86f2b329b72924835270b51db07a8e4e2b29a3624b81ea39398ca18b8216503abe6afa868a0578eb62fa82c68d48a86858812abc342c70b1947647692725255a372b2822a1bc9b720ae818a95f58cb22a983e505caa268d540f6b18a2e6329416634940e5ba5daf7698a968ea910288a827207a81f6bf19daba1e9769769d4a252a992a64796ea6105d932b2818a25a9a56b648b96b4e5d8f3128ce175aea9e9e7acb5752c1ea09a5d176f788a9744cab69a65d07aa3818573eca6a8e55cdf56fa2865564b1b908ac36) (packedGroup 6 0x2cc8dde0ba830645a967e3dc80d20f04f1f00b948652384de13384c659f97260c18dfe64886ce3dd4dff2a88ece360e7be1ad90ea3c044df1378d828ea90fe445a11a41fa30e00b9b8d360c02e137991659995b92ffca9600ba3aa43f9102846a22a09c81f63c7470f56ea18e5f3454f387ab6d137c54e1378a9600ba3aa440a22a41ea2c25f6454f00b854e137a3aa445907ebbba39e64c461b1b3a0aa91f454f15384de2a5802e186822a399b0061bca1ce2a08ef20ae818a34e8b9a1849b4a19b85565a29f59186c8aa1358d0d153e87a137c02e1c29916135854e13797ce19181f61c39416186a53641a992260e8a462a7905208a8e661bcaa9e1ad86b263a972610184ea0578cda18186121a983ca121454f645af0664944df00b84de60e802e5aa9915137c02e64584d67438bfe00b9916135862e1c390728e0854e3b88e1e2aa8aca0a4a5aa9028c4a1b3a53e5c998ce137af7263a81ea8589ab52ffc02e59a9915276c1f6360454f00b9916520948a5ba9921138c9d28fc41873938d0a3848dea0614287062a0e1061ce4e088ac0105ccaa29b3406703d84e100bc06605c802e28e8aaa380a51aa55a3ba92d875e0238186395a58e342a5ea9ad9175061c70a0b0870a2ff86fd00bc17201981861e9802d092c826795402f0a1a51ab57a9561d7808e685824a3808aaa28e8fae1c2854e00b81ea395a18e1c297d62228616a67402f946ad5e00b454f94681ea56d870a48b89da00be51aa55808e1d78e022aa8a3a2b1a67a3b8ae3a4599ece9968cae9b9802eb059e61061c06605c828637fa51a07aa3663c4a51a07a81861534dff3c4a51a07a91de37fa72674551df55695366f995c13c4e9561d7a51a3808aaa28e8e4e99e8ee2b8e9e863aa8c42893a322478ad5e2c742871e98285276dbde57042875cd82862768f128e894413c4ec4e61049db94681ea55691de57042873b8a51a902857a87c417301981720a189d9382c23625d90d537fd842bd997d5342ca3a3828bf23aa4af708d8ac27e74adb2609f85276d40e3428af637fa50647fa30e3f8a382276af765f481f6b9099ae0919a4e28b80ce2b698d137fc9ae36fa50647fa25686397d12bdd40e1c282c22bd8f1237fa32a19686465354dff2a5954657694f628981f6191ac6e37f910203380de88a959e09a89865244f135038f11481c9364aa4af75038d0a26b8dbe3c4920689f8af655052072a595469aa95d93c4d53624b95c1342cd0a9418f1147fd7d6bcd99293c4d63abcd966d342d6761538f126feade6342454f551854e55a42875cd806605c8286941940e47f95da3c4cf1255951ff503a2ba18b956a342d20647f8d090a1c06605c940e59d828651e8e2a956942d51ed5fa0a1d47a5ab862e6108ec60a156afbdda21e610567773795c1503c70a50399f23938ac628e8e125cd8eaa92d8bf259d802600e823267b8d261bdaec159de352b12566f5d6a37a5f5563b5f4af6660f5623340ac7d05cc06605c940d526e78e54e543b9e3952d05cc06605c9439524c13207241739418172524907a572549319ca3aa440911641f907a1c58dae1969ae2544830653a41735268e1228e8172524549ba1e9565524e3aa440a22a2a5a87a5549473bf6827150ec06650e870a0b094725cd86fd51cd472599991951cd47219c9666083a30e36ba3023f797226b88306af9547351c947bb13983d51cce1228e8aa28c395fe4658fde50b81ea8d089b61859ae2befa139510ec4e22a543b5cd806656f922a48c95b65ba9559503c70a0b0ac594c5c31e1214d2b3809a0234a51df390862eb4851db28ba7b53bfca3a384afb5186c61ab84a53641a8a467674d83477a77aa934d2b0b19bcd343ca2691b4ba3349a6752b6c97a47645fb24e85faa24478b1e289b5211ce1293e930e05041872a58ed6bec8271019c0668e7818512bca6a93c418706184ae2114a4322aa7ca5f24847946ad5e07a8a3a2a28e022aa888a18586469879bde5f244af12b8a3a96344af94681ea28e8a8a222861618b93723b5a63e700418706184ae24b97d112bcec612b8dbe447919e46d90528a8907e8e644af2118a3a26b84ae276c646196961512bcec62a88aba1c584ae534906a41b81ea07d89d288aa26a8d097a29ef9baa220906526bce5619fa1e9211c84624b9759061d736061a37660f41872ae8aa23b1a286061942e1c584ae534906a41b81ea274906688aa26abf182766ea888260641872a88e121c2868a9568e2a86791c288a8d0d05fc17e061492f07d8646222ed1e12b4847390862e8a1ad2207a81f694697d11fee342160995112bd4d21c589ea271a4cd076cd12c04a96d050ce5619c8eb5019c1da019814212b87a794681ea24b44af94681ea63c8a9e28e827288a906eba99842963ae1a5f5414301981da05084ae28e9a4e29087a61fea2ba191865a58847fb3958c0e19f8eb636fa3aa440a26a4c547a75f5a2c21c4c64691544af01981da05087125cd87a68ea911641fa2ba)) (q (packedGroup 6 0x8e0af2e1ada28e96e840e07b81f237084fa40b8f820848dfe87783060349685402c70a1b5900a5f481f61c49c56693500b0ba86622a88ece40249db58197d5073c6621c5938e41c89ea8e0997900bc2ea28c8662a4b90ea0ba866200b81ce27698423b8871641ba22a2aa931e5d686ceaf68e1e91f9e2e22a981a1358a9e09c81ea87e91326038afe2efabee7d3531f0ba86621c590728e090ba41ba22a41a90524dd936e43a984207d997aa20a2c2091a7e209aa4d2082821236f8dd63718a9e01286b6606840e104a6263af8bae22a49db0ba8a32198802e1c28e362768216ba9906a41ca41e42ea382173863254083360e58baa4c786ce59a531f033869a0ff9615073c2ea198931e60f936e4dd8aa230d8ece1c5975a41a906e41c905288aa26a42ea382bcb86b609ca5ba073aeb2368840e10481f2373902e40c8f82448809a0848b7238ca1de0daaa8203380d22ea967658b531f0ba8a321988e362768216ba9906a41ca41e42ea38217382ce18c95020cd83962ea80ce4c796760ba927e028968159dc3060fe531f0ba97d24c780a159aca32198870a085af1241a90724e39a269079bb636f81ea17199c61a856670c39b9158ee85e12b563703380ee039825696d82069884e9380d9dca6f5463338d86323a45623b418e9157fcd0258887a2251915641490be658aa9d333caae25aa5ee3339c0557eeb6279e55e7706983d577c2360628a5e69254e35aea25a5a854d309882b9524e6e61244edf3b784121ad548b2a8a0c5520c9823308d91323cec6b6044570518c8e11548172058c1951ec15eb315337852822a4cd8402988a2bd515c1fe510caa6b51543739e8d9950bc4d654e540f6d99b491c4c71209c4c2f30a8c2e80b461b93586194e3c716538ae5d162c93a162470f054870d0acc70a0ac513f057913d4c5c44e6b452db3959cb14aacb2ab26528fc0a94554a1c06268f51e339291e115bc56eac54b472cb8b450d3c0860d3520744682e900bce6e00b51ff3478d1634982362c751df28c92d924dc93660d5177380af6d362d0d636251670dba03d452ca324a151270b796ed43ad5de0ba459702a85968cf507b2828e5e84750676f584a27d64f1f2749d11343e21a0ba4c370ba866237481f650d9bba460a4952ffd30e30644e31389d112b0e25a60e492f331ae391c3c98284c44df2b08e6a96c433f21492050bac33e0ba8bfe00b833e1c382eb24ba39e00b84de352892e0cf95ba52294828c38fee4748c366488e1e2aa8ed63f7a4221ad892a13aa22a08382ea1c295fe34395e68c086161968e2a59f8872a67972627f843275289b124bc33e0ba802e575a506649488b1e49145191d126b08433f0ba802e24b86460ba8e1e222a39e8ea911641f910288a8a262a5802e09ca92e0cfada607a86165a4ab6e5d0488b1918f1e16d82ea00b84de6498ed6222865a59f90665c98cc61b38306ab4a47d419d126b69488b00b82ea6498ed6520948a147871622294d241a907207a81f207b89ea2718e3a414a38287e82561ad86b263380d6103a509191c2ea00b864624bc92e8e78e279e397e924bc2ea00b992624b97cd191c2ea191a3aa8e9a3aa445907e4408a2600b993aa4b8dae0cf86165d09a225a44647147802e3c785b60ba84de35299266488aba3b58aa236b97261918616196967e6be83066b891c28678f42a5b89d233d849e3899905191ced62ae8716534906a27490528a8928e1914f1f0ba8d0e00ba87a8e79855343c2ea00b99268dd983923fc1fe26c471b399a38a3478d163b89efa3dda5d68b6a472881ac790bac71a34382ea00b8a968ea8bfe43f9102445a11a88a907e8c382720cf81ea53bada619b951615383066b8a30e574471b34384de0ba802e973822a1bc8e662a5a3aa1c688fe9e397e523fc8fe8ea471b00ba5ce445907e0cf910288a90fe41499f2399822a1bcaccabc9968e19b871a09d9b4a1819b9604c835613a85020c18ca6a6486ad2f7ce6608a86f2b328bdd348c66e0c1ab5a181a6221408d2137dd14a3264d0f0ba8a961378d0e13199f200b8f1e37da87a4e396c29e38f761b397613c7c4c6133802ebbd96365b0a78e8eaa2ba5d89c724404df700ba87a614462f94195d10bac02e0ba95ba8c3a11a41a871a00b82ea56ea30e3f7a26a908a22a8638f1e5f342eb18b802e13782ea97399221c286f216d8d4a7d199b666c86d614786473b38aa21c6ac76b30906a41b9052419a22a89aaf2e8a38f020738df518bc02e1c282ea97384c65c999222a88ece18b97ce1b58646402cb1a914462f00b84c65c984ce59fa5ce648822a1bc8e66521948e19b8306ad69ae2181906e13a84fe1c59b6a090862e988a2bea3e462f1bc9a8d0f0ccbe4c542eb00b983a18b9486137870a27687165f3906a41b905288aa26a3c782ea6488e1ea8788025c9acb663a42eb18b871641c900a41ba26a88a906a414802e27697ce520948a2a88dae3b3af2e8a3a2e65c986b63c084f213d81f237f840e) (packedGroup 6 0x1958dd20af871a6438ece5229602180919e274a7e62ef9d1210ba2ce635878263c470b1c28ec618a9726521948e0af872263a875663384c61b9842e8b29c351d5c4c6bda81da64147230af948e521947a332898291791be131470b2a8972e6498a32195870a63c871a6438ece52296023c7919d1c6ef6a1b8470b0af94ae529947a332898291791be1b8e7e6580464733f8d125ee44df00b80ae191957a1c2802e137987e5de98a662a8ec607d8aa21b8822a395a8ba623889a8a38dbe3f089ae744964a27589be19395f11b8c70a00b977a62998aa5fe8e4207d802e1b8863a623a36a3e98717bf796491b8ce4234486e11c2c02e5de802e61998a647697fa00b98a607d8aa22268dbe26b964a193b031137c02e62991ae00b870a5de84de62942ff25182fd137c02e619815e28b989e62a8a3a9ed97fa08a871625a818a3ed84deb73ad911c5c02e6198a2e9ed97fa3958a3a07d988e33e86e26ef89ea093861695188991c4c79e1e89a56623470b1b59c551c0c1d63de42ff28b8e420bf46e33b18f4a1b891c10bfccfa1e882fd191c02e629977a62a862a628463b3f291c65af46338969559135d4e25cb44c76498ac25f343c318e984d0bacdf24e042cf25b907aa2e420b4dc94a68969319081d7fa89698a9073caa2898402f343802d028c1ea87e959d00bc2ea91183c20b38ee23bd802e082950e02885b61c282c207389da08143c300b820a5438dae56f40a31c083c2082802e0ba8a321c2950e48a923255684c6689930a07a8dbe02895be2aaac0626c40a302882e90f0c2ea198a2ba0b3cd22082c702082426b39a9fa5082c1ce082826a0b3826a97382090b3c02e1c283c109ac2ea19884d6131872241ba22a41a9052082826a10293724de8646bccacb6291a4d21ab983e606827607a84ea387a1fa989a34204ca35660388aa27d8cce2ef95fe609426b0ba866213584c61c8907242e906a414a41e1478a3238d82160b386463b78a4a294826a1d5909d135c02e082851e0ba86624af92c61c5906a41ca41e41490ba3b7826a5ae802e1c2a5ce0f0c6f25ca426b0ba8a321988e3608580a2afd863217185ce2c98da20d0a5fd082c51e0ba8662082871641a906e41c905288aa38209a85b643a8646102acb636b94a252aa2462918eda93486ae64a827607b81f213e8e1e8cf813640b98d63e08212035a1dd09ac2ea198871641ca38242e906e88a906a08290ea191acb6610a2462928a5257891de63541cf1c081cd082c02e43a972d081db0e87382c2be741cf09a820a081870a00b86d208881ce54d96a21bca5d2102a85a7b741cf07d871249581cd09ac2ea198a45600b82ea198826a5f496a23b3864509ac02e0ba866230d81f65b1a4d219142071c2802e1b49d7a0ba405f9768a36b15861900bcb420f0802e1b3870a754402f0ba8a32198a92e1c28b420b082ea00b805e54d402f00b8bb2399870a2d082c20f082ea28c866207d805e48d922e1c695b61358b7e66aa0fe41b9072033820627aa22a42ea3da6fa826a5639a161ee8132a2eabb5348d0ea5704bb31c28b420b082ea082805e2ec9d0e766942d2ecc2ea082870a2d082c2017920643fa2a20f086623318bb25518e2e6f2937e5b68baa33da93e54c4bb37668209073c2ea07d81cd2d0c2ea91183c22d086ce00b82ea2ec86623489832af94d232d083c21b39f592ecc3c200b8b4297390ea0f086ce33182ea198871641a906e414a22a91f8ec21ad8406122813205782762a7a2452d0c70200b83c2973820b0ba86621c5906a41b9072414a22a42ea38243a97d652894aa07da2c265ea8829f8824609aa4d22a7820a0848dbe3758dc601286b663c840e104a33e3af8bb263549db14782ea1989d3a15d857e15e85567279d8a6fd9d1e2d08da207b8de285184f90f0c3c21c0e4460ba44cf8019bc6a3b9ed90f0c02e0ba83c21c084ce646a21a5aa95bd133c3c200b87021338ece0baa21a2a8802e198870a4c782c256d9d3a1c5866e57d907253995a242ea38294c91ae563470300b83c213382ea198870264aa21664647032a8851e00b85b610a82ea19890ea3b38716647906a135941657d9052b1dacc207b81f2bcb86b637084fa1038ea1133c70a1338222b16a1ce0b044cf0ba86621338c3607d992a6f79919133c9da5f443c344c900a0f082ea886802e44c8e664028702198949e56f86f208a871641c90ba8e08d225a08dfe133936e7d14d231bc866e3489d2537fd68270ba53228d98d10f0c2ea886851e00b85b6198870a2a88ece4c782c248b922a48c871641a906e41c905288aa26a42eaf2e1ada28e09da5ba13a840610481ee04c8dbe3738dc28d584fa40c912238c8b1a37f83c2aa0857647f8b7674d531f00b8e661bc822a4c74d23399822a1bcacca348536f08a86f2399940d4c7cece2a8802e0ba86621c5906a41b905288aa26a2c6af2e37f84eaa745133402851e43a802e16d82ea198992a52894aa1c58ece41a906e41c905288aa26a))) (q (packedGroup 6 0x37482be80e803ea05807ea444ac30969ef52afc0d61c681f6718842a00b98a662a8aa218a8ec66288abe6278c8ab60a03246cab7233a8fd27879a023388c4e7bd843a09e4abf00b81f67188abe28e9a1610a973e3039f5a5fea02e1889fda2b09e1e7d7844a096a0312b0e5fa0f8a82aba398652afc42a59282ee1939e1e5139fd91b8cc8a32498e50cbd5e664a403fb57820200f8aa210b832e1318a321b8471b035842a1c68cf21b44a4bb7095b9111caa2112844677c8f0127ac38676849df64995c240099291c6c71a03549db10a8cf21b749c766397cd25bcdbe87a488b9f387f51c6c42a1b74207a059e1d035c0d6081972e5a8802e02b81f609196ba9d891a62229725081c0d62af89da277820625b97ce57a8ed69c9a30e9bc89d25d68fde3f0919eb7c97d22a8a7be469911e3c090a22208dbe1c6496f035a762277420727a80d627689de07d8246292820628e983e271864e5a0973e25b9919292c9ea03589da2778a4a07d91968c38a463f78fee90891d21ad8f421279f59292c6ca290e76264849df5f589da277820664a89ebbcd80d5277c0d627681f664986567a789dd081c6ca08149df679863a28c86ca64e49db03588ea00b977abcd98a627681f600b93ce4f1896e271989e185a63d276c1f600b98a219589c708391966798a46960496f083a282291919523ac02e62a488bb7c96c518edfda18ceada80542c759b97d1091edbe8ff8fc29344207b7c8772946a956380868e8c8a14ea0040d7035820609195365a886ca44a86ca2b293225d68aaa18ca602a558e022d982c63ca46337f68772135c63e5f342470358206091950e57086ca135adf256e8a321959fda19d94e63b5a0167f685de92744d718c95c1091c0d608182465cb84d61b9a0161b982ae1eba2ce8b297262a08a32195863a19d9252a9aa412bb683a2789463b1b99fe9135c0d608184d6091c24618e86761b280621b9af6a34f888a23a8cfe80448eb6408d12804488b34f991e5a1990e1348d027d5478328c8bc2904463b1b986ca1ce42471b281f618e8246718463b0cb86ca18e9d4d1c4c49a6f5463b1b2a38e7f6432f1959dd9091e95638087728c8808e2d9aa26a00420700b977a00b80ae035957a07d832e081822a1858aca00b98aa091867e3958e02592863a61f8a9e1c4988ea2eb03261947133b5802e52c81da627a5ea619463b00b8aaa4f38d29091c1f60cb861600b98aa62886a60918639152e2a25b8424700b98a22aa98aa4f393c6336815eb408c066238246619432f2b2802e2aa854a1938656188964a62897fa28ea51aa558e02395822a3eba1aa182a9260cb8605152caaa2b2820608a854a28ea51aa558e023958fae2858eb61828606203930e0cbc32eb40a3c5152c02e62a81f6628854a18ed87e2a78e2e4bda2c1152caaa00b8cda057ad026238246619877a44f424728c802e1c482468c9903e23a989e24c876a4318bbeb0e42473b58e2e28c884e344a41218ea3e28e087f2091420700b8205137ccfe3449891035c4de03597d254d97d6152878244a86e608a804658587320adaf6a5ed8d12459a97e812478301196165d6875799a904ebf747231b99389152c9ce5f4854a5a897d65d68ec62a8a66a2c691c1152d75a15297d51c6c70a5e8454b3b1a296470a26a4478dbe90886b6471a36a88a8e42085afde585854a18f97ce99497ca46697a28a3870b07aadb9152c5ce125aed9035c4de1c280d656f992a152867a579454b64a95e639586e608a860613a81f63b5854a1aca422470a2de6469c6a86ba651152d5e65a0864e1b99dc24ca40d71c284de035854917dc132488454b570854a18c40d703581f6135822a1b98e5619e81d37df8605035c0d61528a3a07496321a385532b2ab62133df5a7a284a212584a66f59ef6a3ba035074c2be28e8aca074868e1c9a8ca142ab627ee9166678420b002830a72641d30828ec628e8aca577871a68587ba07484ce188855222aa2de470a42289a86b214a911d154cbda30385520daab7660344cfbb684ce2908cfe801902635096f1133cbda30385f60da83fe0689e7a1289bc5074c1d2ad8aeda79e84a212584a6133471b0afa861154c71a17d981a25d81da609454b28e81f634ca231074c64e188962d035c1f60af8ece28e872264780d6610822a1b98e5619ea2caa3296b218140d73b394aa5288aa207d821618884ee154a6ce8f7a42e5a18dbe3728dda416905e4148e2a27789c62748e461a3a1a640ea3820748fd2437919e635854a094827a0428f0201480d631b47232b2872208a86e6395867a9e9af6a7464723610862213b85521c8868e5a14723714a3227e8471b0af947a332898205794bac0581c2917818203e470b137870a56f95c218a95b91c2c70a5b1992a1c6991a706983e1b9af6a34f8266812471b0af94965279c1a3b5983e1b9af6a10ba2ca6429c3663481da22298ed1c2c70a1c6862a64584c61b9af6a34fa80d1c6c70a2a894a652b99266478a32) (packedGroup 4 0x37f127a0350c9dbee61f42f31b897223219709081c00275540d7582a29501fc0d610a871a00f8ef667682f20c99a161eead5e2aa9322081a35a01f887a1f8837eb8d81de7879fb210e88d2866a0223c3806a424a03910ec42a80c8a1abb543270bc803e1c697d600b977a01897ca94697ce38b9d4e0af8b3e54d42f300f871a035842a07d9c626858aaa0818a1a7d7420710a9b3e0bc842a80c8f2611482050bceb72787843a2b042c70009d4500fc71a035803e7d699421c680d600f82f27d6844628e842a15495360b1867a5cf92da7f696160c9839a78744c76ffa17d111c03e03589c65f542f300f824700b977900fc71a67680d610a81f671882f200f9f5a2779e1ea44844a8d6807e80c8aa6680ae36763403f0bc8abe035871a07d9f5a00f84c6111992264695be19584da09188a67f6444707d9c6210a9e9e3b199161118c8a787ab7280c44c70af84c61d0862a1b995e50bcc0d61c681f6718842a3529f5a2779e1ea4482f2112a35a80c887a2a9898223488b680a9d4e808a40e2579a89277da1610aab72820841e4ef45530afae1e1d2867a15444c70af84c61b9874100fcabe035871a07d9c6210a992664a89de))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(11,65),(12,27425588877),(15,34157455456),(23,612861328630181466897466518),(24,66446017),(25,17139119786153),(31,66676832),(40,2347300519429967723541),(53,17078447666),(67,4203841307247986732),(72,12943191208501),(80,8777707397672629),(90,14251959336598),(91,4277589541349825160),(92,32827442),(95,4348802641733697170),(97,8989158978978978),(99,17075106320552),(115,17078481524),(116,4438239733014395412),(118,8743768857161),(121,5231952810021),(129,16243342524461),(130,12668856783493),(136,66975412),(139,4600475285175756968),(143,65379011),(145,25817038900),(146,2273281190365135982742),(153,8954175500116591),(154,8140671397221014),(155,2301023644714708327081),(159,16792295131189),(161,31998186143),(163,22555175719465),(167,2143323063449517892746),(171,34007775905),(172,17066633495097),(177,16243074089005),(178,16243074078765),(179,1140215812519924980335766),(186,17411308349490),(188,8458291192846944),(189,4265089108316727),(191,4476814218793527),(192,1034984972338380950020),(201,4330646465127170112),(203,8954172293576800),(207,22962928652814),(211,31327619725),(217,1206541370265864784929954),(221,8319618122078884),(223,31993127467),(227,15967658250281),(228,8177090298945577),(233,8738942620824116),(234,15967658264617),(235,1034912703361620644356),(239,16789577950741),(240,13250643213184553),(264,4349787871661610656),(267,3501596492102188676),(277,10563087274891818),(284,26332602867273),(299,19549137221212),(300,17557486925986),(301,195169),(302,16593392058527),(303,49366573),(305,8954180093729452),(307,96422),(309,8738106683715124),(311,8458431316680256),(312,7453395758326259277),(323,16789065984549),(326,8776878598490248),(331,7190141424670759),(334,16446948195990),(336,32397678763),(338,108330617),(339,8914314861040276),(347,17350658451109),(354,4476813820862029),(355,25410480786),(357,27567422133),(367,8391306798121),(368,8597930790430773),(381,12942509889037),(382,3876959087794702),(383,11842743254678),(384,8606205399096),(390,2337880717863259822754),(395,8883525435584609),(396,50690233),(398,50690104),(400,16247378778820),(401,8458429706067508),(407,8597655509820949),(448,8600134112849557),(450,33484282389),(451,16593127053963),(452,25270182443),(453,5591230499323412535),(454,34140940384),(455,760359409454779849308697709),(456,13288140271263),(469,17078447657),(477,13287603126431),(479,586208273880610171956577420),(480,8743643541545),(482,16796596119685),(489,66450017),(491,17137101783199),(494,47262343),(496,6803665794192031),(497,17280324182221),(500,16240656586797),(501,108311071),(503,4258765695987309220),(504,7226149638314630),(510,2254851860970495896237),(512,4602589855015332514),(517,1173420168942175399813782),(523,4477021459104336),(526,8775229331048584),(528,20023897641),(529,4493340661560471221),(540,4566240478412495529),(541,17143558150825),(546,17076624927),(552,17418436583085),(570,34141699168),(573,14680281859530311),(575,16797136939653),(576,26267918594639),(581,8495679432104072),(587,17557487739565),(589,1580335451889866223424068),(603,33484796021),(610,3418941760486934),(614,6697699003100725),(615,25817073216),(619,33484271273),(626,34273574555),(630,25953658925),(634,5851882348365833),(646,8916789701465741),(656,8883521274822687),(658,8736598361423917),(659,2301077689013241475234),(663,63276686),(667,16380513033265),(692,8604455579728),(694,16590975636653),(701,33471426198),(705,8175441562619960),(706,32407133838),(709,16265801247),(717,7262026312229420),(721,20080192932365),(723,31858968621),(734,16593392080031),(738,4367980190407951522),(740,6485339426280975),(741,33474029685),(744,17557086397135),(749,76834243267332178743472069022212),(755,14445087),(759,2356327849308660257439),(761,17551300312730),(767,4476031122218791112),(775,8742248285556901),(777,6626366855387176),(779,4476028848825252894),(803,26130479637037),(805,16590437715113),(812,33474013717),(819,1206541333038802223580300),(821,4367838968524921506),(828,34007775789),(833,3756204266270320526370),(834,33484825317),(854,4582001974488361000),(859,13483394603208784),(864,3510547899408979391580),(866,4602449121967710370),(873,34290916532),(874,17074515487),(889,17557477491373),(892,66447036),(893,7281765152180967468),(898,63298755),(901,4602166747718304927),(902,25281229353),(905,8953897133076577),(927,25276473871),(930,4476745504045097),(931,49368206),(932,12943718108174),(934,17350524261044),(936,10806830820496388),(946,7453325250130393170),(948,12942115365421),(951,160875),(959,4493339146634990726),(961,25281243272),(964,17557489020084),(975,283428026553844494749947938),(979,8988606929140898),(980,32827404),(986,2226585613084924648586),(995,4777833921411843106),(996,760359852176637620487526522),(1002,9472643532088850),(1004,12529534827048),(1006,4546042854455405086),(1009,17078447636),(1014,31720030253),(1018,32007199),(1021,34007767712),(1034,17144225565846),(1037,16240656597037),(1039,8917891906114700),(1049,49355815),(1056,33320493),(1061,1034821540104991952933),(1062,11064133895133306),(1069,34273575071),(1076,15187352095),(1077,62496963),(1097,6697560234082463),(1106,14539473367370807),(1107,6803045302474861),(1113,25548639273),(1116,8671190054694055),(1117,4566419425677373602),(1118,17350650857140),(1131,53842557),(1143,3816035925012467192375),(1144,17419647444658),(1145,16806888013),(1147,25277569069),(1151,8988677405264034),(1152,16524544678060),(1166,33484282564),(1174,33350189),(1175,25548058165),(1176,17556937473209),(1179,15147327384229),(1180,8776811894117060),(1185,34291966671),(1186,6633563740597934633),(1187,14868819300517),(1188,6626366555704357),(1189,13287468391071),(1190,687824303071923568800781404),(1191,17137103104672),(1194,22279221416452),(1197,17077690911),(1211,33320489),(1220,50691632),(1221,5992632068366893),(1228,34290891956),(1229,305095109139364199802615186591),(1230,8738942889259560),(1234,8390120671074352),(1237,1551522717984599446950421),(1239,25277522447),(1241,25953661488),(1242,4293277228008235565),(1243,8985027473132703),(1253,5984762472143557677),(1254,8390120671074353),(1255,34021152444),(1281,13079830937759),(1284,33350175),(1287,34276208301),(1288,8596276662003220),(1293,1206458305557263213487266),(1294,7190002643802142),(1296,32802941061),(1298,2256100084749999693),(1299,12736232770197),(1301,32802957957),(1302,4476811400223246),(1308,19549805439580),(1310,16588953960584),(1312,17418436595917),(1316,1885177719484096518276),(1318,8456640042943006),(1325,8319482690855504),(1328,16592184382125),(1332,13078080593035),(1365,25277570097),(1367,16036381933609),(1380,33480863913),(1399,66684575),(1406,4006808962331602982),(1411,8878298189060685),(1416,1777966269414965464051768),(1418,2300969212292063648425),(1421,1324055378071680102740024),(1422,5125078404243732060),(1431,8562883862291606),(1432,4476745504045133),(1433,8495195177441961),(1436,34276208308),(1437,8175235813952648),(1461,56034701437),(1468,12667244277809),(1473,16255052319),(1489,31333109385),(1507,1178151740606210692957338),(1515,25468959),(1535,17556950868681),(1540,34288012990),(1547,25277582478),(1554,16807652895),(1586,17477865619499),(1598,8953900371606604),(1617,13218342826553),(1618,8313701097821716),(1619,47274312265),(1620,16588957899428),(1621,3483476612014489220),(1622,4957074903077),(1629,7444246649322380877),(1635,33354285),(1639,7590689103160603191),(1640,612899310999034576588597922),(1655,16592184367785),(1656,6415947799750184),(1660,66970307),(1664,65391309),(1666,17549412613774),(1668,12847524401648644),(1669,47262347),(1671,8985372407709316),(1674,31853726349),(1676,11759358618408009),(1678,6633282055434428457),(1683,66164829),(1685,27836910751),(1687,31998188191),(1688,31322895015),(1689,13012050987653),(1693,26887408265),(1700,17419646114477),(1704,13012050987658),(1705,17349582608037),(1706,1078270508649607589013516),(1707,3212551775088563213),(1708,32408456912),(1709,34021148820),(1711,27835842695),(1714,8878991301169182),(1717,8878991301197864),(1719,12531117088788),(1720,28680765393021),(1721,11704359475748),(1722,8606200393269),(1723,34154076905),(1725,8316179050426413),(1728,8949223143270444),(1731,34273581227),(1732,760359372506966412909147245),(1733,22323216425),(1734,11704359477293),(1735,11701114395173),(1736,4602448914733434018),(1739,4406445881997400),(1740,16380511984688),(1742,16380513033264),(1744,7755431620466853),(1745,2356525902418592488098),(1746,17548210687135),(1748,8989016565060799),(1756,14320815146638),(1766,27567407237),(1767,19747233417341),(1771,37612711444),(1772,17555867406990),(1773,14825564654596663),(1776,34273585311),(1782,11704364767277),(1784,8597930794108981),(1788,16517135392310),(1794,2327898200654345443870),(1795,8178673267856036),(1800,8954164491370561),(1802,1178123980559256849576098),(1803,8670640292843158),(1804,14321476255372),(1806,591413968056357267730485),(1809,16245767640204),(1810,16036515629700),(1811,25819955855),(1813,32400308397),(1815,30913940105),(1817,24204367525),(1819,13150294462095),(1822,16792291452981),(1823,17413864523916),(1824,16517135392821),(1829,62740103),(1835,32122949799),(1837,32127669925),(1839,16593392081567),(1842,8949360036986919),(1848,62740013),(1849,4406377429626933),(1853,31746591),(1854,34021144731),(1856,62225067),(1857,2226567985576936021130),(1860,14539541818416717),(1868,8606189645365),(1876,50428062),(1878,16808963637),(1882,32021037),(1885,32916139551),(1900,62472235),(1901,16236599597605),(1904,25953911352),(1908,141381953524299882552780919300),(1928,6677621152301),(1930,12659578950200),(1931,8918858810620077),(1934,20031797791),(1935,32793620),(1939,16861147254949),(1945,16239844942381),(1948,3982512202477097),(1949,3419216906841641),(1956,12531150969003),(1959,32830005),(1966,12392635386505),(1988,33745336929),(1999,8605126668365),(2022,17209723279531),(2026,16860476164749),(2065,16389002271)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x2d2802e6769132b7ba62a23b890e805a18a1768f563d69fb2230a90a148a95a2058f1610f85a24bf402b6a29f5a00a83b218e402b030802a13380526f58742a5faeba0698d99014c0c200a9f5a6a28bb20278d4a00b804a35f8d7a80aa02e1fc80523e69022139849a10aa85a7bd40c30c0a03618a80c10c0c0c20db802a3529f5a1339a8a00b804a35f8d7a8d7a02a80b86761fc9fda100874a17a81966cf8ed2139901e44b908e2b7876e7f5a0220908d21030c02a7d69a8a6f58bb26f59f5a030a02e0db8d4a00b804a35fa02a1fc83027bda1566cfae663e6902273884e50c0dbd61269f59030c04a35e834d00adf5a1339a8a00aa02e0ee83020308166a5f874280d8d5659e82be53a83df0838a263e2430313380c26a2802a80b9f5a012830280d8d560ee802e1279ef686885ea10a83de78743038d786761f98739030df5a6f58bb27d69bd6133804a3108b9a1268d36030a01500ac4ce00aa0360c0862b7d6804a84186290c0e0360c09bd500adf5a676804a00a83da1ce9aee1ba89de1549ef5030def61ba89dd00acb4a0308029014c04a74b80e26cf805268a9e1d1d0c74a71b87411f9cc422e68d361baa35d119c7e611945eb118a1a1179c5e617a402ba73802a2e3a1c62d28c2228f82de310a98a8df8f85246c0564aa443f8dfa23a10f491327d8a0aa5248873bb85da3d8483b00b98ad20cc63e5fe482b00b98a11f3cc422e0a18234e891a20e47130fd83f22e0abf1176cac63d590dd119e0266a087ee806443f9358dba82a43df2cb8ff10f5c02e4f143a3087aa8d0e7c7621d99b710e6c01214241032479b521efa71502dcb5abb2406b3349b45012c4ce80c802e02d806a7d6839a0db83d20f3a02e6a28d620e78d326cf844e139901e4068f963e8a8ee6f5a85a0129f5a80c844eb9981021f38b3d0e7e03201a84ce0e683d280b8b227d68d620f39a8a0f2836e00ba0360e7874a12a9bd60659b3e069844e139a02a40787f244b8c4d0e7c06a133839a0f4a02e80c80b63639f5a35883ca7f6802e627834e6f5a0168629fb20e783065df85268d98abe55f439f00b80ae1138bda6cf439b13380b672b84ce02da0360c09bd68568afa6b6434f80d830312a9f5901ac0b601a8c5aa21406b0c0806a7d680b6133a0360d3849212aa0166f5a18a02f81961d2868e19d868201190ea0daa6d2a00434f02d9f5a80d84aa34a4303787a0327d6844a02d802e02b84920458d4200b9e1e80c9f5a11280ae124a03612a912901ade1e80c9f5a11280b61339cae80d834e01a925212484aa8059bd6a6f8196177874901ac34e80c9e1e7d6844a72ba03630c8d520e6839e0e89fda6a2a02e698a9c62e3874219e85da20aa02201a81b680a8d962218466a0083010d3de1e80c9f5a1129cae00b80ae124a0327d6844a2ce802e80d8d520f5964e3638d960d3909680843d77d6839e0e891bd02de03267684ce02d8d4a0df9f5a358a02e0f491d90dfc0b63529ef600ba0321339e1e10f9f5a1208d663588d5202ba02a80ba0360df83da1ce91326f5a17a1ba89110dfc02e02b92520e6839e7f69a8aa71867a20c40b77bd802e80c84ce2df87120db80b60f383ca7d693be6a2874a44c9bd60659b3e041804a139901a3e8814a22381a680a40b71c48b7e80c9ef61339e1e10f9f5a120837e5c88a96127a0360f7922202d83d61ce90261c886ea544a5865ce43df00b9ef60dba03210f8b3a0f79f590dfc4ce80c9ef62df8712787843e7d68b3a0df920636792220f581b61d25223100913219da35e6f552070db802e0f7c3de3fc9a89476cb56474c0c2a7a4b7f00b93be02b913244a84891c4def61339f5a2dfa97e1c44b7f2df9f5946fe02ea6b9a89466c45ea7c5153a6f8a6fa7080c729b9b39030cb8ea6a80c6030513f10a841d317cc5e7d64b3f21e8b3d44cd35e7d6512b2f69bd543acaaa1b88f2d262ca1e26250df2a1812635050c73b8a8ad3fcc0523fc509f01daaed424ca6a546507b387a14d3cdca663cd507329aa69141be29a29e903d41ac02e62740c3030a1bd1f9c7e680787f269f47e71f987ea6a1503bb918f5d402ee463d9401f007800e03e4fefb4b81bd3edcdea87a441b10a84193c7cb564544e9f39586728aa4e932b2984537fe4fe0ae48ef6c388ed376c3f62e6ab21375ceaa3958691372cef28d4a8fe0d586f5371c9f627e8ba69c54b432e38ea62d04daf2e0974534cc45e8764d2b44e9bd5317cc5e7bd4d232699c61343c81e84e4c6f0699d4d0dfc37e7d64c5f1259e89285cc4236645eb17a8a15313cd4ea634c37136847d301cb5e9924bdb0659d4d2ecc4aa80d4b7f0df9ef52cfc13280c84922248b3d2d0ce9e3e14b3f84ea0212c6d7fa0ce96492b0ebe659284d26274abf0a69d4d277dc9640949c7ba3a02d257d0f680c48a715486b51b8cc5e6b6462b1279ef5154c496126849e3a444db313812a87084250c9c326629445319a9fd9111ca9ab74443b55c8c8656142f30bc991a58398ed) (packedGroup 6 0x2dfc982b2a4b3b18f9ed92a6e85a17f8a1240e488710a82061b647c70a0975d1e5dd3a743955e0ed9d7d1e2cdbe51540e328d8789029de025b4ac2e5409bae4528bae01380a63e380e1164ca9a4d642071b082065b1859222186c21f1a3aa440a26a88a90fe2ac8aa23b3a28e9efa5ba3c081ea36f8b3a0af87965454b3b31a81322a899862cea6da21388825428982711479767c86c20af91ea1e547c71b087c5221d9f294186c24b097263b3a30e3fa8fde13aa42289a86b696e8dbe1e59d5e76c872639eafae2d59ae11e5c6c21cc872a7709ae23d386660c59251164c6c208196c61648886289a3aa440a22a89a87964b492ce5cc95166879f3e8a3a5ba5c38adf07a8dbe51047971b096c68ea91068e090aa440a22a2a88ece8a2a28e1088dbe07a87960af8b39221c2061b085921f1d50e0afa3e51e5d512a97950a1658aa64d59505164c6c208196c6941820e2a886c25c88ece8c38fde88aa26a09da8523c081325c28c6a1658aa65bdac8e296971515ec18a6958a0e0ad45633228423b62ac81081c6c21e582062df99f21f1856215e87261ba86ee57495661028bb218f95aa7318982108457b0818b7e15886c222187461a0857e15e8b3a53c840a2e4456367c86c25ebb04224c813207281c244eacd26f682da16485622d8a9de50d47c71e58b7e67c82061ca82be2b792463d38bb21f195a92ecd2462898a96b2d9e2288a95b244096e6702a62d2b7c6c21e58b7e081872a22199f22a58bb216587c62b78f4e519a7325094bb367c8a968c38fde88aacb609d945204c840a3d39eb26bf8b623a54b7f2df8bb22f686ee9f695c92f6c6c222186c21d1857e15e857640d9bda33a88d6baf4bb31b0872a0af88862dfad765724b7f94182052d6d5ca559ac2e56642071b099222d6840a2df820656f86ee51a94061a096822e4c4c27ac42071b08b7e525adc28c38a463f78fe288aa382b2d827663b8132081acc61ba80ce540983d2dfc40a1ca88867c24b5b102991a13286c22df8b922d695bd2e4c40a64699221b0820eb70a30e2918fde88aacb609d98ee04c85962a998d22ef8a5a642ac8eb389d02afb9cd92dfc72a2219eb11e5c7962df824267c8aa23b38b922ec86eebd2923eaa79d6a41795a68be8fd2260859698b827256581ea2508b2256b886234981012eccece1b088861d185766f681329ef91d63f04b933b387962df824267c872a0afadc248f8f4e1f19d6a56947c726087c52dfc2421b08ece282840ab7095c60af8b5b1bb8b475019ccd090ec82440a26a88a90fe4148aa21b0a28a3b3a7be8a38dbe3c0844207a844e1ae936613a85aa4d99f42b9b8242a779a691e5ebe21e54b3b990a86a26c47972ce99f21b0879663a94863b3adc256e82be1bb946a68794063d385760568cba1f4420767c86c22218f4e32e82051e5cece1b087962608b462d687261ba86eebd2955a102863e731842343d84212d6c98267c87461f1868219a8f4e49e93720b7a5992d1c98267c872a0af87c63d3adc248b47c72a98cba1e38e221f1a85e26a47973b387960afadc2568479750f99f2b7095a21bb946a687a642a1a8f4e15f87952ceebe23b38aa22ce8b4604c815a9ef8fd646dad8651f94766878b3d2d1cb466b39d5e4c4844e10c9d827409ce92d1cece1b0872a2d18c8ab6091b23f4a7be8a381ea2c888862d68ce23108ef23d94b5b7e284327c54b4b0ea92792d1cece0af8b3fb7095b52cec6c233a82f263984ca7e24b2f83bacb52c8caa6b274adf34998129cb4acf8c395592afd356090a3c22b34a0bb82a3a9247c63e78a96d1243d77eb04978123be3166eb48cb5d29bae5e048c310a86d9221e85a40247e718dabb11f3d65618d98051dbc02e62e474300b98b118ac02e561460742988e517acdca37145db890a66a6004567622a2965fd45237cc9fe63589fe1139dba22e49ea9137ced61ad44cf24f8aa23b39449127c02e4ed444700b956d10fd19e3be43db1f888e10e1ec1e824434f199863660041db3b581d90c0c4dec0d428f3b5ab05069ce3697740c315e8566181409f5e497be0a39619014cc86111404b0149f5a00a9a8a00b809e0129e8aa5fa036030a02e0ee8d5659340c30278052012aeba7a2404b02780527d6802a6a2802e0e1964e012a02e35a8c6e80a404b00a802e0149a8a7d68386499964a593926a027804a2d28c6e80a84a6255894a80d96425918c422e0a8c62188b1e1f3a37e1259aee23288867bd409f0149f5a00a9a8a00b9bd63a3809e80b83ba5938d5680d9cae4d7409f014804a2d28e8e67691d1014c05200aa0167139d4d014df5a00a9a8a00b804a014a02e027a02a35a87f2627986a06f883e234816e62087b2aac409f7d69bd62ec8e8e014a02e7d69a8a6f5836e0129132b7ba62a85588ee2439b3e1189e1e1008b468058ffa17785da3e69026230ae6600289729b9ae8d014dbd67d68bb26f5802a01290667a283d20f6805244ca15606f40537f69e1e0b78b820128c42)) (q (packedGroup 6 0x5cd98a113cca926cb43c708a80d1089c01603082265cd98b9089c0165cd80c2089a50656042272a4801608986f24dba3aa440a22a89aa2e636f8c4e28440d328e9c2d005c22613c80d262983c6005989e2a8957a5fea0ae4658fde07aa26abf1a85261f43c708984f200580d208998a613c83c66278e4e28f93ce4f18596444987e15584ce62345578d1aaa62988efd0f1d866094d89e5928bc60378a2e5fe86360858b1a2b083c6401900e9078fbe42b85ce09489e207a87fe1da9409034c0d215598069d38629155c0d215d84f1005ce4e3848a3a342a1f25ffa522155801515dca26b1b910289aa22a2a48e4e8a3a2e6b1281ea36f8a6687d40ff3b390fe440905289aaf2e3b7a2e63c084f63cf40d315d84f23938e1228e8ea9001cece2a48a262aca3aab3990fe44091061d6a22a89aa3828a3a2e63c081f207b8b320019f3e223813a220964e22a93d295ba6da0348992850400726d875e28993b659097f64ec821609580d2037985e44480e201080fe001457715da1f213c457713c857e155822694885763a98e4e2b185be4fc93ee595981ebf189b226d8b422998b527fca24e3d88c22b3e829620945bf155a5224a9857e3a985be2fc8c0a005efc626d875e1e6801660745bf9488ea63938ac626c89b62988a661d78b52893a6763d88c22209881e44480e220382a6248a10234e8b12010a0f604cace513cc226030965262e8ece628834e60082162898a924f993de92ba3aa07c81ee43f9102441a41e414a22a89aa3820ce85be1ad8ede9efa5ba3c0825617384f60418b320348e463af422708984f25cd820513cc22613c8c021ea465f19ba63ab94a68237b8e0e67c91fe1974c033848a3a0504887462817a01047ab22180ae0c180c2628822619b87a913cc4f2300957a629822619b86da30ec3066e7a30d300c4f203098a24f18c022fa93ce8d4a1ce08944f330e82261b6830619b843a13c4c3b089866e4db83d25cd87ab030888662e843a02b465f17aa67516ada5634e422716a822603098a2384822603098a2629a63a1a28a3a62786da0c187aa46791b24148fd2bcb865e8a347ab3b38aa2a148f0261f8c6a8d081ea8a38fc2414815e426422708985ab081868287c44afb8590fe440a11a89aa0aeaa488a9089c2261b6443b3b38a968ea90fe440905288aa26a8a3a7be96e8f0207a813236f9b11089c3061b080c22a5843a62e868a393a3aa9419102561a22a09c81eabf18e1228e84ae3ad89b226d8bea2999ff208983f110ecece2a583068ea90fe440905288aa26a360422745c8225030c02e030421328d8439030c21239b820603083471f19579030ce6e081821222180ae6298aa24f393c62b185aa1bc822a4db8e6603083465929c2e1998a366198bca1808dbe39c8fca31b45ab39b8206084888602b98a65fe883238d821616a9866823964a0c187aa3b38aa24168fca46a8d811eac21638d90ba8e0a36a5b495021738baa033833659d46f743f9106907905242ea3823b786b6103898d16ace6e0818212629888602b97fa23b81ea2e48dbe20c8ac61658a3661f89b2298a34662384ce41a843a2c686a257e443b03d8c963048bd659d421300b821239b820610e84f3941862910ec2122a58a228db910288a827207a8a228db91068e090ba43fa41e39b88865b182064fb93f22b1836a601822a4db8e660d1965670b910e28d98710dace3654082165b4863e03385ce2ea83360e596765954213b20911641fa43e0848e6e081888602b82c20da8a923b3842231aac82440a22a9ef81328a381ea8a28dbe0b090fe4148ab21f1954a1b894de443956e8cf843a55c957e2238882261997e9b6436bb2091068e090ba440a26a88a90fe414a41e2a48ab216d86f665a8ece8a2875a8a3a7be9b682d23b28dc237381ee07c810a263434739986f20c1866e852933698384fe140aa72c01a1ce6e1a8ee3c28a66ac48485084cab22a4ac8243f875a440a22a8a3827601690528a28dce3708ece1088a2214784f216a86f20b4af2e1ad81eebac8c3a041902e40c8f82448809a0848b7238c83461ea836a66690d916ac4f239b8a92b20910288a827604ca28e07a90fe4148ece1088c6a8a28dbe081888602b85aa08a936e1b88c6f3138c6e0ae4c4fa5fb0051b8c30619b8f9116ace6e081934e4d4ac82440a22a8a381ea2a4827689a90fe3b3842222180ae2ac85aa58986a2199910e5fc80aa5fda852223888222aa6da26199c916aca92b20910288a827604ca28e07a91068e090ba43f90523b3842231aa28a36f8a220c1aa3a12185aa18596363138a122ea86e2a3b962113ccab22a4ac8243f875a440a22a8a3827601691068e090ba414a41e8a28dce3708ece10882d2bcb86b613c8c3a041898f5b4950218f9dd2069475b1d6898e9b64a132a48c6e0ae89fe2849f123d84c6f2a09639313e22a09d81320c183fa1218bda08996d627f86e20ae4bdb2a0826212b8d42ac34bb300b98a523bc8ee8a34b939d0a5b9) (packedGroup 6 0x26c02e000820615880e23b38a920058a2602698be8eaace62b5adfa10890fe44181ea36f8c6a42e82ce60296d22ea8d9e3638932260897633d98fa65d98990b3c0168ea90fe4148c6a04c98be50093fa000997208a86e2596910e61d898628d8596b1594c20b38d9663e989a33d888e65d409b39b801615880e20818a264fd93fe00099723b38a922ac851e8eaace62b5adfa43f910204c805a07a81ee36f8a3a414a26abf18f026228c6a2cc8c7a04e8882a8ea6da2648dde45a8ae23dc8b7202683c6602834a09b83621be99950f1c22a395867226b83c61824563289adfa2a4ac6e440a26ab748b3243fa2a24148ece2ac851e1d682d39528ede5b882d238e8e3ebca42071b680e3038873215d86c20008016043820617a92b215842070af80e1043c6c25cd810d038c5761b08016038820617ae50654742072a4a586216a3aa53f90fe8a897365b88561038c5761b08a9217a8a268ea82062b581ea07b81f23b386c2440a26a3c08b3242c90fe42f8dbe00592de4ba92e64b887765d08dc21bd96ca1b9af6a10ba2ca5c7878a03889ba5c497021da807a24d47771b08002005824298e9c125b245eb00085761dd86c217a92b221696c117ac6c22a4866a1b9a936bda99568b2816607f80961ff8bba8b38a7e1b9a2ca655af6a24c8b3617aacd51ffd71a5bea3aa3448942bb9477709086861b0810f3848a3a98e8eae4a3810d1d3de6676d9e351d0db1a6c79ae517fd13a5348415093c5fe1d34053261b039013c24e8ea4003013800200580526299c226464053000804e1b096c664680164969929013c016000804e23a804e005800264786c25cb8eceb60919e414af31013c0020138051041c02e55e404f01380020418aa256d86c25c8a30e465a0d63f781ea645a22abf1acb663942a3543a0d65c941071b0804e0008ec649692b6543404f000804e014c02e41a86da10a82a2628802e4f093ca3b1851e8b791c247181ce88aa42289a90ba8e0a36a3708dce8a3a7be1ac84de3b7805207c81ee041898e3a8aeb10a8c2a2470a2dd0a8c02e88aa26a8a3805207aafc661f404f01380021b097221d086c25c88ec63849d6aaa782a263947436639915090c6861dd404f1b08002013925a5c98aa21b082be8b791c24719d5e89a90ba1c986e6b74891e5ae404f38486861b080160afa22617f9cea76c9d0e34f849a0629b89000c016013800209085db00b98c1090c04e000a5921d0404f000804e00599361b096c6090998e64b4243005800201399361a1885a5bf88a9013c002005804e09084af94195d9013c01612b80021b096c62b2804e64e8a96446910244182be88a90ba42aacb609c98fe07a85962c88aa6638910eb0b895a2efa49a5a5985a97c9d7275f861608a86e609a89fa20544af00086c25b180160908a963848a269b0acb609c870a63f4243000804f1b0925a5b14003176800212b8a26b1b90fe8a8804e5cd96e220e40031b085da12b804e2a4a5865cd80025718242207400301384ae17686c25cd80024ac9731000c04e1b9822a12b86c22a48a26b1b910289aadd20af82b644e800110bc2be10b45eb1b9815a65545db12b8a2695eac6d12bc01612b85da00b98b61b085e9176c01612b802e62d86c25ce824264c44af00b84ae5cd804d12bc01612b86c22899f3eb7eac6e440910689a90aa8e0aa925d097122b585962a993565c044af62f8a228eaa28a7cf8ad6441988a42aa3821658aa64d59875013c02e01384ae17687fe94588a91ffe51649686c22898e122b59f3e1c296b50a8d05e1c282a1176c6c200585da17ad73a3b38a26ab1adfa2b58cb263d45db1b080162a48a26282a3aa7cfadfa440971236fa22a1c28271152e58a55f44af005804e12b85ea22a44af152885a2a48a268ea9f3e44084ae5fd454b62d8a92289a3aa7cf910262284af88a9471013c04e0058a9217686c212b87fe152916222a481f9629511152c6c2a09881eaa4854a467481f96294fd1ffc5621eaa29647091ce89aa236aa4a0ae57147ab9629561158e58a54544af1b087aa28884ae158a2d257345631b08a2215884af5b284ae55a45633b38a92158a2d254747ab5d08a0a64c45db005804e1ea85da473a2364ac980282b95811ead8be602a2d2562465f0b09d5d013c0160138a9219788aa1ea86c22078a0a1ff481f28296c91ffd2523a296c11ead6266028e8a600465f19786c215d9c11197c6a21be9fea0d3933917ac85a62d45bf2f099a5013c04e15dca26b1b8ece093d1d643f404f005804e09386c25b292b25b0424f60292b2600404f005804e02b8682093443b07b86f5093c2be2899d3a9c7863e5d0404f1b0830610e82162898ece2a484f2b1b90fe44091068a8a26a8e0a2963c0825609398be4ff93f662d8c7e01381ee37086f510ec61610e45571a28e0e9c84227393868a089a63a303ac4a383a6823d38f5617a4227303865d005c02e0054207b7e96c5030c2e29d79189005c016bf88205005c0c20058226))) (q (q (packedGroup 6 0x470813788aa42289a80e33b18002038af2d043c68600081ea38485b1038e20eb7486b613a8dbe31a84064a640170af9d4e000c01600086c600b86ce02b83d60f1840a04380e2200987eb2d8fc241486ae13aa5aa3c68cb63278365038c10e00580021b1802e1b380ae0f583c662a8ed6aa7adc275aa42255e987e47080e26288e2e3d296da33d9cbe623410f00086c61b3802e02b8016102906a132824e61f859600080161b1802e1b380ae102906a132824e61f8aae04d8ee22b19f9a00580021b1802e04d813e0b08ee287386ce02b840a41a84ca093987e619810e62888322ef8aae82e8ac67bf9ed20a4a5a615f8f7e85889b904fc01600086c600b86ce02b840a41a84ca093987e165813d093ecb611590123f3413f00b80021b18016619813641a86ce02b840a0f583c604f957a8c3adc20838fde2918a5a88aa42209d988e38786ae04ca792105413f0008aae00b86c6005986604d8ee241a86ce02b840a2a6a1ce04398a282e8bbe736413700086c6005906a00b86ce02b925a62a410f0008aae3b886c6005802e381a67a094868a3c8a5123ab8caa27da24e16a401700b8015038ce06043401712e813600580021b186ce02b82a296287c604f928609380e26258a26788413f1e9813d0a8c2a255c44bb04d800233080162a586c61b380ae0b0a3aa440a22a09d81328c9a12a3f644172abac8e33387be82c413700580021b186ce02b81361e980e20a8cb2e8ea41370008aae00586c62a587a68ea90fe4409106846a22a09c8e1e16581ea6ad876a0a887c604d957d0a8e30e560413f56287c662f413704f956d043caae92e8ee684fa695026ca9604340170058a9600086c61b380ae026a3aa43f910242fa22ab2d827609c813207a80022aa8e1e26c89f687e86c61b380ae04da62696aad4a43d874104dc0ae622987633089821c39a568c9840a105989a2138942a95a96a12a9eb5005c0160938a9600086c61b380ae2aca3aa43f9102414a22ab2d827207a8e1e2aa9ab626c875e27d813612e93d662d98ae620910e1e49a5659398920a887a222a914a294aa9d12ec1362a580021b186ce093a3aa440a22a09c81ea02bacb62aa8e1e26c89f66ad876a44190fe42f905204f98866959896aa78a5668c413f256a38242a93569a941372a580021b186ce09380168ea910288a827207a80aeb2d8aaa38789b227d9ab61d7a1fa07b827604d813e442915e441a38242e90fe414a41e61d986e61a93a64e893aa61784ca1e49a5698c98623408d724a28c8231d963e0a897f2aa78eda26342a327f89fa1bc866e852ab2e13f8885005c24e00086c61b3801602b424f1e98001043e51e09c409b00086c61b380ae013ced60134017be9925a38b98ad000c24e0268bb20268016093992a3b586c25b18002b7095bd000c2be0268016093992a3b586c25b1aa9e90891c2000827a38b8e42648810e60f427b3b58f4a5b68cf612e9909093c02e005824e02698c20268016093827a57686c25b1840a2a594ce532800245badc28c3919624c8ec23f781ea88aa422b2d82761ab98fe04c84ea1658aa663889426448862b5fa9522e2ac9637e82a109ec24e0268016176a752005809a09386c25b1800210282be2a5acb609d98fe04c8982165827a07098e2644913a2509cd515dd052158ced6aa7424f00b809a09385622169805158c09a1b096c6158885a6639851158c09a1b096c61a1a1ee38aafa50b4c63679e42a327ea341093d7368ef809a1db86c25b18ed6102adc257486e60af8b45043c42a19c89ce1b6409b00b810e005809a09395c262a8ece1b0adc25cb424f043801602698aa043801602686c200098ca0af824e6498aa23b3972e52994aeaa7abe241498f24678aa696e8f021e28c6a10ba5b61c398421c984162ce424f00086862b2809a005810e1b0972e0af856263298423848a3a98ea226ad8824e5a141cf332815e2609071043c00207386da026810e00b98a238b8aa23b1a54a470a22a908a26a1378f021018c6a0a8964a0c189ee12142a328c86669048baa2f2ac6661941cf1b0810e02681ce0a881ce043809a3b1998e29241cf1b0810e026801657782d24b0972689081ce47091c636fa4228daaf2e13784ea15d96ba18faeda12581a515dc2be19a86e610bab2e8b288fd0b4c00202685620af8ec60b4456319a89cd0f1c02e4f3434b00b97f9090c2de2d2410f00b809a0008242043834a5cd97f90d2c02e02b8aa28a591c2471a22a908a26a8daa7be137add204c840631a84860c18715090c42a1b682422a8a6f23f0919e9efadd2113834909ec97670c410f1a1810d090c42a1b68aa202680020909736556a296470a22a908a26a137911eb74aac21108dbe568870a09e434b4c49f6d090cec60af82420b4ea9e420a422470a96e3d0982633d84b90b3c02e56240e355c87c6621409b00b80160b380e2026a50656242cf00b8a92038809a9618ece14792128ea8a2643f9102b7e90528a8a26a081edd22cc82d1) (packedGroup 6 0x980a59274e80d218f97e9099c2be001af6a34fa3aa761910288a82669e386465f84267099914233f8d025f1424b1b982be19e8745073e3aa441a3822898006073a74a092826f21697e1092e3aa441a382289a74a440a26a21697ee2b5a85296e81ea2e597b1073e3aa440a22a0018a9622aa592034e2c25da40bf331815e41b405f28e8e120738b7e6808aa617684ba2f4a981005c5aeb0985a5001c0be0928ee28ea91068e090ba43fa41e01780062218016000826e3878aaa78b80d20859bae38d863e5b4950207a8baa033871eb5285ae1a884ea9be83f9034c88602f824a00180160178e1ea8780023b89e2e1bd8aaa2898aca00b97f622a895603483021a889da07a871d09bc0be0928ee2289805e001888600580022b2802e4f893ea3878aaa3dd86f678b98ae6218956034826e0c0c30630d426f00b98021a89652210871d092c006005805e8ea91068e090ba43fa41e221802e092876e0da9805092e3aa440a26a0008a963b3ace604c8f0231a80fe052c6a20d340ff000ab45034c132461aebd02fc01601780021bea015017c0be973800602f80d28ea90fe8a88886331938608a80160008aca2a5802e577831e3878aaa1bd9c563b08a7a3baa88a0b68306b52805e186858215a8e6a1828b9a2de87fa4aba9fa3d040d300180be00b8a9600588860008e1e3c98cda03493fa4ed93e259893d5034caaa57780023878f263368cd231aa3aa442915e4e7822a2b2802e017a4fa27d80d262d98be61dad42b668cf6a908301034e3aa43fa2a22a5a2de4ab883902fc5b60018886005800214780fe03480be221801600b93f2042ce6608a86f2b32831e38540bf8ea910289aa22a43f905228988862a58eceb398ad696e81323c081ea36f8c6a39986f208a800267c8492122aa3a0c68bda4a986120ae80be03040d31478002005888600185b603480ff8ea910289a90fe8a88a2610a8a962ac80fe352814a3b3ace62b5a5ba0168f026758b322078eca220810a6848c99052c02e1db96e263040ff8ea910289aa22a43fa2a24148a2610a8a962ac802e03f8eceb398ad696e805a3c099d607b881e04288820528faa17d40ff62ca2de63040d301290b60679b85001c886005800603480fd07fe13a52440ff381a6ba000802e946a95628e89ae07a81fe1d780fe4fe980aa25a4ae185965a0c1887216587da36c9e2e2bba1a61e640ff8ea90fe8a8885a8b788a9034c006221a6ba2b2822a395a95630083662d48249001c0065cd88860058aca8ea91068e08a2600b8e1228e826ead880d260187ce595885a085825663080de5ff9871034ca3a3848d4a8ea910289a90fe289842a0008a962ac802e3b3ace61d68ad63c081eabf189b603497f64ec80fe0d09e89034cc6a04c8ab2223888220799d2261ac31001c01603480062218aca8ea910288a802e62c8a3a38480022a5802e09c81ea159868a0c185b1159d806595ab62134833a79240078ea910289a90fe4148a26221842a00580022a58eceb398ad63c081eabf185663938006257c4eabcb400700b8a262b581eabf18a3a8ea910289aa5ba36f8e6e14785a64a986161a28005159e2a22ac802e1598353675888220740d38ea90fe8a8801600b835262ca2de03498c10d4c22a2b2895d094c15e09440d319c9b4a395822a2b28352034495f39586728ea910289a8a2696e8ad636f81ea28e8c0240a89b616cafc64b5488700b801602b80027539f5a2219b3ea7c819655548877d68132113895e47b47fb596987644398bd165ce061a28ee63ba87da999831670a4367381a1aa395868a7c08aaaa558af630083661e38bea93585950d4c68a98384fe6d283521bc8e5608a9f022bd8c0238488860f481fe1fe49db00b96264b29801273ca6e60b49af3b886e10d3dfda0d39339140c5025974993000868658c431f0008aea0c78cbea2249377f59fd9212c84a96e491f79a88ff43e915123acece04f96dd212c5f6211cdbe07a84ea16946bb9ef8ece3c0813245345f79ef8ece3c085f61ae45fb8ea8a2638da8ea36f85f920ccdbe07a85b1209c66a6d286ee1f091a117ed10642e863e5b48baa17e481f2a8a6d9108ca9210843033528301205c66220c445711384551f6c002a4346ab0e786a9196c39e1f641a718f81a50d3c65a0d34387b938385200c002276471b00087191ffca3e49c473f000873d1f0c0021f047fb000a4751e2c0022124777000ae991c7c00269c4717000a9791c2ce4a3ed46f7000a47d1b8c00290245af00085ad169c00216945b300085b1168c002168459f000859d1b7c0021b746d300086d11b5c0021b546db2348c051b3cee647846c7000a15d1b0c00267645fb000a6fd176c0021fe45ab0009bb5165c002668457f000999d0ebc68a58a43970e583ad12eca065e344576aa931508bc6ea08b44172a385f90d9ca3a21142a34a49d9509dcece8ea910288a90fe4148a26000ace68a38ad204c81ea1c742533358491017d386017424f07aa1fa605413f)) (q (packedGroup 6 0x2b581ea2a9a28a36f89ba1e38ece1088c6ab398132b75803ab5f81ee3708dce2aca3aa43f8a961d691ae441a38242ea78e001859213a823209c910e3ec8046169952254c898218f91de25099c909cd52a553800216995025b486827d683ba6b242330b584ea16d84fa40c80aa47d952a54ca42a2509546341882d02ac66a169403b0098a2208c803a009800609d8342446910642e80aa55995e22d640ab00195ca2a986ea19a827228d80aa1dea33e25f81ea15c92ca920a8da53c427344691068e090aa440a22a00195ca2a5959a09c895a2efa49a2888abd09dc0262888aa600185960c0911aa1091ae09da289165c0020098a2239b800646ba28a2b58dbe07a859213a85a61a08c2d164d11a43f9052bcb403b0098a2208c80260018a9600e84f34ab95d900ecece2888aa6001803a0c0911aa10a24a46b82772b5910654a90aa8e0935500ecece2a98a962ac800200a99d6446842275390fe31a81b606a8605009c0061658276009803a405862d08ce6f6b85403b001859609d80265748ece8eaa78e43f953e4148002aa79c565454027393afe267c82229a7ab2a3698d1e3939a022b18aa613c802600ead5e08c80aa1f2902913ccda628e81863eb8e7909dc596164a5060018a9657495c63b391ae289a3aa282a78e56584f2440951654f895a36fa22a89a82761ae866a53b9e725584593941afe21648341165c59600185da17de50657545db165826f0018a9696295d2289a3aa9e384ba43f910254f905288aa26a19a826e1589515165c5da9418595176e58a001859216bc342216973655944b728ea23236f84b696e459700195da164ca262b58cb2b7e456b1dea33e1ff897e37a877d159ca2613c45174ab954512ee36e43fa6f246e956110bdb7a5b0441754891ba551433b0ce94f10dade0253d43678aa8c0a293434f0018fba5504343001a78e550433f18fa8950c0c006526429f1699052257426f0008a962128ad5092d45e3c4421f0b982da16842074d99f59034e79e15840a70008749027ce52984409b27e8e5a86d405382f8515002df5e286a911001e78e002802e001a3aa441a38242e910289a90fe02797820148ab202683861a6974a232a8ea5b481ea36f80a6034977634992862de884e08140d300ba3aaa3a8dbe440a22a43f8ab20349772b2d885202b892e081c02e5e186d6670881d034c02ea3a8dbe989898257886d65db89427f340a700b977e243a33e28d977226ca8522aa9785027c00a00b80068ea910289a805208887a65e1809e96e8dbe8738a3ab71409f00b977e8ea910289aa22a5e1a5ba8a3a85236f81eab6e9771002e78e001809a01486ee4cca60207c82bea32ae9e002809e2f9818a29a8a7e0ada34627f80a65f6907674940a78ea910642e80a65d997e6b0b9795029ca260299a1a3de40a77cf97a9027c00a02680060af80521bb81f24cca602289ae9e08180a602797da5e990763b39966bb140a798097e6ae09d25027ee9e28982060af86ee4cc809e029863e74940a703497a9027c0d25d4400b001805207ca3aa441a38202686ee4cc82be15e823600297da22a9326a3a9bae2b79a1d002c2be01486ee15e80068ea910642e809a4cca602ba7800a5d997e65f0ab82b0b894a74a897e5e5400b46ba3aa441a38242e910289a90fe1bb93320af8a962ac821e002a8eab0b863e3738dc24c193026598eca029400b0af86ee15e823644190aa4cc932e0278a0a68780ee5a9800a0c2a781087d1068e090aa440a22a5d8974e8a2a28e2a99355081d7c25ee9f3e5e741f31bb93320afa8caba7822267c946a990ab2aa199a0aa1a869e396817aa4e8f7a43baaa23a6829d034c59226f9f3d026c0066f080539e381f20018052034a3aa43fa2a2414809a3b5802e158a96e3d080ae5dd8cf622841f39e3805200180d28ea910289a90fe8a890522898a9600b92fa5e18ec608184f1014e78e001809a01482be05f80628ea91068e090ba440a26a43f90529078a262a5821e5fb976a5f193464cf8ece2b5a5babcb8f021ad8ede07a81ee07c8dbe13d8b32103898e5faadba6619d125ec421f8ea90fe8a88a2660a8d125f0a71e5d540539e382bea4d81661b9a2ca092a3aa440a26a43f90be289817e08d806208797ee5f19342b398ad696e842e04c81ea36f805226e979a1e4833e5ec421f8ea90fe8a8821e09b96e25f9426f3448ec63d0421f2a592ae5ef417f25d826e283821e05f426f062a2be74141cf22b8d3d034c02e034409b001809a00b81ce9e3977d073c02e96480d39e39789026c0060c08a268ea91068e0809a22aa74a09b409b00182be0c0a3aa441a382440a22a2898a96026a592034a74a98097eaacf9d39026e3aa440a22a02681cd0c0c2be001a936bda87ae05983020d0a78e5f843438ea90fe8a8a78e5b897d90c0cd3e8ea90fe42fa5929e397c6340894a1059d6e24197b225f87a25e64267390afb9073c2be09981ce22a80069e3826d073c0062a5a3aa073910288aa78e) (packedGroup 6 0xb4dcca0b49841104c05a0bd439b1c687490c6c71a1cd430388aa26a96e8dbe91285a50bdc71a753413f04fa295090eb9209042730169ad507ccaa223a41ef194ab8d037ccae82aa37eb81409b037868e19d8682011809a07b80620169a4e09c81f200f4273016861607d825228c92265569d3256f41ef8e48ff618580de1a38676011809a016868207b807e1bba8ca14282f609c925e60e42f703786761a086eea32850a011925e60f42730378a32185868e19d8682011809a01681ee01f86ee0889a4eb5e960107bc1f6693825228c922607b425360e8bce56e409b057809a2608cca094947a1cc891612242530268cca26080de0fb8d9d026c0de057809a1b28cda12483e2012409b03786821a382721cc872e0af84fa057ab562a98ac60888f623d996123988e5a0268252685ae8a0c3a23d09cc0de19d868e18582721dd863909cc0de1a386761a080468eb805a18581f62a9815e00f822236d8f623d989fa3988e5a33d917a43b8bfe335ac8e09c81d660f98d264682f664242736459de67ef9ade3589fc1095d83e093cbce56f41d73748b92180acce22a40df0e680de10e80de093831a018839a5a181d619a962e59f8e2e18582168a591c68da85c613d85ce470967a6698baea48a7d22c9851e3b5927e49d8ef633f8de2b17916a14b8ae21048c722158c3d093c0de0e6824e649807e19a92ee60e424f037839a0c6806201f866a185824e1e092ee22a424f037839a9f9831a0188616647984228c821623e917e907984273285cd037c39a0c6800609380de095ae8653b42570e6831a001824e037911a43fa11a8a881d619a825653da29653642572a5a566ad7424f1b2868602740df0e6831a018800609380de19a82729628e25037c6161a7842208580de21695d5037e0ae3f8a3820c08a268ac825607a80de87e98d90c0ca969629e728aca796637424f0c6839a01880061b28616093866a14483025f8a8b2573451314483029e39545144cbc22888aaa962ae1644190ba3a18dbe90e81eab4689b26ad8a368538c2a7169799093ca961a7851222a824e3a29569093ca96962910e09392c9144ca96b4a91629d395cd108c7aa615439b0c6a1e63b886e23c484210dec39a438431b016831a0de968600f800219a868658b967e8a591c2471a4228da84dea1381a50dec31a016837a64a85120af84fa19a868660f992239085bebf7991a8da91c609e4513016992a56f85121a18a41144c05a18597d2909983e19e9706648437b0c6805a1858aa2144800219a86860de875660ea7e628ca54a90491c22ea8bc22f2a26a22a980eb748c6ab19437b7328379144c31a13ec05a01f431b016851649e96824a0857e687800e05584fa000831a14444fb13e842115fcfb219a867a5859e9e59f4517145800218c45732f3983d145d6721a78222498a6761c9a9c20dc4513acc8c2513ec6ee49843737d6802a7a283720e29e1eb4ba02d13cd2a201f41d7075a1e601f80069e38d59075c6ca1a7809f28e8aaa380a9569468df22a28f2a3c98f7ab57808e82a8a72336a6e6075809d0c0ce2e2a5a5668f3830112dc00601f443b1a1807d108d6721a7437b23f9e890d7c92224987be874435b160ad490d4c35a0d4837a27a435b0d49a420dc9a510d4da6a0de9dd50d3c8ba1f743430d7835a2bf8022144433b5a194e658ba37a5a0426f001967d08cd7ca7a7991907bd55a38d95be56d9c3a568413b4008a32a1d983d016c13a01680260d0413b0098006016813a559829e574863e8eaa89643f910607aa41e15f81a61a0833904ec02601680060a78232574405b01680260a781ed016e6f6446402709b8ece94180260018a962ac834e288a28aa108422b208ad63738dc254b8c7a43f910288aa7be016813a220888e207899627489d6a1091fa47c8352535804610e952218f99cd10ee84259c85150d4c6668228bb69fa434f09ba5060a7827109be506009826e0d380022888ad6b20910288aa7be0168ab22a590fe1d6a28a3708dce3b384220d48006487843a554434f09bac8243f90528a28dbe2888ad607a895e02a426f000826e3b3a3aa43f90522299f5909bc006941829e1e2826e575429f09dafe2088ab2a0a7a5060d3429f09d802612d8ecebf8822299d8cf6393829e9a784f20018a969e3a3aaa35953265d90fd13cc00650e44b7bf8933228e84b636fa512185872618e44b796eadfa1f5919d09de50609d800616b95d90eec3827a24277405802609d83ba12d80062a58a269e384150eec0060008e121a1973698e802a7f68eae6b2a9c61ce9e8a0e0931109dc2760a7e78e001952e479953909dce121a18a268ea8ad643f81ea0a74273001a78e54f41ef001862d017c6ea4cc403b26080020579972ad59952332914639d805e0c18d9e6ac877aba840278ea90fe846a30e07ba3aa441a38242e90fe00e80260018ab20d0898209c956657895025b4959a1fc99ea477427300182332a5878a13c41ef8ea90fe846a30e0098a22)))) (q (q (q (packedGroup 6 0x27809a0288e4e08240b7018803d028c09e01f809e01a8062026946a08b827207b80b6028813a09440b707b95365d6904638d97cd028caa2b90857d027c06a018805901ac0b601a814e02d809a1dc806b02d809e1b2809a028a1e61c8806a645992650495b901ac122028806a090836a02d86ca0268722027922e48d8ed65b891c2908825638788710dac1229d88241095c306ad6871d090c06a0c180a2ad680b6b5893861b2809a1c8a1e602794a652b991e57098f218690d22be835664383761c487be387863214baa71048c0b61b2809a0288722879809e04882429d895b5090c09e02d86ca02680a21c8a1e604882429d894e5090cbc228c86669044123027809a647968613484f5028c0b602886ca026aa321ce82be1c140a3095806b02d806a879809e01f406b02d809e01a97ce01fae9e094406b027807e02d8aaa02786caba78ee201a8f2a5d6998254d409f02880b61b2809a0278722b7c8122941a5925714123b7c86ca026872287985f5027c0a29e380b60018a9602781220538a2612e414f0268e1e0878aaa1b2a966a558a3a334875ebb8412326b80060538122575414f26b809a387821e1b28ef6a5994621a341239d39855027c0061b2809e941953d028e3be02680b61b2a78e048a1e61c88242387821e65c8aaa44690fe414a506573924e02894f6ad68306153887292484ea0539dfa11f84061af8ec213640a32a592ca44380a1090ca9644690fe84692ae8c39545048c09a048836a8ef800694182410dac122095c9ae02d4123288a78e02d8aaa09580062a58416446a58a0489105095c0b62aaa78e1b2ae9e3b88f2a36f911a44190ba9418605090ca96573956a17e8369048eb3e5da97e2926996e28d979901ac6ca37c8aaa1478ac68798ee2379aad64aea8c23348122b579a16ba2864601a9a4634ba5c5075c15e2a9856902dc05a075871a02d41d702d800259c81d602d800202682420af86eea329332142805a18097d1090c1d602d800209541d702d800259c80b6000822202681d6393a866016820a54d975a25b9849082caa225ba5babba919e8468acd075c0b6000809a09083ba0af86eea32820a080805a075931a4c8a5b5075e8ca142842296d876608d948e4dea34618981d5108c2daaee92490eec0b6000809a0ee872a016857e2a8ae425d684d674e43bb02d80020168595090c0b6000822202683ba0af86ee44984220169c3e0909a1e155848214480760e3455709b962e7569615144cf1e3078b863db448302683aaae6ab36687800e055ab7e12144231bb82be02d8002026857a08d805a0909a1e6e68c2a108826e585aae607542430b68241108c4220e343bb02d800209c83ba1ca85110eec272026879502dc09a58c80b50b4c4d268e40e322a875659e40b701680e202d95be1d1809a1ce86ea60f8bcebf897d102dc05a0b480e202d876e0ee95a2570af5656d43bb693809a0ee41378c381363f743bb8c38fde89a813663ca85264740b701682d2038809a39383ba56895b6321a03202daa050eec09a038873a1ba8e4e01682d269383ba0ce8556a8184810eedf5ab90975a3b38373154a0450b4c0e20dc805abf887460388372016afe25cd8aa202682d21d68306043433b0269ad67f6802a7d6a9b20ee42d365c833a28eab620b48ec61828756556460b08386090b4c09a0b4460bb6fa28222a437303883721db40671de897e01943730dc815e038809a39382223d795926dfab5628e823e1c2a1ea3ae8cd6a5784890dcc0e21db860a00a8272a6c83711d6c75a1df478338492391d1d5be1d199291dfd196570476f09d807d1d6c1363f791c28a58acd1d1d41264646573b1a66a6fc8f41167c0f6b3a40e3195859e1d1805a026992256e99269bca30e2a88fc24678fde90880e11d1c59e195805a1d1809a01681f25708c3a016809a5a1af8e6474747aba95bd17ed5c217e9569167c656026859e016992256e8c3a645874659f459f182859d1d1c4d27d6473725caa3d167c6560168736167955a60f8aa23b3848231a8f029bc919d167c306026872e16795bd1cdc05a0268e1a6b5472f02685a7169a0ad1c7c4ea13f86bea9cabcd195c4fa195809a59c805a5d684d67f6465713e865659c805a094465713e96720169e9e195813b04e95bd1add9e27c7469f2aaabc91a3ccd245d461b0c186ca52ba0aaa228aea1864653879807d191e4d63ff46330c186ca77e847ea0b8cae433842518bc006610461f8f287d9182c09aab243b70ed9a99181e09654841ef07b97ce1879839095c05a09597d1180d83e2669921176d41e01f41230488639120cece0c180020269dfa12081321018f529ef8dbe3f085a2414ab4905cc30617681ea05c45db78f889a13a8dbe168459f23b88322e44173167817216c45af03399f905ccdbe13a8171169c5aa3f8459702685925d684d67fa45937a7825115fcaa256e95365568dd2bba452f16c81de1684517000872a4cc45136b0916513dc6667d0442301d83a9) (packedGroup 6 0x62802e08383c507cc23624c897207c420f0f7921507cc3c600b93ae28b800694e9215006d9f2577802e07c824200693ce485820e8b1822d090c02e67c9402006c06a018854208f806a2c38af29558cee006422f4fc898aa8a93b907cc02e67c95de51b93ae506921a50c80628b19429074c41e006c06a02a801a2bc810e1f480020cc414f01a86dd050edd62378966338410f0b2848a02a40d711ba60502ec48e77880a902dcee2b2e40af000929d02ac02e02b80b602e814e4b081f21c6972e08b807e09096c63b180d65438e12b6f96ba469892a07a84ea02a40d72a8814e07c807e08b972e04396ba8a580d647084ea0c0410f05381f201f822e02e80b600b80ae39586e608a860e38481d20438a3a84b83d205041d300b80ae1b9822e02d8e5608a81d1090c75e2d9917508bc14e07c80b600b843a02b414f00b80ae02d822e28e80ba1d782763808aaa05380021a1a4c2a598b6673e821e2818c4a8df414f00b80ae02d814e08bc00abf88f120a740bb02d802e02b80ba07ca9560a741f307c802e02bafe202d41f302d802e02b8e4e08896a259ca8665ae8bce54340bb02d8a3aa5580ba07c972e00f8e1226d89aa07a96c608b91a6543422f29a96c600b80ae8b38fc65ae41f302da95608b40bb02da95600b80ae016802e02b82be02da9565b18a3a5cb950e00f8e1278e89b502dc0b609080ba00f824207c80ba02d802e02b824e5a89726a1b96c502ec1f209080b600b80ae5c996a2094a1e65ae862613b80ba418849abb682e9094c24202d807d07cc24202d802e02b81f209486525ae425309080b600f81f209080b600b80ae093d6725ae41f307c802e02b80b609085b600f96a254386ee094a8ca1b7850a8bf41f309080b600b80ae07c950d090c0b600b80ae001800a090824e53f94fa1898256099a25a547426753e94fe00b80ae4a884ee0ba8726bb69fa2b8884967a49ed9095c02e02b800a00194fe6ba96c5093c24200b80ae00280b609395ee5a6424f2c5824300b80ae002824d02dc0b60909726093c0062a59516289842d090c0b609096ba18f824e094802e02b9c1200b80ae1a09d39094c02e0af80ad093c0b609096ba00b80ae543863e38d851e1699046c02424300b80ae090805a00189ae2c5885a5474243001911a43fa2a202d94fe08b89aeaa696c908bc02e01680ad02dc24200b80ae00280b6a4d950d02dc02e02b800a02d9726000a7625cb86ea08b9f5a1269edd090c02e02b800a090950e5c9866a1b980020af87c29dc9d21090c1665c9822f00b80ae0a2a0ca3f7972e88aa42289a86ea4a896c68a3af2e96e81ea13a8dbe02a40b700b80ae00284065c9802e02ba85a08b972e1ba80b508bc28e5b8420ba5b8207830828907cee9e01f417f38da3d505cc02e61f413f2aaabdd026c0064f1404f054886a40f400b026804e19a867619e800a04f820601a84c25b1400b013866a01aa1e6002814f001a78e6c0400b013866a19d8aaa01a908a2008009013c05a8798006053806205f82ae7d6804e05c417f05388021d2417394184ca573414f001806a016a1e617a8006016adf22a5806a87992ae545a58a5d0413f001961e53c95ee5a34137047a16d048e5fa260acae3678bfa9c340b7b91a1c9028cb56845409f97e9b41026cef6016406b028809a5cd809e01a806204d80a2026899256fa30e3f8a382083949e52580b6634983e04e81225a0413b28b87e5026c09e04d806a018809a507992a028929629095bd026c09e04d806a018992260f8e36028809a04e95be0af946a64a827a471a36a66981a6bf78baa0cdaaba5a0413b027806a018813660f99221cb80a104dc0a204e9736028809e04e941e4a58aa2026813e07c813656e413f02880022a895c2649a30e18e8fde199a22a89a86ba5a1413b01a80a204e8992000809e01881220ce413b2a8809e028809a04e946a053983a04f9925053c09a028813a07c809e026946a9f980a2000862e085863e3b38b9290b8dbe13a85a20c19cca247413b02780a2026800204e95ba60e8ece0dc9f5904ec00238681723ec4123026806a02880021d28306303aa0e376a9a502dc06a02689860d940a301a806202680a251a84f9028c06a01880a250784f9028c0a202780b654d975a5f5806a018a37a5f440a302780b65d695364c8931a01a80625f480a202696663b3a0ae3d3a0463f8a36a04881869944123027809a5f384d6069863a1259ced02dc09e01a806202680b604895be0af946a05f831a64a990a1b98d12415983d048c06a01884fa027806a01880b6507857102dc12201a809a51a809e02d412304e809e028806a02699f25078592303a652b948185028c09e176809e01a806204897d2585975a02897d63b1afde412a36a88d91c68c3826654d97b60af817d028c09e048975a5858636b9d809a0288da6a709caa1458639048c09e01a8062048983e0cb806a018809a51a824d048c09a04882be51a809e0268399048c12204ec09e01f4123)) (q (packedGroup 6 0x75c1d602a409f10a809d195cada02a403b00e80a90d3c34e02a406b01a80a9005c01602a41ff07f80a90c7c31e02a40ff03f80a9042c10a02a40bf02f80a9084c21202a465343180a9191d67602a464351e80a90ebc3ae02a463b67780a918dda9202a463310a9eb900cc42a00c462f10a9201186c42a7ea460f10a9c65182ed0202a460710aa9f1096c42a09643d70f580a9180c42ac0a45fb10aa1a117dd14602a45eb10aad69176c42a97e45b795480a9169c42ab91459765480a9164c42aa04457fb6b80a915ee3ae02a4573ad680a915ac42aabf456310a90f50ddc37602a436b0da80a9155ea1e02a454f10aa9dd150c42aa7b453f10a9a0514cc42a844451710aa3d1144c42a64f450b10a913913ec42aa0544f710aa8a513cc42a87644e310aa12d136c42a84a44d710aa121131c42a7fe42eb0ba80a9130ccae02a447711d80a911ec47a02a430b0c280a90ccc42a0cc445f11780a911bc46e02a446b11a80a9118c46202a445b11680a90c1c30602a432b10a83290c8c42a0c844bf33280a912ec42a33a44af10a8ced058c42a058449312480a9121c48602a449b33480a90c3c30e02a447f11f80a9123c42a1b7448b10a86d1055c15602a448333680a9037cee63c380dd114c22ab1543678a884e1057c15e02a423300b98b5011d06a0d9991a11488aa2a88ece0118282017991ea4daf6a00d8166640945a639405f11488aa011906a209906a0d9845222a82320179915011d06a0d9991a3b3806a2cf80a900dc0360114453114906a01a80aa0d9991a1b78ece1029d3e81182be56d445341a806a02a83666468ece102a04642095b61bb991d0d9d06a0d9806a02a845256da30e3f789ae9088562647445341a8366000ae9e647863a185906a01a80aa420872222a43670d9906a050845264796721bb88aa2f395b5114c3660508ed6720906a01a80aa1b98b3d0d9c4f241a40df33480dd0a7c4123ad426f49b809d00ac3e200a40e32e38c1d02bc20601a80ae038a8162daa9da3c140e301a80e22d8832a84b808a6ad40e30818f2502bc06a513a12e7939ab5029c15a0cf407f7519c8a1129cf1016cc5a0b940470119926570899201f40470a7871a011898201680a664889925f440a70af807e02b873e60e80a61d5826d016c06a02a95ba54d922e1a1836602b9f5a00a81aa067a9126f59a7639f4047016806a02a829e1c68046038872211495b63228cfe1329f521319f55038c06a02a84523b1afa2195405b01a80aa0388452016806a02a86161c6872249695b5038c06a02a80e2114d25a64640e301a80aa01f871a114805b0388c8e467a2a2195403700d8059006c01a1a741d700681d5037c01a03743670068365089c01a08940c300680c1042c01a04241030068101115c01a72944430068e9110ec01a37f442f0069b21108c01a2f741870068185107c01a1f844170068e79104c01a8df43db0068f4d0f5c01a32943c7006a8f90efc01ab1043bb006a4fd0e7c01a607439b0069a1d0ddc01aad94373006aa7d0dac01aa9c433f006a5b50cec01a985432f006a4d50c9c01a8bd431b006a4910c0c01a90542f7006a3510bcc01a46242eb006a0a90b9c01a2c740430068041051e24241381a5016c05a64a800612b405b01684120af814657040a71a080a50b2c01a0f642b3080808ec0b42af147827e8c89c790a7c51e01f428f00b957109ec2f201a802e0c9414f05386d509dc2021938072100827365182b259442677759f4214f9f91095c25609985261159c15099daae6bc4257652843611085266c242536bd82561498251095df266c984327b142536529c1d093c06a02a8cf21b7424301ca56108fccc602a41d3074802e26742377279d1e14c9d8908bce660b782e61bc822a184420f0ef942107cc3d6074c1f2074820701a8cf202a41f305381d301a84be02a414305097c9051c06abd280a9050c0069419539009ca66a3c401b050800607c800a00680261d7814607a9ab636f81d2a3a9209074c01a1d7814607a9ab638781f2050800a0098a2290095ee4bc4147051814200181f200280260cf9209051c1f2050800a0098a2201a80aa00682361d7a64e90081320519c7e4d84143009801a2aa81f24ae94ae00dce2e01aafa602a401b00b801a29781663828cf61d882361d9ad52577803600993f25009216081a0d1006c14200d80260068b0e2c08af233781d2306802e4eb93f24eea3f64f641d3006873608d41432a982361d78766050896a237414305080360f188c60e7816600b800608341432a982361d7864100dc036016806a02a8b0e2bc8cee955949e5118c920519b5900dc05a01a82361d78b0e1d88af22a981421908036338a72e0bd414308d875e1d98b0e2bc8aa60504027006822e52f81d2009948d08bc01a5238aaa00681d200280062a592ba4e49242531adda36a893233d90d5074c01a00b93e900dc1b2065839d006c1f201a80360068b0e2bc823e339a55607441f308d81f20e78166) (packedGroup 6 0xc28491034c0d20e9413712381a204d861617a800e000861a01384fa3c684d6a4a8251068c1a231a8136000861a01384fa2da84d609541c700198a1068c5ea0039aa204d800218684fa01381c611381a1071c61614c804d068db2a1499ab9060db0610d9b5905edacebf99d8104dc1363c6848d04dc48a17a800ebad80021869af61ccaff9016cb82016412f0f88631048c64a18980db00197f9034c51e1938271032c02e013806a02c8106380af3662940b39e3804d028c67e703408f17b834101dcaca114407301c823e19a407301c808e11d806a1b5804e3c6807501cc08e01c806a02885d61dda51a1b540a301a80b20238476028804d02ccf1a1b5408f023807211a800201a80b26f084b502cc2c273a9d0e0b0849672e85de197408f01c8002074806a1a6869228e866a3c6848212684c2a558412023a5ae3aa407301c814d02bc952619407311a8476013800201a8f1a71e827eadaa3222bf8e5e87a804e3c6827e71e81de09980020ac87ba0808a3601cabee10082760d896f1029ce6618440770839dea01d9fc5028e04e789854671a40831439c9d01dc5467104063352802e464894a61e404f000804e0938245013e506001824e000802e5494037001804e1b5802a01380020928035017c02e592403700a804e000822287380362ab801201783861a6806201d81fa34e8b8212284823574077000848a120815e3fb8d5d018c02a0138002088a1ce1a6838600480362ab805e2b2897e02880621228482057845a18d812e01d81b614882920368b9a13983fe2b040770b683a206e83c642740638d781a20ff838e2b0837a1ad404f00a804e004865201784ca7d6404f01380120189aa63108d3a2e68c5d018c01201d80620a9829a14e804a064810d01dc0123a38b9a7178049018c17a3508062065810d018c2da029810d013c02a25a8862a38818a6e1aba23a34037218896aa38802a2ab8ee291e826219d402b004802a00d896a0628862695a8e21ef835e34d812e3148aa619d403700a801234f402b00a8012002802e00198aa00d871a80d403733d8cfa697988d00ac2be00d80ae081802a1d240370a0800600d4013260801201384be05781be018804e17d803a85340630fa8d9d013c9820208cc2013acae3cd86f6176404f02082da2608cc2013801201d83ba032806206a80b203485da2db800220181222a0832e10e8be2520868219b86f9048c082034a57617640d32608082330801201d80b20b6804e0ee80ca06a8aae83788da00988660348f3298980020cc8ae62d58d4652040d30b6861a16183be2f8868252040b32ab84e20ca86c6009aa95020c01226082da02082be0e881c207180b2032c98200480760b681220aa84e204d9091020c00600b898200488c202080ca6299ce2001802e60b8b9a71781be04c98aa034a7bd04bc152098812d02cc0b2107412326081c20548121020c0120208152123aeb60314083260801206f854e3664077020807606f41230e88f69032c2da0048122054815a0e680cabad88c203140cb04880ca0b6815a0e68152345913e23093bd032c15a054801226082da2b28b62235813622d80ca34783da0bd86762a180220a48f69032c2da04d83ba2608182032837236640cb00489820b6867600880e6032a66e3da418326083d2366412326081221368aa615888e5048c98200481c20af88c206f807604381360f388c260b40132a98011010c02e00198a5004c122010801204d818219585f6057886685380026b6810d060c122010801204d89820ca8b5636741372d8832a12f404326081220b68182107817a010809217d88e2145800205e8679048c17a06089820b681ca048804202482c9048c1ca26081223648b5604d83ea004833205786420a6857e66e84b504dc18205e81ca0c183120b680420978aca04d8306000810e06582c5048c56a072818a05e818226082da07e812200083060c5831214f80420438582064868235182e60c082f620185061668db91a0cbe2ae7412326081ca6ac81ca26081fa048830e06282da3518d9e0f6ad2e0a6864115fc57e19ac06a1b5456b072887507ec17a0608c563148675072c66a28e817a12f825a330898207ea7fe15a807607241fb330817a06082da0c48042166868223481fa26e468305e800212f867b09691ed166c59a15b92a519ac17a12f825a2d88182260866a19d88b619e80760cc800247b467b060866a05e84be328913e2608cc219e867622d81c919ec17a12f8ca244f898233088d6072c1ca0af88c247b46772b2a89a0b68042107867519ac4be2d8898219e833200085a619a91ed19eca7a299808219dc0922374583160855a4a9466b23488d649b43972ca87ee0e5454b6ca9aba14d9b6110ad95e12b42330b081c1037ce4a394832e0ba8f31002c0de011800a22aa74e0378046001800a22a885a57340df00b8232011800615240ab03780a909bc42a09b413710a813517fc42a17f413f04f80a9006c01a02a412310a8121))) (q (q (packedGroup 6 0x1a280ef113804a11480ee03981dd03fcc6a32180fe057855d043c18a059820e0108ece093838e0c3821e430a42289a8aa2133ad823c0855e31a815eb0d810d083c05610c8ee20e3a1ce0838aaa1b884b20f3852a00b8056036824e07184ee2ef9fbd12ccee2136ac3d10ccee21b881d212c430f015843104ac12a03140c3015847e043830e00d8cdd003c0c200383290e3c02e0e3433b06186f219c833915fc0561be45730c18572028852e0da82ea072444734f83ed0e3c0560e3a6d611144fbbe181d213e405f00b805d0ace28e96e8846bcb405f01582b2537a506017456b01586a5132c0561a8439f0e386da0e7804a10dcd8601c439f1b685360e3419b031819a043404301580410e3c05610d407313280721fa81e10a0c0560e341870748a3a39382820618eb10a0c0564cc8a3a39381d20a08eaa0e78c0e1758691151c05615143275ff8d1e3458325157c0560018171154c05600bad41153c33619142e30b682e202e454b0ef82630e682620d844671588505000c0021194333000833104dc00204d45470009d510bdc0020bd4273000827114ec00280340ab00080a90a4c0020a4453700089c5037c0020374533000859502dc00202d413f000813d14ac002a30401b0008019149c002187434f000834d148c00227341ff00081fd147c00224d40bf00080bd145c0024e745130008651143c002154450700091ed0a8c0020a8424b0008249043c00204344fb000969d12cc00212c44e700085b5072c00207242470008245136c0029d642030008201135c0023ca44cb000a02112fc0023cc44970008f2d124c0027f4437f000837d123c0027e5448b00099d511fc00211f44870009e6911dc0027bc446b0009e41116c0027ba44570009ead114c00280b444b0009bd5098c44a08c406b0009fd9015c002098806a4ef8606015426301a85620008261031c002031444f0718bbe10dc006619443300b800662344270009d41107c00267640bb05380b9104c00280543ef000a0350f4c0027bd43cf00b80065de40bb000848205780b9012c00201243bf0008b4d0dec0020de43bb000982d0e9c0020158d324ef439b0009f590e5ca7a97443730009e890a9c0020a943630009e1d052c002052434784e8396861434300081aea5d81c908cc00280c41f7000840a1329eae1589f51079c53e08c409f0008aaa69189f21b0809e66241e3000a029053c0027d7412300093bd02cc0023c9408b0009d4d01fc00201f40730009a89013c056000c00207d804d000c07200084b602280b201c80026f081e601a869902cc04e079806a01c800212d9bc200b808a0718122714a322078408b01c800212d820e0534073079806a1b581e601a80b202280720dcae3902cc1e601a802e0d080b20d14343079802e01a80b2628424f0018045032cd8e0328009060cd6674340cb032a06e81a8d527e041270498181079c24e12241df0fb80f9016cd9e365863a01640cb81d9f8a3538d627e3408b0e680ca022a51a05340cb0b0804e032a51a0d08081032c2c2727836e28e804e0008362758a956230807203281e67608236224a1966b3408b0b08002163808a0779d1e0e9859203243a70139d8a14a9d3a19f86fd0e6c2c20538a3a01380023808aaaa558fae85382350e5c9fa9ac438f3758ead0dec562a0640570159f590dcce02053436326989a23eb82350d0c8c203243330cc936a6cc43334e693490cac426350a8350c8ce56a558a3ab78a14d0b5c036872802902bc95602b42ab393a559078c02e12d8006071a60e0d281229f541a30018b19060c1e210940a71bc80a5050c106255828d038c3d203840a708a80a504dc156068412f06c8141015de6601581820b59b5e72d9b3d015c44e10ca0327c5804e04da07a015808a69982a9015c44e80c8002176a05604da07a01384327c583320c88aee2d5ae5681a9fc214aa00204b83ca6a780567a842d779981826d68c326cf800201381361769b626d38b321d483420ca83322bb8b56b959b566ca8b760b5852a3689b362b883e2421891a67f432b013808a0ca434301380020c886020cada66152431300b98850c2c136186810d0c0d9f666f844a66440ab3c980aa3ca42f70b682e20df42cb1e7918d0b1cd6e3d142bf28f8eaaab383250acc00659242ab7f0853671d42a70a482450a7d0ca24242933168c420df42830748185015c4ca015427309c852e0779be206c4277157ab6909cc5b217081b1099c4da169a1c2bad42637d7806906cc02e06c977a00b81b2001a50654941b3098806a01381b218393be9ff91ed06cc06a0138b4e01a804e0df81ca06c811614442630139d4d040cba229e8d2625dad523628912040425f261a291095ca8ebd64253081829d02fc98202f424b8888201091e8860df40a32fa80a1015c0560e5413b0858139087c9466a5420f26b8249016c2e201640b72aa80b5082c7d2121420708781d1040c102115420347b847d07ec17608241cb3e7849100fc51e00f41a3) (packedGroup 6 0x5340330b88031052c17a158adc9014c05200a411b1318495045c38e154895205c411306b8001010c02e0108316941823103ec00e34983960be40c338080b208f854a030850606680b1030e7febe19a29027c1860c9825d021de760e3405b00b81f5008c1ca06a81ae008820275c8182760402307281aa021809e36b802203d8059008c086027837e072811606a82f636b80220f1805b6c5805d008c37e0728262055808606b802203e81de0168dfa14b409f07281ae365408707281ae36740730fd80c1000c1be01c800202188d21b68b5e28d803205880d6044811a027814a05b8a021ed880e07b9a460a6409f12e862e0cb809d05bc1be01c80021b68a360528c9605b85420ef414b06f807200089861b640030008049018c06205c893e047c02e090400301c81be052838e2618002152407301282f206f82be0478072152838e000c002a0a85410bcc04a26082bf06f82b7152a65604841bf06f804d0a6ca1612b41ef2998c460cb842906fc506012829a06f898607b838e152a13a05241bf06f853e366429b17e81be3618049091caae13184bd07bc8ba361897a14d838d069c5860d641770ec83b5052c43614d400320f800104bc4ca0c1829903ce33e0e340a700b8245023d0be24e8176b3c9a6e99788f5004c00e080802e03680f2023801204b81860318e3618984326e080426939ce5004c0f630480da004868a031814a41081a60cd80a60fe414b9088432084af32010408f00b820200180f2036809a068808e0a58149023c05e04b81860ad81ee13b8486023848d0a5cc0a5ff8e4e28f9cc20c98e0e0af8afa10b4013a0a80f63048ac626182120ff8402004811e2f582960d1401313d8012a0a40f3001820207c83da001820207c89862fd8a361e1883e20d80ea03c8a0e0cf819e0bc42bb0a683fd080c046093a50600b820d065f00600d89ca08a86f243c82baa3b8196080435319980c5000c0020e34057015844d052c056052434b01583cd02bc05602b41430158141068c05606840db01580d9034c056034428f015828d041c05604140370158035018c05601841730158171005c056005422701582250ccc0560d242cf01582cd0cac0561f1431701586290c4c0560e14303015849d0bbc05620542d70158ac10b0c0562c642b701586950abc05659242ab015920d0a9c0564f1429f01582c10a6c0561a6428b015988909ac05661f42470159575090c056623423301598a508bc0565de42230159579083c05655f41f70159549079c05654941c701598a906dc266117419b158823d047c11e32888d21068505047c04e047837e22f84f2365411f22f83a636540130048a8229f8a7629a811e3288d160998c65047c41a14188d2048401307d801204785da1b0a161047c01206681c5004c1f6066837a07d88ba06d819a00481e6b8083ea14181be04784c5079c056079850507ece1e02c41f7066804d06dc98206d41c710781f506dc1b6138819a01781c61b081f7858874d071c1b20bb836106dc4e2066874206685623cd419b23488ce1c3819a1318121066c8d222c88ce2a186c21768301063c472a5b409b0158099043c05600198a9031c02e03140ef05d81fa1fd888a2958fe6278829d031c056031810e03b81c608e9581031c05603b80c606697ae560412728d80f285940c701581260e3893203b894e287895a031883a015819a560ae1643fa11a06381660a2418f0158862b64abbe33daa3662f4127015819a560812620e80ee25580c60638961025c242025419b01581c5049c0ee0499bb2063c1660f74127015a58a62f410f015802e62540ef0158829031c0560c440c30ea805d022c04a02281b6078400f0038412112829a022400f003839a14384aa12883d20fb89de0dc40a70b683060c5855a16183e61028416029856211584761298469029cd92066919a1428331007c05619884b1003c052083822a08b86f20ce80c66f0801e003866e030401f0178e661bc822a02980ee0d4801e0ca820206481aa0ad40ef029805208b833a03baa6e2e3ae2e09140ef03b86f214e40a76f080ee014822e0ce80a6043aa6e0638b8e2d582e5043c05e0e39a76ae140a76d2855a02940ef0e3820e014822e0ce80c62ea8bca0179bc2003c22e19ba60e0ce800e15b851d003c22e08a86f219b850209a8e66b06a60e13f800e15283060f5837d031c05600b81c5030c502108405300b824e0308056031810e083804209382aa0f3805231a8c8a321855e0e68d5205781ca00d9bd2124862203640c709380c20aa805231a822209380c2031804a99d83e20a940c701580ee093405301583ce0838042093805203080ee015867e03684ee3b38aa29b286b1030c05e1348399014c05609381f608c83ce043820e010805203684ee03084066a986ae0ab905236f843d030c0c614883ba31080c22e6a1760e74053015822208a86f298382ba0148126ac2815e0b582010aac10e11482aa01581c66e1806a12cc63e0364453015824e)) (q (packedGroup 6 0x12915a42e9156907804e007800e00680c600c8d4a0f08022017404b013801e003804a33d8d020a1830d012c04e007800e00b809a012818a1ecaaa625c805628d81268388f5a110404b018804a45f90be013855e001811e8c289e6a238a9e214918242c9396907803200680c638d863e173804e007800e006802e0cd81a212880f635d8baa19182b9015c18a5b38a7e25caaa61ec802e026812610e405396f80b1012c01a03180522f0805e013801e012800d014c01a03196d200c401f00c801a0318e360138006352802e043a76a33f91c647290ba457801e014838e045805628aad9a3a08c6a09e806736f80b1014c02e0138032043801a03185be017804b352802303d8049007c032013802e043a76a47190ba00680c600790e6825401f00c804e00b810e9da91c642e801a0318e360e3801e8f6401b013800600c802e01a810e9da91c68da801abf782ad006c032013802e01a810e9da91c68da91c289a8cfe390801a0148066045802e04384b61a28e4238485a208584ea17483360fd83f22ea802231a82c5019c02e043800684ea95600b8042323803e0c1822d014c04e01a803200b810e390a76a470801a89a838e00b810e352805201980423b18c8e0bf815e0c3847e062886225a835d019c026120815e072401b42c802e04380060068066157401b3e9811e03d8c16352887a2a7893e96888521e7851a1daa0e6225813231a827a00681c901ac04e01a800e28f802e0268aca02d8072068ab6201b81d62a9877a01f82660a8406f010800601b811d01cc0b6010804e001806a047800e019806f133855d01ac00e28f8e4e00b809a06289721eca34679b8a6202586a9013c06a941804e352802e01c82d60b0806e6839e5901cc03201a821a01c802e09aa50e047804e0caa0ae0318fe23938fa68e0838e28ba74a956822d01bc07200b826a01a803282b806e3f7407300c806a013807a0109d7601c80c601e80422a8ad36b6e407382b8fe284690fe44690ba00b9cf6b0b822e0e3ac5e16a406b00c810601a80728ea9106a3a863e42e8dbe05f80f101cc06a04180320318072017802e085a4aea5c81eabf181e501ec026144407301c816601a81060a7a3aa9f6857a43f838e42f895a08780a625a842501cc29e031806a00ca7da041802e15e807a0e3994e44180828e08071020c3060d3878101ec15e07040736db81e501ac1060a38256440a26a050804e00c829e01a8a9601e805e780807101ecee2009802e09591068e09b6e07990ba44090b243f90be2a5830601e838e03d8082029885231884e605981ba11b86f5020c38e0db8fa6aa989726af80c61679cfe72496d204c8d62656889d01ec25644190bab0b807302d80c501be26a01ae852010404f00c804e0b38106bd0a769013c0329db802e94181c500cc02e036805a9418331006c03200982da0248b6e84e8aaa01381a68539c4a0f2801a13e8e0202da51a0378322be686ce01a87b60738ba501ac0260cb8069006c41e013802604b8b6e0b6801a013a13a28d8076b15829e1789d5d01ac2ea12f404f01aa13a013907a2db82da009806d01ac04e2dba13a0b6802601aa14e01bcbee006406b009830684e8a36017804e3438aaa0b680aa135851615580e23c78ee2002a6ae0189f7a7fd83827a5404f84e8a362db8aaa0b68032009806a006806e02c84d608f8a723b8804e0c1800a031805e2f09ffe05d9f81013e13a28da14e0ff804e875406f84e8b6e0b680260068aaa28d806a00c907a38783fe0d58b9e2e683128e2806e08fab1a002406f8e280c901ac02638080de3ad403301b806a00c9ff201c805e01e81aa02c8e0215a9c8501ec03201a81c901cc06e074806a00c9ff201e802603d80e61e69c2607f83420da8aee04f81aa3b88072002811652d407306c827208d8276020406f07e806b00c9ff2bfc8aaa208881201a807201b802608f80f6080805e03482de02e40d303d84ca3878a3600980a901be1fa28d86c2009823e19b85e601780ea08080d20c6806e0e440d319b805e08080bb0c0839225581f101ceff201a8e1e1b088120098aaa00c9ff2081871602e837686185f201c40bb387852501aeff22aa80327fc80ba380806a38080f615a40bb28d80ba03d828215a40bb009849a28d84c202e89b207a823e03d82020178fae031827e00b92ca08b406b03d80d201a40bb3808251013c702b5240330098032118847a08f84c284e8a3601e8b6e2aaa9760b69ff203d80ea41e824ab5281a60c68252080805e0318bc2013819e0d48b05013eaa60189d6500ce13a03d907a02c4027009803206a800100cc46600c804d01fca3609b40330488aaa0ad8152046402700c80263f6406f045aaa6018402700c814a009a65601f402700c80260528fda09886c22aa81b5009c14a0568032054802601b8245009c14a00c8aaa0df830a17684be044802501bc59201f4033052806e054825a01b814a0548002064803202e9a2a0f183a2151406f052800201b80d6) (packedGroup 5 0x6c0020808d0223c844600085460048aca23c800e28f801d000c01a008854600b82a6004843201086f2003822a3998ac628da186b15802a00085fe10280f6a6d881a116846a115838a017402b004833a0319e9e04281b1008c006151401b0088006006a5060b3401b0088a96006838ea5190fe42f8d12a958a56063402300b81c6011802e071802209a804e00a804214c8ec60128576467402300b81c600681da0e3401b00b8022010802608f82f600e801a013826a00c81062a7802608f80123b583663f08a36976a2c201d832e1bd81b1013c02614c802a011401b008804203080c600e8e2e6dd8006006802602f403b03080c6009802e04381c60b38a96288ae1643f910202380be0a2402300b802204381c608e82cd008cef60048ec6008803e06c804e3a780c624091c289a804a3bd8012008803e06c8e9e00b803a09a88523b18aa22ad80c6240848a202404f00b804700c8221008cec6344a2c616280228cf8dbe1594023157828d007c22a399b0068738a662a0ada1006c0320a3401700b800e04340130058022006802e004810d005c022001801a00b8aba3ce800a01180da026830e0858e4206280160108026030823e03182ee28c801e4718f468fc8cf6294a93e44d8baa0b2401f0068f3a002802608f8976062a36abf7805e04d801d005c02200b80460c3818a0068f3a0028b0a0368e4208580063bd803e3b1a66a1d581b247091c6017a26a42ea3828da804a0eb80c60bb814628ca0965b485c60cd8dbe2ea84ea191a5e2005404b2a8a8323c0855e31a802a098404700880060cc8d120068f3a0028e423d191c642e8046010802608f80c201480c5011c0220068f3a0028d123908f4647290ca011838e9a3855e00a854a14c4047008801a3ce800a3bd800600f81b23b18d123908f46471a36abf7805e470a26a011855ea0c8211011cc1225e877a8cf85ba20f8dbe16b80c500ccd1203b4023008801a00c8042006802e01280460a98332088a37a89ea0ae07181b23f882268e082ae0a5813a0e3404b010801a8ea91068e082029418a262a8802e01682aa9c79b6e0b381b2040822602780a6021805d00cc0c20804023031832a0088026031801a00b805a083810608f8066a3a40230108aa2031801a080832a7a7805a0418a26085a38618f81b238da3aaa3a81ea43f910636fa41e42ea3825b495022ea80ce000801613aa152172854e017401f15f8659006c022013801e003801a03195e200c4023))))) (q (packedGroup 4 0xa1838e007824e33fa2de02b91ca457801a0b480c60178e0619c8571007c18a2c28b7a0c7886e0b9400b00480160018002047818a12d9386009802e026801e0028b0a346831e0b9401f0018012000811e00b810e33d982a472915e0058026182826a08a8d4a12d801a0318e5679b838e02b82d201783060a480a234d401b12d802e0018026182826a026822a07e8c6a0dda8ba0e380aeb66401700b8002001811e00480422a8801a0938016031801e0438cfe83491c2908a26a323a8520fb84deb74855e00d840631a815e082401f08a800d005c0120008006047822a005834a00f800f00386f205a4017006800600582d60e64017001801a09380422a880020478fa6005925a8b780fe270401b0108002001811e00480fa00f81b20068672007a22a908a26a0ac401f0018002047801203e802e04391c260a8cf6062812a2de401b000800604789760008006047801203e80c6010802e0438ec62ae8d4a2a8a242470a42289aaa9e96eadd21378ede078848a4288b32103887e2178df5000c002080801a2528089006c0020808d0223c84460068022010a5ce004401b00680c600b801d008c01a031802e000820234088f200484ce111826a065801f0ca8221) (packedGroup 1 0x546001801208a8002047800e00b810e00580260268002001811e004860a09a84b64e1800a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10704 : Store4 := (N (N (N (N (L 4650039322884967428 15195228749 17477865603116 4650039322884967428) (L 14105727525 64123 17488603052096 14105727525) (L 14970421 213327 49374258 14970421) (L 6165082517612825622 12531118139422 6165082517612825622 6165082517612825622)) (N (L 19157513 62772454 24179146804 19157513) (L 14642600491 34021169340 15965226028040 14642600491) (L 17067308312744 218023 17067308312744 17067308312744) (L 48671 20480030 48671 48671)) (N (L 28183 65399539 17341499891764 28183) (L 17064489 217369 12941312149524 17064489) (L 83919408 217471 83919408 83919408) (L 64342725 34124390430 64342725 64342725)) (N (L 24338846373 65400503 29397056 24338846373) (L 32931932821 213303 49368102 32931932821) (L 11688645605233732 33337176142 11688645605233732 11688645605233732) (L 33481412265 17339889254440 33481412265 33481412265))) (N (N (L 83589 34019330733 23114849324 83589) (L 14105727497 66451179 17488603052108 14105727497) (L 17068597 221519 97468 17068597) (L 62041 17066620905502 62041 62041)) (N (L 20725263 15195757105 17341499867188 20725263) (L 6588484109 26267916754014 48263176 6588484109) (L 82375722 214393 82375722 82375722) (L 117443 34124365854 117443 117443)) (N (L 19253279337480 65399525 24447582262 19253279337480) (L 15183667753 212253 8174203796737060 15183667753) (L 102083 33337176094 102083 102083) (L 64869095 6415398032922664 64869095 64869095)) (N (L 12529537205382 13237654830239800 33317492800 12529537205382) (L 32930876053 211265 8389846321647658 32930876053) (L 11759152057324558 11842310131742 11759152057324558 11759152057324558) (L 33347194024 8738116900775980 33347194024 33347194024))) (N (N (L 99979 33885112492 17477865627692 99979) (L 31186834086 13378667733375068 31724722259 31186834086) (L 17068585 218459 60914792 17068585) (L 12182189159523402 24446528542 12182189159523402 12182189159523402)) (N (L 76309 12955629021876272 24188590132 76309) (L 25278370980 34291182782 25277518860 25278370980) (L 66157228 211325 66157228 66157228) (L 8530729332999330 34124369950 8530729332999330 8530729332999330)) (N (L 74496012 8883537143515316 17479207780406 74496012) (L 16654588274338 220445 43016228 16654588274338) (L 30653383812 17341499861027 30653383812 30653383812) (L 62770855 8948672842192936 62770855 62770855)) (N (L 6587436581 33484559033 33317493824 6587436581) (L 25684176535 222127 31188373552 25684176535) (L 100500 23102248990 100500 100500) (L 65919723 8738254339730476 65919723 65919723))) (N (N (L 51718789 33350255 8738255413472308 51718789) (L 31451858058 26130208839772 22024308744 31451858058) (L 33468804789 207203 33468804789 33468804789) (L 47693 17341768297502 47693 47693)) (N (L 47524485 17212950832818 24188591156 47524485) (L 12867087 222127 49307662 12867087) (L 130239 221565 130239 130239) (L 61196965 34124371998 61196965 61196965)) (N (L 84643 33353271 17066889371702 84643) (L 15717386773 217375 16792828307492 15717386773) (L 5912387942937561096 51158080 5912387942937561096 5912387942937561096) (L 16270021193 22568534056 16270021193 16270021193)) (N (L 14105727527 33484820664 33855430720 14105727527) (L 33201942183 211277 60870704 33201942183) (L 42567 23114831902 42567 42567) (L 62772939 23105929260 62772939 62772939)))) (N (N (N (L 69253 16806894157 23114846252 69253) (L 7661177353 65147 33855413324 7661177353) (L 17068599 215375 15968199823416 17068599) (L 64588950 24175994910 64588950 64588950)) (N (L 3938827 66707178 24179671092 3938827) (L 6051088909 130687 31165800456 6051088909) (L 33334586548 219505 33334586548 33334586548) (L 6381115388755739682 29392926 6381115388755739682 6381115388755739682)) (N (L 14433815 34022484709 17478939369524 14433815) (L 29647401 218393 12943191204884 29647401) (L 42966741040 219519 42966741040 42966741040) (L 64342693 17350626701342 64342693 64342693)) (N (L 8034429471640226 66973415 33317490752 8034429471640226) (L 25414683285 210235 25277521962 25414683285) (L 11688645605233676 33874049102 11688645605233676 11688645605233676) (L 33481411241 17477328732200 33481411241 33481411241))) (N (N (L 99973 33885115620 17477865610284 99973) (L 31321313957 66975475 17350626701424 31321313957) (L 16257413685 214359 60913768 16257413685) (L 63069 17341499861022 63069 63069)) (N (L 40708755 15195755057 17478939344948 40708755) (L 14642600485 13449173917031518 96264 14642600485) (L 34006723245 215971 34006723245 34006723245) (L 120551 19959838 120551 120551)) (N (L 19253279336456 65399477 24448106550 19253279336456) (L 91699 215325 12942121653284 91699) (L 104131 11842341328936 104131 104131) (L 61198023 11842315376680 61198023 61198023)) (N (L 15829951401634 13237654830231608 33855412288 15829951401634) (L 93751 213313 48263216 93751) (L 11759152057322510 22565376030 11759152057322510 11759152057322510) (L 33347193000 8949223134881836 33347193000 33347193000))) (N (N (L 83603 122479 8953896059334700 83603) (L 31186834084 26130210416748 96339 31186834084) (L 31752761 221531 32005741676 31752761) (L 128667 24447577118 128667 128667)) (N (L 10771 12955629021876272 17066620917812 10771) (L 31724755626 34290130110 49307660 31724755626) (L 33872505004 212349 33872505004 33872505004) (L 62247653 29399070 62247653 62247653)) (N (L 38410927638 126583 24457023542 38410927638) (L 7126927893 210207 12943195399204 7126927893) (L 20746823 17341499868724 20746823 20746823) (L 64868007 12392071194664 64868007 64868007)) (N (L 5513169417 33484826856 33855413312 5513169417) (L 24878337687 214345 31725246512 24878337687) (L 125076 23104346142 125076 125076) (L 62248651 8949360573836332 62248651 62248651))) (N (N (L 51726981 29679183 8878992902876212 51726981) (L 88621 34022746348 15964957591560 88621) (L 33468804777 211313 33468804777 33468804777) (L 64093 17479207775262 64093 64093)) (N (L 24198325380 125557 17066620918836 24198325380) (L 29123115 211225 96270 29123115) (L 42966741040 210303 42966741040 42966741040) (L 64346853 29400094 64346853 64346853)) (N (L 85667 65400563 17341768327222 85667) (L 10844765592773652 218399 49367076 10844765592773652) (L 11547632701049864 51175488 11547632701049864 11547632701049864) (L 16270021161 22569058344 16270021161 16270021161)) (N (L 14103629321 33484296376 34124390464 14103629321) (L 8668436843023510 212301 62446640 8668436843023510) (L 60999 17065547159582 60999 60999) (L 62772907 23114842156 62772907 62772907)))) (N (N (N (L 71301 15195216429 17477865607212 71301) (L 14103628297 66976507 33317511244 14103628297) (L 14970409 216399 49377336 14970409) (L 31765065 24178092062 31765065 31765065)) (N (L 20208141 66707174 24188583988 20208141) (L 14641550885 26267917806686 24584 14641550885) (L 33334585512 211321 33334585512 33334585512) (L 118501 33317486622 118501 118501)) (N (L 19248975456264 66450165 8954172010985524 19248975456264) (L 29655601 220441 16792824113172 29655601) (L 42966741040 221567 42966741040 42966741040) (L 60132005 17488066179102 60132005 60132005)) (N (L 8034428933981316 66973367 33855410240 8034428933981316) (L 32932981413 212283 16243074062378 32932981413) (L 11759152057324614 34142485582 11759152057324614 11759152057324614) (L 33347194084 12392608065580 33347194084 33347194084))) (N (N (L 75399 31871060140 17065547194412 75399) (L 24740449444 66975467 17488603052144 24740449444) (L 14969385 210267 61962348 14969385) (L 63059 17478939338782 63059 63059)) (N (L 47000211 15195230769 24188588084 47000211) (L 14642600461 34291441343 61921288 14642600461) (L 49637548 217465 49637548 49637548) (L 118467 29397022 118467 118467)) (N (L 40707210 66448101 24457019446 40707210) (L 14445107 217373 25275949092 14445107) (L 100933 13423427475496 100933 100933) (L 61197991 11842327959592 61197991 61197991)) (N (L 15828072088710 13237654827085880 34124372032 15828072088710) (L 10915271776429078 215361 31724722224 10915271776429078) (L 58963 17477328719902 58963 58963) (L 29152811 12530047020076 29152811 29152811))) (N (N (L 99987 15195754063 12531120761908 99987) (L 23083 26130210416732 60870739 23083) (L 31748649 207763 31748649 31748649) (L 65639578 24448101406 65639578 65639578)) (N (L 10757 25303962931248 17341499873332 10757) (L 16243074880676 206083 31724722188 16243074880676) (L 97974 213919 97974 97974) (L 64344805 33317492766 64344805 64344805)) (N (L 38410927630 33354359 24457025590 38410927630) (L 15717393957 213279 24739082276 15717393957) (L 30922343558 26220207158 30922343558 30922343558) (L 60657319 12392083777576 60657319 60657319)) (N (L 14103629349 33484826808 34124373056 14103629349) (L 33200369319 216393 31993682992 33200369319) (L 61017 23105394718 61017 61017) (L 62248619 23104356396 62248619 62248619))) (N (N (L 43855495 33349199 8949361647578164 43855495) (L 6588487205 34022746300 43010056 6588487205) (L 33468803753 215409 33468803753 33468803753) (L 48719 18907166 48719 48719)) (N (L 77335 16808995381 17341499874356 77335) (L 11292175 213273 16386402865166 11292175) (L 42966741040 211867 42966741040 42966741040) (L 62245573 33317511198 62245573 62245573)) (N (L 87715 66974455 17479207804982 87715) (L 25415740053 220447 25276473382 25415740053) (L 20748875 33337176128 20748875 20748875) (L 15194165801 22577971240 15194165801 15194165801)) (N (L 7663276581 128635 17350626701376 7663276581) (L 94777 216397 8175442626375730 94777) (L 36375 17340426115102 36375 36375) (L 65918635 17065547169836 65918635 65918635)))) (N (N (N (L 75397 34019333805 17477865609260 75397) (L 7663276553 66451187 17488066179148 7663276553) (L 31748663 218447 31186800696 31748663) (L 45641 24188577822 45641 45641)) (N (L 10611334663 15195757161 17066620911668 10611334663) (L 14641550861 26267917802590 15967641956360 14641550861) (L 82375730 213369 82375730 82375730) (L 120549 33855406110 120549 120549)) (N (L 19253279337492 34022484661 24446533686 19253279337492) (L 15183667757 211229 11429457447972 15183667757) (L 101059 51158046 101059 101059) (L 62771943 17488603052062 62771943 62771943)) (N (L 8034429470852228 127609 29399104 8034429470852228) (L 32932981397 219451 49370154 32932981397) (L 11758050531118094 17350645315704 11758050531118094 11758050531118094) (L 31333140648 12392620648492 31333140648 31333140648))) (N (N (L 75403 33885115564 17340426149932 75403) (L 31182900388 129661 49325582 31182900388) (L 31748661 212315 62486638 31748661) (L 63051 24444431390 63051 63051)) (N (L 12252775786643 25303962933352 17341499871284 12252775786643) (L 14641547789 34291182830 25275942924 14641547789) (L 66157236 219513 66157236 66157236) (L 120515 33855410206 120515 120515)) (N (L 74496020 66448053 17066889347126 74496020) (L 12531150963858 218397 15964957597732 12531150963858) (L 13576213061 26219682868 13576213061 13576213061) (L 62770887 8737566608087080 62770887 62770887)) (N (L 15829951136902 13237654558650424 29400128 15829951136902) (L 25684176551 217409 96304 25684176551) (L 125124 12530044393502 125124 125124) (L 62773995 12530049117228 62773995 62773995))) (N (N (L 43330181 17075330639 12531133344820 43330181) (L 31452124834 26130210412636 11429454825480 31452124834) (L 24878344873 220075 24878344873 24878344873) (L 32815693 24457014302 32815693 32815693)) (N (L 27157 64349875 17478939351092 27157) (L 31724755620 220075 96268 31724755620) (L 66682550 219517 66682550 66682550) (L 61196997 33855412254 61196997 61196997)) (N (L 19666394950670 31780407 17479207786550 19666394950670) (L 15717393941 215327 16243072489508 15717393941) (L 11547632701049924 51155008 11547632701049924 11547632701049924) (L 119401 22567485480 119401 119401)) (N (L 6587436553 17144231350456 33317511232 6587436553) (L 25683644055 221513 16386402865200 25683644055) (L 45591 23105919006 45591 45591) (L 65920747 23105404972 65920747 65920747))) (N (N (L 52252295 34154075366 24178098228 52252295) (L 6588487181 34022742204 22292745224 6588487181) (L 24878082216 216433 24878082216 24878082216) (L 65119 19955742 65119 65119)) (N (L 15895 34022484723 17066620936244 15895) (L 29117967 214297 61921294 29117967) (L 83919416 213375 83919416 83919416) (L 62245541 33855430686 62245541 62245541)) (N (L 91811 65400551 19959872 91811) (L 32932983477 212277 15965226033190 32932983477) (L 31460263050 34134096960 31460263050 31460263050) (L 16267907625 17065010298920 16267907625 16267907625)) (N (L 6587435529 33356411 17488066179136 6587435529) (L 8739122741 210255 16792831977522 8739122741) (L 60951 17477865592862 60951 60951) (L 121453 17340426125356 121453 121453)))))
set_option maxRecDepth 524288 in
private def p10704 : Prog := (q (q (packedGroup 6 0x18806e12082e5160c42e0b2420b1fa819e010820a1ff85821fd448312587c90fbc4820fb43ab0d083a9128c3361e840ef0cd858902ec0ba12840e303b80e102ac34202a42cf0ce82cd02bc34202b454f0cf854d155c33e15542d70ce82d50b2c33a0b242d30ce82d1164c62e164459f18b859d17ac64217e43031958301179c656194455319a8551171c66a17d45bf19a85bd161c67a16145a719e85c50d1c6320d143231898321164c6220c845871868321154c61e0c84303185830112bc4aa2b440df0cf855102fc4ae28b405b02f8059033c0b203340cb02c80c9031c0b203140b702d80dd035c0b603540d302d80d10afc2960af42a30a382a10aac2920aa413302e813104bc0ba04b41a302f81a1129c4a602345831fb834e1018959131c4c6298408b0ef8089129c0821f642b30cd8a89024c336027408b010831208a808a0bf82f60248582161864218b85ea19782b213784870a684760b744631018a190bbc64a09ec67a1698a31088c07e1b4408b0c4822a0ef822213682fa196865e190862e17a85860ac808a0a6826301882e1088c31208a80420ef809229284d9064c27a14282ee12e855e109820a0678222179819209d85de190863e1188262106c48614f83de106446313985360eb83fe11942ef082819e088827a0bb81920a28ada177864218f85da19586521bd819e064822214283b60c484da13784a611d855e10984620ff85350bbc19e0828222179427b067820a088820a06782ee09e88220648276174867a16985921f5848e1f98a321bf4593175866a16487a20cc880d09ec33e141827a179c6f21e788050bbc2220bb8826208857f06483b60c4828a1768656194857e13684de0bf8476023851301882e50bbc22214182ee206819209d8a3e17682fe0ba86562bc857e1f4808e0188acd09ec19209e85d219e867629d450f144850e0d845e319585e5168c5e2168479f0c3804201f8092152ca4229b42ef0cf85062b2421b19e833e152420b0bb820a14284ba157848a14d84e60d98935082c19e1fa82ee200820a0cc87ed082c04208287da12387ca1e8821a01b85962958089082c30e08280821e7857619e867628a4a6b1418a4d123c4c2123823213a45cb12c8afa2bd8a6a1724afb1418a810bbc19e1fe82ee1b8464f0cf850612a84da19386492bdc5062a44af301b8ae60a24aef2bb82752b1c3422b14aef027862b29785d50bbc3120bb858219085ea0c48aee1fa87f201082b70a982b515ac4ba13a4003000862a15a45ff01f808d0bbc07e08a879d025c67a17f408b02582ee0224aef0ed87f52bac3160274ae70238a561764ae3190863d2b7c3b6136479f02480421fa479712282e51b4c50212a80a5067c796067879e1b486670898ad914ac4d614a86652b6c07e294c27e2948a6d2b5c33601b87a22a7808d2b4c506029c33e0294a7f0cf85060898ac928fc33e29f464f19e854b19d854914ac66a193447b140847a14a40a728f80a52abc4ca2ab4acf12782e52b2c4aa29f4ac70298a520a14ac3164866a175827d2afc38e0a04abb089827d170c66a164809d076c1da09385c22adc66a1724ab31a0860b19086092abc50a1584aab12785391e6c3421e64a930cf85492a0c19a0934a7b0c283b21364a4f0cf8a7528ac5062a047a301b809d1e6c4fe2938a291e4c33e10c818a0a085d219e85a619d80a60bf855116ec5e216e417705d8281067c79606787a21e6879208186951e6ca921e684c213a4a57195857d293ca3a2a0479b1e581fa06787a20cf86d201f8a56029469b19a866614b4697141856729e8a810e3ca4e19d419f1e5879a1a686962a484ba13984ea0e3826a062823209689dd016c05a067438f158856614685160e382de0db83612a9c206020808e2a8c09e2a7ca5e15e43ab01f83aa0294a9b01f8a6d2a5c5a619e85d20a04a030668a012a4c796098879a2a3c18a2774a8b1408529299c3362994a8719e86752a0c33e12c854929fc54a29ec67619e85d209f4a7710c854d29cc66a1994a6f0d080a5098c262123825929ac66a19f4a670cf84fe162866619a85aa19f80a60bf8549298c38e15743ef12483ee0d845b718b85b5297c66a1644a5b28c8a5709f8a531698a4f19e85d1162c4fe14a43ab02785a619e858d0e9c4ba12584e9090c2260c4809107ac3aa0e9830500fc0b609081ea0c183aa00f424302d80d609084be1624a4b197862e16144a30fa812d036c382128403f00f80d9162c3aa0c1457302485721624a4700f830524dc38e0f3442302c80360e280c90f9c3e20f98329107c28e00d838a0a8434f107834e108470b19e85a5183c36e0f2456f0de853510fc0ae0c085ae19586150f5c70a1c483b21c343d30f5834a0f440e303c80e224d43f310f83ef0fc83ee0ca444b15b860d111c44a0d58445290c5a619e857528fc54a28ec5b618b868528dc36a0f24a330d08a29104c40e104836128bc31208384d520cc83222782022134833084820620c4a2b02180a5) (q (packedGroup 6 0x10f836214383e502bc0ae0be82d51f5c49e1fa417b26e897205e89c51dcc4e603180e10a5c02200a809a0a5472f01f8ad5076c2ea07645370cc87ed0f9c3e614d469b2aa81ba2b3464b1dc831219286e21a689111b8c1561758ab91a6c06201b8ace21b468705585d5195c796122838214d803219442ef19580620bb806e2b3882d195c72e01f8a6e16a8a5e22a85670cc809d0bbc8b6195889a1cb807e0bb88ba12e88a60c3838620b82122b5438712582de0e185f90bbc3360bb83aa084856620b465722c889a199872d188c226282456701884960b943cf0e583cd0a1ca560a143870db84e500bc38600b45572938a3a29b444f27889ea11389e514ec43210e88110bbc4fe28f82fe294412f04b82ee157403f07f8a5900ec03e00e42f70258a8609982f615543930cd87ed093c502093431b07f827d047c3420a980520c6811d06bc4fe06b40df08980dd0d9c6221e841e7062828106cc53a13d84ea0e4850d06bc20615941ab0d984f500fc1e600f41a7069898226c81ae26941a7069898606a8989069c1b206989fd11bc2061a1445b101833613f85821a68601115c4561168a250acc056026421b11b81a105ac14605a819d00bc1d200b41030408655057c4fe1b882820bf8219055c3362978a7202485b62a24153163866202485b60ac410305581020548969055c15e0558965195c9ae1f5810107ac1ea19543fb142853904bc3fa04b47ef01b83a91fac50a14d443f015807505dc54e05d82510c6c31a10f47e7084827d19dc2122b64083020867512cc08612c421b08685d11f6c4fe07f85650dfc1660df81611f5c15a257452f13f852d12cc4b2029447b11e8841189c07e189452701f86e10c0c07e1494027004802601d42cb160842e0ae82a618182ca0c683011e9c21e08a87a51f4c7ca09f43cb13183ca28d8535090c04209047cb1758a5e2ba464701b85490dec37a0dd82dd148c2a60148645121c0922a785fd0efc3b20ef87b90a2c33201280a1063c18e0a242c30b08486148479f06286e32a58a6d192c22615246270628ac5036c2e203682e50c7c32e0c746231688611102c3b20c285e610282f629e45cf0ed83b21eb453f09a8561137c0e2067420f087820e20a440b17985e213784860ab42871768285034c2260c484aa03442c710282c5135c4ca15744af12b88550f2c3660f243570ec84690b4c0520b440af01480ae18882d10d4c2ba02585860bcc2f209940d70d28355032c3520d683c900bc02e03240d3135865e192403b03480d600e81e90d1c2e60d182e1105c126046839a28d437f0df80c90fac3ea10543570d5841514cc38603244d3142853d04ac12a09440df06284aa10c80dd0b4c4360b4438f101838d090c07e2a68a42090432b0ae82a60ca42930a48305100c2d211284690a7c4020a782c1117c4d20ba84dd0cac4aa141842e0b240ff10183b20ae82a611740eb0cb8329039c08217340cf07480cd038c0ea03980e226480fe25040e703a894626780e626f40c30308125149c22602343e318984160f8855d0e3c5260c58531037c2860e380dd1b4c41e04946270f784150e0c48a0b7414f0d98376139411310b858212c8625040c966266815e27640f705b812d03cc37a0e0854103ac0ea04080f2044892d03ac0f604280ea24f414b05289dd03dc0f624c414b26d815225b4147051814e258814a257414f05386d1051c96a26b814627240c70e180c51b4c15e265456f126856e0b742ef0fd812d03dc0f6263403700b80360b840bf0bb80bd023c312023466f0b7866e0b94413104853d19bc03201d411f10e82a60ae82c902dc0b604742d30ae82d1160c2ba0a985810cac406140852d0afc2be0ca4593164866d04ec6d204e86e2271413b04e815225846e305189651b4c99a265813e25740cf00b8386033454b01f85490e5c3960e4830519ec36a19e4687020808d136c3121798a5613682fe02346770808ad5173c06e19d459f16785cd129c4aa129458b12c858919ec3661504677080808d0a5c2960ca466b01f84b22b4465f1c28a99196c0fe27546530de82a10b5c55e10986520b546570aa8305194c61216e80a9191c0ae16c843618282d5190c2a6099463f142863312e855d16bc4b216b462f11d82b1189c60a1a080dd0b2c2ca2ac85550f1c3c60a8462318285b1187c01e01d461b12a8a9116dc476144445f0b2845e112c44a19145af13f8a910d1c3820a8420b08287fa0c485b608787ca1b887ea1fd87f20ec82a60d18a9a16b85e20ab829a12782dd16dc20a1fe83121b887f201f834616d854b152808d16dc06201b82e612787c90d1c7f61fb87fe0d38406014897d000c0020d144a72a685b61a18589120c36e0a8438b00d838a03342670ae82c9082c20a12086e21fb87ea1fd830e1298616125848a1ff834e0998461185c4f60b782e60f185f5129c20a08d84a61f6827a15d45fb0b782e601c82a1129c20a07e8236129431f0b0831e14b45f700c82a1162c4320374483) (packedGroup 6 0x5a80621cd818a058830e1d8405b1c8872a116872500bc4960b980720b7848207640270e0828e1e5848a12e863e14287ea01784e60f784c6016802e009836105dc1ae1e0415313f815605d8151069c68607940830c3808101ec07a1f28319065c49617e804e06541a301b8212067c7d228f827e0bf82ea2b94197130823213b41931e882122b0418f19a82ed060c4fe16385a206041771698a861758175060ca8619c8202153416b062816a1f2828105fc5a219c838d05ec1ae1c0416b10c8191058c2060a1846d053c3ba11a40af01480ad050c212191413f0ae833210c833e29a850605040eb04f80e9051c18e18a8289030c3ae08b80c102ac0aa0b4404301f879d008c022010857217b414319f8682154860a0bc413f1988436073413b12e814e0f8404b01282c504cc3b219340ff04280fd038c16e04c816100ac0e200a816e04cc37a0fa402b0d3802904ac30a074410f07b81f207a410b1078141041c42e13f832e10182ba0bd85f219882c1008c30e010802103fc0360b285320b940fb10d80fd038c13a058819d036c18205e40d7067895626d810a28540b327780b227340c703189aa268810e24e40c7031895203e8949031c10619640b304f896d021c06e02140a3141812a2ad867e186406b01a843e0af409312e8002158407b2a0835e0c640770008445019c2de17d82e500bc47e11c401f0cd83a9001c02e0694003007800601984ba142825e000805e21280a22104007019800212885a219c841a0078066000806e024807601e80060e4871d01ec1fa0078002128858e1c2807a2b5830e2a68739024c19602440a30f8846101dc07614581d6068850a0978a0101dc06600784ba142825e0008336017850a13e870621283e221088460d08a3210182ba16e89220c8406b002861d019c50a00083360078516019884a036806202785a219c80ea2104067142801e000825e13e8336128858e168867201a8066238825a1d0406b11e88d1019c33a0ae8926161405f0138492139404f0db836a0b74003000801e142874e01f88ca1fb88f20cc8522241404701b8312087854900ec332073858e1e8401f05f801e000c50a13e871622083421a986a22178a9a16a85b22978ab6171860a094886a21e83320ae86420a9842a02780a215482ce0a783da019806a01182da0138001007c17e142825e13e8a8e1c3887221883422a6833601482ba16a891e154400708d84ba142825e145851a0c9803a07782920c1801e017800601d80b206980e1001c00600282aa04c839603581661dc405f017800600282aa04c8396035816613980c605a405f01d8345007c01a007800e01782aa04c82ca0e580d60df8146137403b00e81f5024c092167824d069c4220b840b3138839606980b20d4417f112835a09a81fa142817d0d6c50a0d6444b142825e0848a090f0c07e148435f16985d10d6c25e284417f0978a1228281de15689c2287817e25d420311482010d4c3720d842cb107802e0b742b709a84d609c42030cd852d04bc4ca04b41db12e84e5074c33e0b241cf0ce8351070c2261e9417312f83c213c4087066808608087ee152831607641430b781d20b8402b040819d008c3ba0ad401709880220a3801600a81420b882de01d81c20738621050c28e005802a05082e20b7849e01d41431b3815616a8a9a1a440ef140833a0ae8591032c9ce277814228640ab18485ba01480a9008c6b6112826203b835e008835a0328132110843627489ee05c8979033c2e203382dd112c2621ae83b21ab444712e853d106c62e15a4297010894d098c28e005802a0b882de125807503bc68e03b86ca09886c21ac86762b6869e07e83a5098c68e0c486b208982961b1826212143032a885fd0a5c0ee0a586c903bc6b210685761a380ee1b082620c040ef03b86c61ac868e19d866a1a7848e1aa42931308291106c65e1a340ef0a3801600a82e201d828e0b7847610684961b080ee12a831214a441b1ac828e08482261a786c212582dd0a5c50a0a542630a382610d5c43623a425b0c4821e1cb41ff07f8695064c18a16f4113185825a044841a0d5820a06484461f887de0c3879612d806207e8549111c226189441b09682ee044835708282670818ad9044c6e609686de18581121bf850a09986561bd42671bc850a1b7820a08184ce0ec83ca283869a09141131bc86ea04486ed096c6161118266096850a135844a0d543cb14283c90d5c20a1bc818a07985de2b886e61098355099c25a082880a208864a0998815096c25a20984c2064823612284e9096c20a09686f61f38525096c50a135848e096841a0fe44470828a7e185820a15187ce14e844627d47cf062881a12386f219d87cd1bec212294444b1998209099c2a606284360d5844a0994617082881e062820a14986f9164c59203a45bf2af854d047c07e04744b712286150acc43e00282b107aca4607a43e700480260d142fb16f85790b5c382122879613d84ea0a3836e00c802612f84b6))) (q (packedGroup 6 0x20a870602f884d00ec00200184ca135842600e80760cc87ee02780821d0407700188d21cf8312026864500ec002001884a210870602b884500cc00623488920c4806e039819a02d401f097801b013801e030801a008c00623b88d202a88e1007c01a01380c20018749006c04e00784ce0068032028800600b808a0f48076008803a17380c624a80ee1ed403b13383d223087ba0ef8039008c0d223280d61f0831201f822a008407701d88bd028c00600c801a1d184ce027808a0ec86d60f4803b08a8295009c03a009407312780dd013c00a01c849600685fa01384f501cc07200188d223f88c601888e21d2858218485ba2a6407303a800a01c825614780a101cc07203ac00a001803200680c602287c5028c0a2044407300280ea001803200680c601c808b105808903ac4aa00188d623288f203580ce01f8129037c56e01940db00188f9035c00623940d300188f1033c0061d340c300683a502dc2fa06d40a70cd850203a409f0018739026c84208788d1024c20e20c40430108355023c18e1d1408b0b78126046839a183407b0ec819a27e407702287b101cc2221b5406300188ed017c37606a405b0fd80f5015c0061ee403f0dc893500cc1ca07182e500bc0060cc8336235401304d802e052400f0018209002c00a004800e001803200f805600e8851015c4fe001803e01f8556212403f01b8032001803a0e488f201f85560c583a900cc07e001805601b807e00183aa2a6831616e80a61a284aa153843223b4013003800a001885600488fe00c803a24040330018392215401301b807e001821e023857a297809e0cc88d9003c00a00f800600c805a003806201b8796214400f00180120bb888e22588920cc800e160405b001879a0e4882900cc07e0018032015c4ae2134033001806e00c80122278312152403f00280062158086228401312c827a1638ae9002c012001800a00f8752001803a1d287461ce830e015403b1308039015c1fa04c404310c843a237403f001875200187460b5873a1d2873e0ca874100cc21e20c4013001874e1d4873e1d181061d0400b001871e1d485ca1c14007004800a0378012002831208980420018ace018851e007864a0cc8aa62b6809e01681461cd85961b681120308031002c072004831208980420018ace018801e1528781001c072002803e01d804200180560f2805d01dc01208980062b683d5017c18a27c4057017801100fc00a004831208980420018862216870e015888614283ca21c8a9a090854a16c87aa018860a0b886421b484261358245002c012002807601e86661d5400b01b800a068803d002c0120c48042142800a0bb84d610981421d9875a1dd8332020c366190403f0048312089878200f864901ec3320644077004821610285da1f9407329f8011017c6661c64057004831203484761448549010c01201580120698666010875d016c22615f405701586661df40571b88011010c01208983b200c85da079403317984da16d845d00bc38a033401b06e81be0b94013004800600687860108915006c006006890a0108769006c01a00aca9a05585a9006c0061de818a0cd82821758a5e29c809e16d838d004c012001801a2b38062007878a24383320ea401f12782de2b3807219487d5006c006006818a007871221980aa21d401f084806e007401b001801a21f401f001827617485d61c28a5e2a685661da401b001890a14d8779004c006004816a1e480622b3806e1c44013001890a1de83320ea80622b3806e21f400f1708601002c06e01e4007006802e00c805611d8496122800e0048092002800609780e200a810e04b80d9004c88601b8011003ca6600340130078919003c676220400b08d84960988092000800a05c82b60f983460ac83ed002c00e004800a08d8496024800205c82b602683ed00fc3320c04033006804200bc032130802e1df803b1e5838201785f500bc03200b84961c3821201b803a067878100ec70e130800215784261dd850200e876500bc03200b81521e0402f130802e15a81da017809208d81e20f3403300c803e015848a1c5821201b818a2bb83321db4057130805e019403f123849600b878e0b9806205a4033035851e0978a8d006c056035803e12287960e082d619b803208f801a0a883c6107834a02d403f01682ee01d808200f8881020ca3216e868a16b8392221405b01d805a01f80821be8835020ca3216e868a00f858a222405b099805a11d8a6620e88ae05f84a1016c2e60b780620a68336027859a168805a17a867222b84060c7405b060815d015c05a12287960e080d60b5866e00c802608f805619482a20f1834a0fc826e02082ee1c385ca1e040831138456288405b058805a1df82ee1c380821d6405b058805a01d8175016c17a016873105dc1761e3417b05e81fe1c5417b1f6817905dc71a1cd80821d8416300b81621df81760bb40d712582e601c82de120810a19484f608e81ba05b8102035416300b84960b98062) (q (packedGroup 5 0x8800a00188460118065002c00a0098012008805a00d80fa018400b0048022016801600f800a00380620ff843606183b61198636025864200d400b005803e0048022016800a00681860ed846a100863a01485e600c84aa00740170188016010802e132850a0038aae02a82b611084c60e8839e0c181e2048402f0168436004802200d82a619083b20c2860617882ae0a682de102849e087802d004c05a0ae8332010805610d8036190860202585c618d804a020803e017845a009801212383e5017c042016805600d800210d86420258636020803e0cc82ba18085c601280061af80120298025016c05e0168091015c002002404309a803900bc006210885604f8845006c04200240170068015009c0d6034802e009800604f88d500bc006015802d010c00601040670018741018c00a01a800201380620198046127808901ac06600a80d1019c0061d1405f00188cd008c0060088749016c3c200dc0061ce803600a88c900dc05a20f806e01e88be00d83320c4821e0c0809d016c49e0268065015c10a016403f00187ba001805600f807a1ef403f00f800612986d5015c0061ec80061f0803e00187ae1ed845a015403f03f805a00187c600087be01d83d2142807209281c200f401b02b801a02c405b006808d00fc01a2814017006803d004c01a08d801219e8015004c236004403f277803e056801a286403f006896d00bc0020368852033821e0c4806e00b8301005c01a05c805e11f8015004c4c213c400f00684d1000c07e04e803e0068496000801202d808618c800e0fd806900fc4ba00f86320e1800100fc01a013813a02181da006856a013813a028803e006804e04e8059028c11604080a102dc01a0b883461078102003403700188c5003c03600340af04d80b902ac40e00340a305b800d005c016003409b00680f212682dd023c14a038800d01ec01a122838203c8065002c07a00188f6002809a23c848e023409b06582ee1e6874501ec06201e800623d407b0c484aa001874623388c204788dd005c01601e4093001873d022c006212405f005854201781b1021c0ca059800d020c186053407f122804d01ec50e104403700d816d007c312007407717383be23040130068011013c01a0fe403b0068a1100cc0061d440270018901007c22a2b7401b013801a0078026007804e006800200183ca15b806611d803a0248246086807600c833201e889e021874901ec0060c4806e0c08746027807a1c74077) (packedGroup 0 0x209c8039000c002009800a00a8065000c04e1278002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10704 : (runProg 5 (evenMask 217) (s10704,get4 s10704 0) p10704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h12 h14 h16 h23 h29 h30 h31 h64 h72 h76 h78 h87 h88 h93 h106 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xab:=zl 27 1 [26,25,31,19,59] (by decide)
  have Xad:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xaf:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xag:=zu 51 1 [50,59,19] (by decide)
  have Xah:=zu 43 0 [42,59,11] (by decide)
  have Xai:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xam:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xan:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xao:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xap:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xaq:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xar:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xat:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xav:=zu 27 1 [26,25,59] (by decide)
  have Xaw:=zu 45 0 [44,37,13] (by decide)
  have Xax:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xaz:=zl 35 0 [34,33,43,51,3] (by decide)
  have XaA:=zu 51 0 [55,59,35] (by decide)
  have XaD:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XaE:=zl 27 1 [26,25,31,11,59] (by decide)
  have XaF:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XaG:=zl 31 0 [30,27,23,15,63] (by decide)
  have XaI:=zl 37 0 [36,39,45,53,5] (by decide)
  have XaJ:=zu 51 1 [49,59,19] (by decide)
  have XaL:=zu 29 1 [25,21,61] (by decide)
  have XaP:=zl 38 0 [39,34,46,54,6] (by decide)
  have XaQ:=zl 51 1 [49,55,59,35,19] (by decide)
  have XaS:=zl 29 1 [31,25,21,13,61] (by decide)
  have XaW:=zl 41 1 [40,43,45,57,9] (by decide)
  have XaY:=zu 27 1 [26,19,59] (by decide)
  have XaZ:=zu 45 0 [44,61,13] (by decide)
  have Xba:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xbc:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xbd:=zu 51 0 [55,59,19] (by decide)
  have Xbh:=zl 27 1 [25,31,19,11,59] (by decide)
  have Xbj:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xbl:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xbm:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xbo:=zl 29 1 [28,31,25,21,13] (by decide)
  have Xbq:=zs 33 (by decide)
  have Xbt:=zu 27 0 [19,11,59] (by decide)
  have Xbu:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xbv:=zl 30 1 [31,28,26,22,14] (by decide)
  have Xbx:=zl 34 1 [35,32,38,50,2] (by decide)
  have XbB:=zu 27 1 [25,19,59] (by decide)
  have XbD:=zl 31 0 [30,29,27,23,63] (by decide)
  have XbG:=zu 51 0 [55,35,19] (by decide)
  have XbJ:=zu 43 0 [42,35,11] (by decide)
  have XbK:=zl 28 0 [29,30,24,12,60] (by decide)
  have XbO:=zl 38 0 [39,36,34,46,6] (by decide)
  have XbP:=zl 51 1 [50,49,55,35,19] (by decide)
  have XbR:=zl 29 1 [28,31,25,13,61] (by decide)
  have XbU:=zl 41 1 [40,43,45,33,57] (by decide)
  have XbW:=zu 27 1 [26,25,19] (by decide)
  have XbX:=zc 10 (by decide)
  have XbZ:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xcb:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xcc:=zs 51 (by decide)
  have Xcf:=zl 27 1 [26,25,31,19,11] (by decide)
  have Xch:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xcj:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xck:=zu 51 0 [59,35,19] (by decide)
  have Xcm:=zs 53 (by decide)
  have Xcn:=zu 19 0 [17,23,51] (by decide)
  have Xco:=zu 27 0 [26,25,11] (by decide)
  have Xcp:=zu 3 0 [11,19,35] (by decide)
  have Xcq:=zu 21 0 [20,23,53] (by decide)
  have Xcr:=zu 10 0 [11,26,42] (by decide)
  have Xcs:=zu 23 0 [22,19,31] (by decide)
  have Xct:=zu 17 1 [19,21,25] (by decide)
  have Xcu:=zu 25 1 [27,9,57] (by decide)
  have Xcv:=zu 19 0 [23,3,51] (by decide)
  have Xcw:=zu 27 0 [25,31,11] (by decide)
  have Xcx:=zu 6 0 [14,22,38] (by decide)
  have Xcy:=zu 21 0 [23,17,5] (by decide)
  have Xcz:=zl 11 0 [10,15,3,27,43] (by decide)
  have XcA:=zu 23 0 [19,31,55] (by decide)
  have XcB:=zl 18 1 [19,16,22,26,2] (by decide)
  have XcC:=zu 25 1 [17,9,57] (by decide)
  have XcD:=zl 19 1 [18,23,27,3,51] (by decide)
  have XcE:=zu 27 0 [31,19,11] (by decide)
  have XcF:=zs 9 (by decide)
  have XcG:=zl 21 1 [20,23,17,29,5] (by decide)
  have XcH:=zl 13 0 [12,15,5,29,45] (by decide)
  have XcI:=zl 24 1 [25,26,28,16,56] (by decide)
  have XcJ:=zu 19 0 [18,17,23] (by decide)
  have XcK:=zu 26 1 [27,30,10] (by decide)
  have XcM:=zl 20 1 [22,16,28,4,52] (by decide)
  have XcN:=zu 9 1 [1,25,41] (by decide)
  have XcO:=zu 22 0 [23,20,6] (by decide)
  have XcQ:=zu 25 0 [17,9,57] (by decide)
  have XcR:=zu 19 0 [18,23,51] (by decide)
  have XcS:=zu 26 1 [30,18,58] (by decide)
  have XcT:=zu 19 0 [17,27,3] (by decide)
  have XcU:=zu 27 0 [26,31,11] (by decide)
  have XcW:=zu 21 0 [20,17,5] (by decide)
  have XcY:=zu 23 0 [22,19,55] (by decide)
  have XcZ:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xda:=zu 25 1 [29,17,9] (by decide)
  have Xdb:=zu 19 1 [17,27,51] (by decide)
  have Xdc:=zu 27 0 [25,31,59] (by decide)
  have Xde:=zu 21 0 [23,17,53] (by decide)
  have Xdf:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xdg:=zs 24 (by decide)
  have Xdh:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xdi:=zs 26 (by decide)
  have Xdj:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xdk:=zu 27 0 [31,11,59] (by decide)
  have Xdl:=zu 9 0 [8,11,13] (by decide)
  have Xdm:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xdn:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xdo:=zu 25 0 [24,17,9] (by decide)
  have Xdp:=zu 19 0 [18,17,3] (by decide)
  have Xdq:=zu 26 1 [27,18,10] (by decide)
  have Xds:=zs 21 (by decide)
  have Xdt:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xdu:=zu 22 0 [23,20,54] (by decide)
  have Xdw:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xdx:=zu 19 0 [18,3,51] (by decide)
  have Xdy:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xdz:=zu 19 0 [17,3,51] (by decide)
  have XdA:=zu 27 0 [26,19,11] (by decide)
  have XdB:=zu 5 0 [13,21,37] (by decide)
  have XdC:=zu 21 0 [20,17,53] (by decide)
  have XdD:=zl 11 0 [10,9,15,3,27] (by decide)
  have XdE:=zu 23 0 [22,31,55] (by decide)
  have XdF:=zl 17 1 [16,19,25,1,49] (by decide)
  have XdG:=zu 25 1 [29,17,57] (by decide)
  have XdH:=zl 19 1 [18,17,23,27,3] (by decide)
  have XdI:=zu 27 0 [25,19,11] (by decide)
  have XdK:=zu 21 0 [23,5,53] (by decide)
  have XdL:=zl 12 1 [13,14,8,4,28] (by decide)
  have XdM:=zu 24 0 [25,26,28] (by decide)
  have XdN:=zl 18 1 [19,16,22,2,50] (by decide)
  have XdO:=zl 26 0 [27,24,30,10,58] (by decide)
  have XdP:=zu 20 0 [21,22,28] (by decide)
  have XdQ:=zu 9 0 [11,13,1] (by decide)
  have XdR:=zl 21 1 [20,17,29,5,53] (by decide)
  have XdS:=zl 14 0 [15,12,6,30,46] (by decide)
  have XdT:=zu 25 0 [24,17,57] (by decide)
  have XdU:=zu 19 0 [18,17,51] (by decide)
  have XdV:=zu 26 1 [27,18,58] (by decide)
  have XdX:=zu 21 0 [20,23,17] (by decide)
  have XdY:=zs 10 (by decide)
  have XdZ:=zu 22 0 [20,18,6] (by decide)
  have Xeb:=zu 25 1 [27,29,9] (by decide)
  have Xec:=zu 19 0 [17,23,27] (by decide)
  have Xed:=zs 27 (by decide)
  have Xee:=zu 19 0 [23,27,3] (by decide)
  have Xef:=zu 27 0 [26,11,59] (by decide)
  have Xeg:=zu 21 0 [20,5,53] (by decide)
  have Xeh:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xei:=zu 23 0 [21,31,55] (by decide)
  have Xej:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xek:=zu 25 1 [29,9,57] (by decide)
  have Xel:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xem:=zu 27 0 [25,11,59] (by decide)
  have Xen:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xeo:=zu 21 0 [17,5,53] (by decide)
  have Xep:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xeq:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xer:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xes:=zu 26 1 [27,30,18] (by decide)
  have Xeu:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xev:=zu 9 0 [11,13,25] (by decide)
  have Xew:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xex:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xey:=zu 25 0 [24,9,57] (by decide)
  have Xez:=zu 19 0 [18,23,3] (by decide)
  have XeA:=zu 26 1 [30,18,10] (by decide)
  have XeC:=zu 21 0 [20,23,5] (by decide)
  have XeD:=zu 10 0 [11,14,42] (by decide)
  have XeE:=zu 22 0 [18,6,54] (by decide)
  have XeG:=zu 25 1 [27,29,57] (by decide)
  have XeH:=zu 19 0 [17,23,3] (by decide)
  have XeI:=zu 27 0 [26,25,31] (by decide)
  have XeJ:=zu 7 1 [6,15,39] (by decide)
  have XeK:=zu 7 1 [5,15,39] (by decide)
  have XeL:=zu 7 1 [3,15,39] (by decide)
  have XeM:=zs 39 (by decide)
  have XeN:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XeO:=zu 60 0 [61,44,28] (by decide)
  have XeP:=zl 54 1 [55,52,50,38,22] (by decide)
  have XeQ:=zl 61 1 [63,57,53,45,29] (by decide)
  have XeR:=zu 57 1 [56,59,41] (by decide)
  have XeU:=zu 53 1 [49,61,21] (by decide)
  have XeW:=zu 55 0 [54,53,23] (by decide)
  have XeX:=zl 62 0 [63,58,54,46,30] (by decide)
  have XeY:=zu 57 1 [59,49,41] (by decide)
  have XeZ:=zb 13 1 (by decide)
  have Xfa:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xfc:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xfd:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xfe:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xff:=zb 13 5 (by decide)
  have Xfg:=zu 59 1 [57,51,27] (by decide)
  have Xfh:=zu 54 0 [55,62,22] (by decide)
  have Xfi:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xfj:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xfl:=zb 14 3 (by decide)
  have Xfm:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xfo:=zu 53 0 [55,61,37] (by decide)
  have Xfp:=zu 60 0 [62,44,28] (by decide)
  have Xfq:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xfr:=zs 62 (by decide)
  have Xfs:=zu 57 1 [59,61,49] (by decide)
  have Xft:=zb 11 4 (by decide)
  have Xfw:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xfy:=zu 55 0 [54,51,23] (by decide)
  have Xfz:=zl 62 0 [60,58,54,46,30] (by decide)
  have XfA:=zu 57 1 [59,41,25] (by decide)
  have XfB:=zb 13 2 (by decide)
  have XfC:=zl 59 0 [58,57,63,43,27] (by decide)
  have XfE:=zs 54 (by decide)
  have XfF:=zl 61 0 [60,63,57,53,29] (by decide)
  have XfG:=zl 62 1 [63,58,54,46,30] (by decide)
  have XfH:=zs 58 (by decide)
  have XfI:=zb 14 0 (by decide)
  have XfJ:=zl 59 1 [58,57,63,51,43] (by decide)
  have XfK:=zu 54 0 [55,38,22] (by decide)
  have XfL:=zl 61 1 [60,63,57,53,45] (by decide)
  have XfM:=zs 57 (by decide)
  have XfN:=zb 11 0 (by decide)
  have XfP:=zb 14 4 (by decide)
  have XfQ:=zl 59 1 [57,63,51,43,27] (by decide)
  have XfS:=zu 53 0 [55,37,21] (by decide)
  have XfU:=zl 54 1 [55,50,62,38,22] (by decide)
  have XfV:=zl 62 0 [63,60,58,46,30] (by decide)
  have XfW:=zu 57 1 [59,61,41] (by decide)
  have XfZ:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xgb:=zu 55 0 [53,51,23] (by decide)
  have Xgc:=zu 62 1 [60,54,30] (by decide)
  have Xgd:=zu 57 1 [61,49,41] (by decide)
  have Xge:=zb 13 3 (by decide)
  have Xgf:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xgh:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xgi:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xgj:=zb 0 4 (by decide)
  have Xgl:=zb 14 1 (by decide)
  have Xgm:=zl 59 1 [58,57,63,43,27] (by decide)
  have Xgn:=zu 54 0 [62,38,22] (by decide)
  have Xgo:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xgp:=zu 57 0 [59,61,25] (by decide)
  have Xgq:=zb 11 1 (by decide)
  have Xgs:=zb 14 5 (by decide)
  have Xgt:=zs 60 (by decide)
  have Xgv:=zu 53 1 [52,61,21] (by decide)
  have Xgx:=zu 55 0 [54,53,51] (by decide)
  have Xgy:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xgz:=zu 57 1 [59,61,25] (by decide)
  have XgA:=zb 13 0 (by decide)
  have XgB:=zs 59 (by decide)
  have XgD:=zl 53 1 [52,55,61,37,21] (by decide)
  have XgE:=zs 61 (by decide)
  have XgF:=zl 55 0 [54,53,51,63,39] (by decide)
  have XgG:=zl 62 1 [63,60,58,54,46] (by decide)
  have XgH:=zu 57 1 [61,41,25] (by decide)
  have XgI:=zb 13 4 (by decide)
  have XgJ:=zl 59 0 [57,63,51,43,27] (by decide)
  have XgK:=zu 54 0 [55,62,38] (by decide)
  have XgL:=zl 61 0 [60,63,53,45,29] (by decide)
  have XgO:=zb 14 2 (by decide)
  have XgP:=zl 59 1 [58,57,51,43,27] (by decide)
  have XgQ:=zl 54 1 [55,52,50,62,38] (by decide)
  have XgR:=zl 61 1 [60,63,53,45,29] (by decide)
  have XgS:=zu 57 1 [56,59,61] (by decide)
  have XgT:=zb 11 2 (by decide)
  have XgW:=zc 3 (by decide)
  have XgX:=zc 5 (by decide)
  have XgY:=zc 0 (by decide)
  have XgZ:=zc 11 (by decide)
  have Xhb:=zu 33 0 [35,37,49] (by decide)
  have Xhc:=zu 24 1 [25,26,56] (by decide)
  have Xhd:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xhf:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xhg:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xhh:=zu 5 0 [1,13,37] (by decide)
  have Xhi:=zu 25 0 [27,9,57] (by decide)
  have Xhj:=zu 39 0 [38,35,47] (by decide)
  have Xhk:=zu 11 0 [9,3,27] (by decide)
  have Xhl:=zu 27 0 [25,31,19] (by decide)
  have Xhn:=zu 18 0 [22,26,50] (by decide)
  have Xho:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xhr:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xhs:=zu 37 0 [36,53,5] (by decide)
  have Xht:=zu 53 0 [55,49,21] (by decide)
  have Xhu:=zu 6 1 [7,2,14] (by decide)
  have Xhv:=zu 25 1 [27,17,9] (by decide)
  have Xhw:=zu 39 1 [37,55,7] (by decide)
  have Xhx:=zu 55 1 [54,51,39] (by decide)
  have Xhy:=zs 14 (by decide)
  have Xhz:=zu 27 1 [25,31,19] (by decide)
  have XhA:=zl 59 0 [58,57,63,51,43] (by decide)
  have XhB:=zu 19 0 [18,23,27] (by decide)
  have XhC:=zu 33 1 [35,37,1] (by decide)
  have XhD:=zu 23 0 [22,21,19] (by decide)
  have XhE:=zu 37 1 [39,45,53] (by decide)
  have XhF:=zu 53 1 [55,61,37] (by decide)
  have XhG:=zl 7 1 [6,5,15,23,39] (by decide)
  have XhH:=zl 26 0 [27,24,30,18,58] (by decide)
  have XhJ:=zu 57 0 [56,59,61] (by decide)
  have XhK:=zl 15 1 [14,13,11,31,47] (by decide)
  have XhL:=zu 29 1 [31,25,21] (by decide)
  have XhN:=zl 19 0 [18,17,23,27,3] (by decide)
  have XhP:=zu 20 0 [22,28,52] (by decide)
  have XhQ:=zu 35 1 [34,33,3] (by decide)
  have XhR:=zu 51 1 [55,35,19] (by decide)
  have XhT:=zl 24 1 [25,26,16,8,56] (by decide)
  have XhU:=zu 38 1 [39,54,6] (by decide)
  have XhV:=zu 10 0 [11,2,42] (by decide)
  have XhX:=zu 17 1 [19,25,1] (by decide)
  have XhZ:=zu 61 1 [60,53,29] (by decide)
  have Xia:=zu 5 1 [4,7,37] (by decide)
  have Xib:=zl 25 0 [27,29,17,9,57] (by decide)
  have Xic:=zu 39 0 [37,35,55] (by decide)
  have Xid:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xie:=zu 27 0 [25,19,59] (by decide)
  have Xif:=zu 18 1 [19,26,2] (by decide)
  have Xih:=zu 62 1 [60,58,30] (by decide)
  have Xii:=zu 37 0 [33,53,5] (by decide)
  have Xij:=zu 53 0 [61,37,21] (by decide)
  have Xik:=zu 7 1 [6,5,3] (by decide)
  have Xil:=zl 55 1 [54,53,51,39,23] (by decide)
  have Xim:=zu 14 1 [15,12,30] (by decide)
  have Xio:=zu 19 0 [18,27,51] (by decide)
  have Xip:=zu 33 1 [37,41,1] (by decide)
  have Xir:=zb 3 1 (by decide)
  have Xis:=zu 3 0 [2,11,19] (by decide)
  have Xit:=zu 37 1 [33,53,5] (by decide)
  have Xiu:=zl 8 0 [9,10,12,24,40] (by decide)
  have Xiv:=zl 26 0 [24,30,18,10,58] (by decide)
  have Xiy:=zl 47 0 [46,45,43,39,15] (by decide)
  have XiA:=zu 19 1 [18,17,51] (by decide)
  have XiB:=zu 35 0 [34,33,39] (by decide)
  have XiC:=zl 51 0 [50,55,59,35,19] (by decide)
  have XiD:=zl 20 1 [21,16,28,4,52] (by decide)
  have XiE:=zu 35 1 [33,39,3] (by decide)
  have XiG:=zu 25 0 [24,27,17] (by decide)
  have XiH:=zl 38 1 [39,36,34,46,6] (by decide)
  have XiI:=zu 54 1 [55,50,38] (by decide)
  have XiL:=zu 57 1 [49,41,25] (by decide)
  have XiM:=zl 17 1 [16,19,21,25,1] (by decide)
  have XiO:=zu 21 1 [20,17,53] (by decide)
  have XiR:=zl 5 1 [4,1,13,21,37] (by decide)
  have XiS:=zu 25 1 [24,29,17] (by decide)
  have XiT:=zu 39 1 [38,37,35] (by decide)
  have XiX:=zu 22 0 [23,18,6] (by decide)
  have XiY:=zu 53 1 [52,55,37] (by decide)
  have XiZ:=zu 7 1 [6,3,39] (by decide)
  have Xja:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xjb:=zu 41 1 [45,33,9] (by decide)
  have Xjd:=zu 14 1 [12,6,30] (by decide)
  have Xje:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xjf:=zb 5 1 (by decide)
  have Xjg:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xjh:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xji:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xjk:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xjl:=zu 19 1 [17,27,3] (by decide)
  have Xjm:=zu 35 0 [34,51,3] (by decide)
  have Xjn:=zu 51 1 [50,55,19] (by decide)
  have Xjo:=zu 35 1 [39,51,3] (by decide)
  have Xjq:=zs 5 (by decide)
  have Xjr:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xjs:=zu 27 0 [26,31,59] (by decide)
  have Xju:=zu 31 1 [29,27,15] (by decide)
  have Xjw:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xjx:=zu 21 1 [17,29,5] (by decide)
  have Xjz:=zu 53 0 [52,55,37] (by decide)
  have XjA:=zu 6 0 [2,22,38] (by decide)
  have XjB:=zu 25 1 [24,9,57] (by decide)
  have XjC:=zu 39 1 [38,35,7] (by decide)
  have XjD:=zl 55 0 [54,53,63,39,23] (by decide)
  have XjF:=zu 59 0 [58,57,51] (by decide)
  have XjG:=zl 33 0 [32,35,41,49,1] (by decide)
  have XjH:=zs 50 (by decide)
  have XjI:=zb 0 0 (by decide)
  have XjK:=zu 22 0 [20,18,54] (by decide)
  have XjL:=zu 37 1 [36,33,5] (by decide)
  have XjM:=zu 53 1 [52,37,21] (by decide)
  have XjN:=zl 25 1 [27,29,17,9,57] (by decide)
  have XjP:=zl 14 1 [15,12,6,30,46] (by decide)
  have XjS:=zu 51 0 [50,59,35] (by decide)
  have XjT:=zu 3 1 [1,7,35] (by decide)
  have XjU:=zu 24 0 [26,28,8] (by decide)
  have XjV:=zs 38 (by decide)
  have XjW:=zu 26 1 [24,18,10] (by decide)
  have XjY:=zu 57 1 [56,61,41] (by decide)
  have XjZ:=zu 17 0 [21,25,49] (by decide)
  have Xka:=zu 30 1 [26,14,62] (by decide)
  have Xkb:=zu 35 0 [39,51,3] (by decide)
  have Xkc:=zu 51 1 [49,55,59] (by decide)
  have Xkd:=zb 17 1 (by decide)
  have Xke:=zs 20 (by decide)
  have Xkf:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xkg:=zu 51 1 [49,35,19] (by decide)
  have Xki:=zu 24 1 [25,8,56] (by decide)
  have Xkj:=zu 54 0 [52,62,38] (by decide)
  have Xkk:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xkm:=zl 30 1 [28,26,22,14,62] (by decide)
  have Xko:=zl 61 0 [60,57,53,45,29] (by decide)
  have Xkp:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xkq:=zu 39 0 [38,35,55] (by decide)
  have Xkr:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xkt:=zu 18 0 [22,2,50] (by decide)
  have Xku:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xkx:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xky:=zu 37 0 [39,33,53] (by decide)
  have Xkz:=zu 6 1 [7,2,38] (by decide)
  have XkA:=zu 25 1 [27,17,57] (by decide)
  have XkB:=zu 39 1 [35,55,7] (by decide)
  have XkC:=zu 55 1 [53,51,39] (by decide)
  have XkD:=zu 27 1 [25,31,59] (by decide)
  have XkE:=zu 33 1 [35,41,49] (by decide)
  have XkF:=zu 23 0 [22,21,31] (by decide)
  have XkG:=zu 37 1 [39,53,5] (by decide)
  have XkH:=zu 53 1 [55,61,21] (by decide)
  have XkI:=zl 7 1 [6,3,15,23,39] (by decide)
  have XkJ:=zu 57 0 [56,59,25] (by decide)
  have XkK:=zs 16 (by decide)
  have XkL:=zu 29 1 [31,25,61] (by decide)
  have XkN:=zl 19 0 [18,23,27,3,51] (by decide)
  have XkP:=zl 20 1 [21,22,16,28,4] (by decide)
  have XkQ:=zu 35 1 [34,39,51] (by decide)
  have XkR:=zu 51 1 [59,35,19] (by decide)
  have XkT:=zl 24 1 [25,28,16,8,56] (by decide)
  have XkU:=zu 38 1 [36,54,6] (by decide)
  have XkV:=zu 54 1 [55,52,62] (by decide)
  have XkW:=zu 17 1 [19,25,49] (by decide)
  have XkY:=zu 61 1 [57,53,45] (by decide)
  have XkZ:=zl 21 0 [20,23,29,5,53] (by decide)
  have Xlb:=zu 5 1 [7,1,21] (by decide)
  have Xlc:=zu 25 1 [24,27,29] (by decide)
  have Xld:=zu 39 0 [37,47,55] (by decide)
  have Xle:=zu 18 1 [19,26,50] (by decide)
  have Xlg:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xlh:=zu 22 0 [23,20,18] (by decide)
  have Xli:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xlj:=zu 7 1 [6,5,15] (by decide)
  have Xll:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xlm:=zu 14 1 [15,10,30] (by decide)
  have Xln:=zu 45 0 [44,47,13] (by decide)
  have Xlo:=zu 33 1 [41,49,1] (by decide)
  have Xlp:=zb 3 2 (by decide)
  have Xlq:=zu 3 0 [2,11,35] (by decide)
  have Xlr:=zu 37 1 [45,53,5] (by decide)
  have Xls:=zu 53 1 [49,37,21] (by decide)
  have Xlu:=zu 26 1 [27,24,30] (by decide)
  have Xlw:=zu 57 0 [59,49,25] (by decide)
  have Xly:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xlz:=zu 19 1 [18,27,3] (by decide)
  have XlA:=zu 35 0 [34,33,3] (by decide)
  have XlB:=zl 51 0 [49,55,59,35,19] (by decide)
  have XlC:=zu 35 1 [33,43,51] (by decide)
  have XlD:=zl 51 1 [50,49,59,35,19] (by decide)
  have XlF:=zu 25 0 [24,27,9] (by decide)
  have XlG:=zl 38 1 [39,36,46,54,6] (by decide)
  have XlH:=zu 54 1 [55,62,38] (by decide)
  have XlJ:=zu 27 0 [26,25,59] (by decide)
  have XlK:=zu 43 0 [42,47,11] (by decide)
  have XlL:=zu 31 1 [30,29,27] (by decide)
  have XlN:=zl 61 1 [60,63,57,53,29] (by decide)
  have XlO:=zu 21 1 [20,29,5] (by decide)
  have XlQ:=zl 52 1 [53,54,60,36,20] (by decide)
  have XlR:=zs 6 (by decide)
  have XlS:=zu 25 1 [24,29,9] (by decide)
  have XlT:=zu 39 1 [38,37,55] (by decide)
  have XlU:=zu 55 0 [53,39,23] (by decide)
  have XlW:=zl 18 1 [19,16,26,2,50] (by decide)
  have XlX:=zl 62 1 [63,60,54,46,30] (by decide)
  have XlZ:=zu 22 0 [23,18,54] (by decide)
  have Xma:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xmb:=zu 53 1 [52,55,21] (by decide)
  have Xmc:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xmd:=zu 41 1 [33,57,9] (by decide)
  have Xmf:=zu 14 1 [10,6,30] (by decide)
  have Xmg:=zu 45 1 [44,41,37] (by decide)
  have Xmh:=zu 59 1 [51,43,27] (by decide)
  have Xmj:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xmk:=zb 5 2 (by decide)
  have Xml:=zu 3 1 [2,7,19] (by decide)
  have Xmm:=zl 23 0 [21,19,31,7,55] (by decide)
  have Xmn:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xmo:=zu 30 1 [31,26,14] (by decide)
  have Xmp:=zu 35 0 [33,39,51] (by decide)
  have Xmq:=zu 51 1 [50,59,35] (by decide)
  have Xmr:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xmt:=zu 5 0 [4,13,21] (by decide)
  have Xmu:=zu 39 0 [38,37,35] (by decide)
  have Xmv:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xmw:=zu 11 0 [10,9,3] (by decide)
  have Xmx:=zu 43 1 [42,41,35] (by decide)
  have Xmy:=zs 18 (by decide)
  have Xmz:=zl 31 1 [30,29,27,23,15] (by decide)
  have XmB:=zu 21 1 [17,29,53] (by decide)
  have XmC:=zu 53 0 [52,55,21] (by decide)
  have XmD:=zu 25 1 [27,29,17] (by decide)
  have XmE:=zu 39 1 [38,55,7] (by decide)
  have XmF:=zu 27 1 [26,31,19] (by decide)
  have XmH:=zu 59 0 [58,57,27] (by decide)
  have XmI:=zu 19 0 [18,17,27] (by decide)
  have XmJ:=zl 33 0 [32,37,41,49,1] (by decide)
  have XmM:=zu 22 0 [20,6,54] (by decide)
  have XmN:=zu 37 1 [36,53,5] (by decide)
  have XmO:=zu 53 1 [55,49,61] (by decide)
  have XmP:=zl 41 1 [40,43,33,57,9] (by decide)
  have XmR:=zl 14 1 [15,10,6,30,46] (by decide)
  have XmS:=zu 19 0 [23,27,51] (by decide)
  have XmU:=zu 51 0 [50,59,19] (by decide)
  have XmV:=zu 3 1 [7,19,35] (by decide)
  have XmW:=zu 24 0 [26,28,56] (by decide)
  have XmX:=zu 38 0 [36,34,54] (by decide)
  have XmZ:=zu 57 1 [56,61,25] (by decide)
  have Xna:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xnc:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xnd:=zu 51 1 [49,55,35] (by decide)
  have Xne:=zb 17 2 (by decide)
  have Xnf:=zu 35 1 [34,33,39] (by decide)
  have Xng:=zu 51 1 [55,59,35] (by decide)
  have Xni:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xnj:=zu 54 0 [52,62,22] (by decide)
  have Xnk:=zu 10 0 [11,8,42] (by decide)
  have Xnl:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xnn:=zu 17 1 [19,21,1] (by decide)
  have Xno:=zs 31 (by decide)
  have Xnq:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xnr:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xns:=zl 25 0 [24,27,29,17,9] (by decide)
  have Xnt:=zu 39 0 [38,47,55] (by decide)
  have Xnu:=zs 55 (by decide)
  have Xnv:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xnx:=zu 18 0 [26,2,50] (by decide)
  have Xny:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xnz:=zu 37 0 [39,33,5] (by decide)
  have XnA:=zu 53 0 [55,61,21] (by decide)
  have XnB:=zu 6 1 [7,14,38] (by decide)
  have XnC:=zl 39 1 [38,37,35,47,55] (by decide)
  have XnD:=zl 55 1 [54,53,51,63,39] (by decide)
  have XnE:=zs 45 (by decide)
  have XnF:=zu 33 1 [35,41,1] (by decide)
  have XnG:=zl 2 1 [3,6,10,18,34] (by decide)
  have XnH:=zu 23 0 [22,21,55] (by decide)
  have XnI:=zu 37 1 [33,45,53] (by decide)
  have XnJ:=zu 53 1 [55,37,21] (by decide)
  have XnK:=zl 7 1 [5,3,15,23,39] (by decide)
  have XnL:=zl 26 0 [27,24,18,10,58] (by decide)
  have XnM:=zu 57 0 [56,61,25] (by decide)
  have XnO:=zu 29 1 [31,21,61] (by decide)
  have XnR:=zu 19 1 [18,17,27] (by decide)
  have XnS:=zu 35 1 [34,51,3] (by decide)
  have XnU:=zl 24 1 [26,28,16,8,56] (by decide)
  have XnV:=zu 38 1 [34,54,6] (by decide)
  have XnW:=zu 54 1 [55,52,38] (by decide)
  have XnX:=zs 43 (by decide)
  have XnY:=zu 57 1 [61,49,25] (by decide)
  have XnZ:=zu 17 1 [21,25,1] (by decide)
  have Xob:=zu 61 1 [57,53,29] (by decide)
  have Xoc:=zu 21 1 [20,17,29] (by decide)
  have Xoe:=zu 5 1 [7,1,37] (by decide)
  have Xof:=zu 25 1 [24,27,17] (by decide)
  have Xog:=zu 39 0 [35,47,55] (by decide)
  have Xoh:=zu 55 0 [54,39,23] (by decide)
  have Xok:=zu 62 1 [58,54,30] (by decide)
  have Xol:=zs 2 (by decide)
  have Xom:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xon:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xoo:=zu 7 1 [6,5,39] (by decide)
  have Xop:=zu 41 1 [43,33,9] (by decide)
  have Xoq:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xor:=zu 14 1 [15,6,30] (by decide)
  have Xos:=zu 59 1 [58,57,51] (by decide)
  have Xot:=zb 3 4 (by decide)
  have Xou:=zu 3 0 [1,11,35] (by decide)
  have Xov:=zu 23 0 [21,19,55] (by decide)
  have Xow:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xox:=zu 53 1 [61,37,21] (by decide)
  have Xoy:=zu 26 1 [27,24,18] (by decide)
  have XoA:=zu 57 0 [61,49,25] (by decide)
  have XoB:=zl 47 0 [46,43,39,63,15] (by decide)
  have XoC:=zu 60 0 [56,44,28] (by decide)
  have XoD:=zu 19 1 [18,27,51] (by decide)
  have XoE:=zu 35 0 [34,39,51] (by decide)
  have XoF:=zu 51 1 [50,55,59] (by decide)
  have XoG:=zu 35 1 [33,51,3] (by decide)
  have XoI:=zu 25 0 [24,27,57] (by decide)
  have XoJ:=zl 38 1 [39,34,46,54,6] (by decide)
  have XoK:=zu 54 1 [52,62,38] (by decide)
  have XoM:=zu 27 0 [26,31,19] (by decide)
  have XoN:=zl 17 1 [16,19,21,1,49] (by decide)
  have XoO:=zu 31 1 [30,29,15] (by decide)
  have XoQ:=zu 21 1 [20,29,53] (by decide)
  have XoS:=zu 6 0 [4,14,22] (by decide)
  have XoT:=zu 25 1 [24,17,9] (by decide)
  have XoU:=zu 39 1 [38,37,7] (by decide)
  have XoV:=zu 55 0 [51,39,23] (by decide)
  have XoW:=zl 13 0 [12,15,9,5,29] (by decide)
  have XoX:=zu 27 1 [26,25,31] (by decide)
  have Xpb:=zu 22 0 [23,6,54] (by decide)
  have Xpc:=zu 37 1 [36,39,33] (by decide)
  have Xpd:=zu 53 1 [52,61,37] (by decide)
  have Xpe:=zu 7 1 [5,3,15] (by decide)
  have Xpf:=zl 25 1 [24,27,17,9,57] (by decide)
  have Xph:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xpi:=zu 28 0 [24,20,60] (by decide)
  have Xpj:=zu 45 1 [44,41,61] (by decide)
  have Xpk:=zu 19 0 [17,27,51] (by decide)
  have Xpm:=zb 5 4 (by decide)
  have Xpn:=zu 3 1 [2,7,35] (by decide)
  have Xpo:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xpp:=zs 17 (by decide)
  have Xpq:=zu 30 1 [31,26,62] (by decide)
  have Xpr:=zu 19 1 [17,3,51] (by decide)
  have Xps:=zu 35 0 [33,39,3] (by decide)
  have Xpt:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xpv:=zu 5 0 [4,13,37] (by decide)
  have Xpw:=zu 25 0 [27,17,9] (by decide)
  have Xpx:=zu 39 0 [38,37,47] (by decide)
  have Xpy:=zu 11 0 [10,9,27] (by decide)
  have Xpz:=zu 27 0 [26,19,59] (by decide)
  have XpA:=zu 43 1 [42,41,59] (by decide)
  have XpC:=zu 18 0 [19,22,26] (by decide)
  have XpD:=zl 31 1 [30,29,27,23,63] (by decide)
  have XpF:=zu 21 1 [17,5,53] (by decide)
  have XpG:=zs 37 (by decide)
  have XpH:=zu 53 0 [52,61,37] (by decide)
  have XpI:=zu 6 1 [7,4,14] (by decide)
  have XpJ:=zu 39 1 [37,35,55] (by decide)
  have XpK:=zu 55 1 [54,53,51] (by decide)
  have XpL:=zl 13 0 [12,9,5,29,45] (by decide)
  have XpM:=zu 27 1 [26,31,59] (by decide)
  have XpO:=zu 59 0 [58,51,27] (by decide)
  have XpP:=zu 33 1 [35,37,41] (by decide)
  have XpR:=zb 0 2 (by decide)
  have XpT:=zu 37 1 [39,33,53] (by decide)
  have XpU:=zu 53 1 [55,49,37] (by decide)
  have XpV:=zl 7 1 [6,5,3,15,23] (by decide)
  have XpW:=zu 26 0 [27,24,18] (by decide)
  have XpX:=zl 41 1 [40,45,33,57,9] (by decide)
  have XpY:=zl 14 1 [12,10,6,30,46] (by decide)
  have XpZ:=zl 28 0 [29,24,20,12,60] (by decide)
  have Xqb:=zu 51 0 [49,59,35] (by decide)
  have Xqc:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xqd:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xqe:=zu 9 1 [8,25,41] (by decide)
  have Xqg:=zu 57 1 [56,41,25] (by decide)
  have Xqh:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xqi:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xqj:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xqk:=zu 51 1 [49,55,19] (by decide)
  have Xql:=zb 17 4 (by decide)
  have Xqm:=zu 20 0 [22,28,4] (by decide)
  have Xqn:=zu 35 1 [34,33,51] (by decide)
  have Xqo:=zu 51 1 [55,59,19] (by decide)
  have Xqq:=zu 38 1 [39,36,54] (by decide)
  have Xqr:=zu 54 0 [50,62,38] (by decide)
  have Xqs:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xqu:=zu 57 1 [59,49,25] (by decide)
  have Xqv:=zu 17 1 [19,21,49] (by decide)
  have Xqw:=zu 61 1 [60,57,53] (by decide)
  have Xqx:=zs 36 (by decide)
  have Xqy:=zu 5 1 [4,7,21] (by decide)
  have Xqz:=zu 39 0 [37,35,47] (by decide)
  have XqB:=zl 18 0 [19,16,26,2,50] (by decide)
  have XqC:=zs 32 (by decide)
  have XqD:=zu 62 1 [60,58,54] (by decide)
  have XqE:=zu 37 0 [39,53,5] (by decide)
  have XqF:=zl 6 1 [4,2,14,22,38] (by decide)
  have XqH:=zl 55 1 [54,53,51,63,23] (by decide)
  have XqI:=zu 27 1 [31,19,59] (by decide)
  have XqK:=zl 59 0 [58,57,51,43,27] (by decide)
  have XqL:=zu 19 0 [18,27,3] (by decide)
  have XqM:=zu 33 1 [37,41,49] (by decide)
  have XqN:=zb 3 0 (by decide)
  have XqO:=zs 3 (by decide)
  have XqP:=zu 37 1 [33,45,5] (by decide)
  have XqQ:=zu 53 1 [49,61,37] (by decide)
  have XqS:=zl 26 0 [27,30,18,10,58] (by decide)
  have XqT:=zu 57 0 [59,61,49] (by decide)
  have XqV:=zl 47 0 [46,45,43,39,63] (by decide)
  have XqW:=zu 19 1 [18,17,3] (by decide)
  have XqX:=zs 35 (by decide)
  have XqY:=zl 51 0 [50,49,55,35,19] (by decide)
  have XqZ:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xra:=zu 35 1 [33,39,51] (by decide)
  have Xrb:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xrd:=zs 25 (by decide)
  have Xre:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xrf:=zu 54 1 [55,50,62] (by decide)
  have Xrh:=zu 27 0 [26,25,19] (by decide)
  have Xrj:=zu 17 1 [21,25,49] (by decide)
  have Xrk:=zu 61 1 [53,45,29] (by decide)
  have Xrl:=zu 21 1 [20,17,5] (by decide)
  have Xrm:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xrn:=zu 5 1 [7,21,37] (by decide)
  have Xro:=zu 25 1 [24,27,9] (by decide)
  have Xrp:=zl 39 0 [37,35,47,55,7] (by decide)
  have Xrq:=zu 55 0 [53,51,39] (by decide)
  have Xrs:=zu 27 0 [31,19,59] (by decide)
  have Xrw:=zl 37 0 [36,39,33,53,5] (by decide)
  have Xrx:=zu 53 1 [52,55,61] (by decide)
  have Xry:=zu 7 1 [6,3,15] (by decide)
  have Xrz:=zl 25 1 [24,27,29,17,9] (by decide)
  have XrA:=zu 41 1 [43,57,9] (by decide)
  have XrB:=zl 55 1 [53,51,63,39,23] (by decide)
  have XrC:=zu 14 1 [12,10,30] (by decide)
  have XrD:=zl 27 1 [26,25,19,11,59] (by decide)
  have XrE:=zu 59 1 [58,51,27] (by decide)
  have XrF:=zs 34 (by decide)
  have XrG:=zb 3 5 (by decide)
  have XrH:=zl 37 1 [36,39,33,45,5] (by decide)
  have XrJ:=zl 57 0 [56,59,49,41,25] (by decide)
  have XrK:=zl 29 1 [28,25,21,13,61] (by decide)
  have XrM:=zu 60 0 [52,44,28] (by decide)
  have XrN:=zu 19 1 [18,3,51] (by decide)
  have XrO:=zu 35 0 [34,39,3] (by decide)
  have XrP:=zu 51 1 [50,55,35] (by decide)
  have XrQ:=zu 35 1 [39,43,51] (by decide)
  have XrR:=zl 4 1 [5,6,12,20,36] (by decide)
  have XrS:=zl 38 1 [36,34,46,54,6] (by decide)
  have XrT:=zu 54 1 [50,62,38] (by decide)
  have XrV:=zu 31 1 [30,27,15] (by decide)
  have XrX:=zu 21 1 [20,5,53] (by decide)
  have XrZ:=zu 53 0 [52,55,61] (by decide)
  have Xsa:=zu 6 0 [2,14,22] (by decide)
  have Xsb:=zu 25 1 [24,17,57] (by decide)
  have Xsc:=zu 39 1 [38,35,55] (by decide)
  have Xsd:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xsf:=zs 19 (by decide)
  have Xsg:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xsh:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xsj:=zu 37 1 [36,33,53] (by decide)
  have Xsk:=zu 7 1 [5,3,39] (by decide)
  have Xsl:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xsm:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xsn:=zl 28 0 [29,30,24,20,12] (by decide)
  have Xsp:=zl 59 1 [58,57,63,51,27] (by decide)
  have Xsq:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xsr:=zu 51 0 [50,55,59] (by decide)
  have Xss:=zb 8 2 (by decide)
  have Xst:=zu 3 1 [1,7,19] (by decide)
  have Xsu:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xsv:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xsw:=zu 26 1 [24,30,18] (by decide)
  have Xsx:=zu 57 1 [56,59,25] (by decide)
  have Xsy:=zu 17 0 [19,21,25] (by decide)
  have Xsz:=zu 30 1 [31,14,62] (by decide)
  have XsB:=zu 19 1 [27,3,51] (by decide)
  have XsC:=zu 35 0 [33,51,3] (by decide)
  have XsD:=zu 51 1 [50,35,19] (by decide)
  have XsE:=zl 35 1 [34,33,39,51,3] (by decide)
  have XsF:=zl 52 0 [53,54,60,36,20] (by decide)
  have XsG:=zu 5 0 [1,13,21] (by decide)
  have XsH:=zu 25 0 [27,17,57] (by decide)
  have XsI:=zu 39 0 [38,37,55] (by decide)
  have XsJ:=zu 11 0 [10,3,27] (by decide)
  have XsM:=zu 18 0 [22,26,2] (by decide)
  have XsN:=zl 31 1 [30,29,27,15,63] (by decide)
  have XsQ:=zu 37 0 [36,39,53] (by decide)
  have XsR:=zu 53 0 [55,49,61] (by decide)
  have XsS:=zu 6 1 [7,4,38] (by decide)
  have XsT:=zu 39 1 [37,35,7] (by decide)
  have XsU:=zu 55 1 [54,53,39] (by decide)
  have XsV:=zl 13 0 [15,9,5,29,45] (by decide)
  have XsX:=zu 59 0 [57,51,27] (by decide)
  have XsY:=zu 33 1 [35,37,49] (by decide)
  have Xtb:=zl 22 0 [23,20,18,30,6] (by decide)
  have Xtc:=zu 37 1 [39,33,5] (by decide)
  have Xtd:=zu 53 1 [55,49,21] (by decide)
  have Xte:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xtf:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xth:=zu 15 1 [14,7,31] (by decide)
  have Xti:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xtj:=zu 19 0 [27,3,51] (by decide)
  have Xtl:=zs 4 (by decide)
  have Xtm:=zu 24 1 [25,26,8] (by decide)
  have Xtn:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xtp:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xtr:=zu 51 1 [49,59,35] (by decide)
  have Xts:=zb 17 5 (by decide)
  have Xtt:=zp true [21,31,62] [] 0 0 (by decide)
  have Xtu:=zp true [31,61,62] [] 0 0 (by decide)
  have Xtv:=zb 38 1 (by decide)
  have Xtw:=zp false [24,29,63] [] 0 0 (by decide)
  have Xtx:=zp true [14,25,26] [] 0 0 (by decide)
  have Xty:=zp true [25,31,37] [] 0 0 (by decide)
  have Xtz:=zp false [3,18,51] [] 0 0 (by decide)
  have XtA:=zc 9 (by decide)
  have XtB:=zp true [14,31,38] [] 0 0 (by decide)
  have XtC:=zp true [25,55,61] [] 0 0 (by decide)
  have XtD:=zp false [9,17,29] [] 0 0 (by decide)
  have XtE:=zb 62 3 (by decide)
  have XtF:=zp true [14,55,62] [] 0 0 (by decide)
  have XtG:=zp true [31,35,55] [] 0 0 (by decide)
  have XtH:=zb 26 1 (by decide)
  have XtI:=zp false [18,29,63] [] 0 0 (by decide)
  have XtJ:=zp true [38,59] [32] 0 1 (by decide)
  have XtK:=zp true [19,31,61] [] 0 0 (by decide)
  have XtL:=zp true [37,61,62] [] 0 0 (by decide)
  have XtM:=zb 38 5 (by decide)
  have XtN:=zp false [29,30,63] [] 0 0 (by decide)
  have XtO:=zp true [14,25,59] [] 0 0 (by decide)
  have XtP:=zp true [25,31,61] [] 0 0 (by decide)
  have XtQ:=zp false [3,27,63] [] 0 0 (by decide)
  have XtR:=zb 59 2 (by decide)
  have XtS:=zp true [14,31,62] [] 0 0 (by decide)
  have XtT:=zp true [26,31,37] [] 0 0 (by decide)
  have XtU:=zp false [17,18,51] [] 0 0 (by decide)
  have XtV:=zp true [14,59] [32] 0 1 (by decide)
  have XtW:=zp true [19,21,26] [] 0 0 (by decide)
  have XtX:=zp true [31,37,59] [] 0 0 (by decide)
  have XtY:=zb 31 0 (by decide)
  have XtZ:=zp false [20,51,54] [] 0 0 (by decide)
  have Xua:=zp true [14,19,21] [] 0 0 (by decide)
  have Xub:=zp true [21,25,59] [] 0 0 (by decide)
  have Xuc:=zp true [21,55,62] [] 0 0 (by decide)
  have Xud:=zb 44 4 (by decide)
  have Xue:=zp false [30,51,63] [] 0 0 (by decide)
  have Xuf:=zp true [14,26,35] [] 0 0 (by decide)
  have Xug:=zp true [25,37,55] [] 0 0 (by decide)
  have Xuh:=zp false [5,20,29] [] 0 0 (by decide)
  have Xui:=zb 61 0 (by decide)
  have Xuj:=zp true [14,35,62] [] 0 0 (by decide)
  have Xuk:=zp true [26,31,62] [] 0 0 (by decide)
  have Xul:=zp false [17,23,63] [] 0 0 (by decide)
  have Xum:=zp true [19,21,62] [] 0 0 (by decide)
  have Xun:=zp true [31,38,59] [] 0 0 (by decide)
  have Xuo:=zp true [14,21,31] [] 0 0 (by decide)
  have Xup:=zp true [21,26,59] [] 0 0 (by decide)
  have Xuq:=zp true [25,26,59] [] 0 0 (by decide)
  have Xur:=zp false [3,17,23] [] 0 0 (by decide)
  have Xus:=zb 48 4 (by decide)
  have Xut:=zp true [14,26,61] [] 0 0 (by decide)
  have Xuu:=zp true [25,38,55] [] 0 0 (by decide)
  have Xuv:=zp false [6,23,29] [] 0 0 (by decide)
  have Xuw:=zb 61 5 (by decide)
  have Xux:=zp true [26,55,59] [] 0 0 (by decide)
  have Xuy:=zp false [17,29,57] [] 0 0 (by decide)
  have Xuz:=zp true [31,38] [32] 0 1 (by decide)
  have XuA:=zp true [19,31,37] [] 0 0 (by decide)
  have XuB:=zp true [31,55,61] [] 0 0 (by decide)
  have XuC:=zb 37 0 (by decide)
  have XuD:=zp false [23,51,63] [] 0 0 (by decide)
  have XuE:=zp true [14,21,55] [] 0 0 (by decide)
  have XuF:=zp true [21,31,38] [] 0 0 (by decide)
  have XuG:=zb 38 2 (by decide)
  have XuH:=zp true [14,25,31] [] 0 0 (by decide)
  have XuI:=zp true [25,31,38] [] 0 0 (by decide)
  have XuJ:=zp false [3,23,51] [] 0 0 (by decide)
  have XuK:=zb 55 4 (by decide)
  have XuL:=zp true [14,31,55] [] 0 0 (by decide)
  have XuM:=zp true [25,55,62] [] 0 0 (by decide)
  have XuN:=zp false [9,24,29] [] 0 0 (by decide)
  have XuO:=zb 62 4 (by decide)
  have XuP:=zp true [14,59,61] [] 0 0 (by decide)
  have XuQ:=zp true [31,35,59] [] 0 0 (by decide)
  have XuR:=zb 28 0 (by decide)
  have XuS:=zp false [20,23,29] [] 0 0 (by decide)
  have XuT:=zp true [38,61] [32] 0 1 (by decide)
  have XuU:=zp true [19,31,62] [] 0 0 (by decide)
  have XuV:=zp true [21,38,62] [] 0 0 (by decide)
  have XuW:=zp true [55,59,61] [] 0 0 (by decide)
  have XuX:=zb 42 2 (by decide)
  have XuY:=zp false [29,51,63] [] 0 0 (by decide)
  have XuZ:=zp true [14,25,61] [] 0 0 (by decide)
  have Xva:=zp true [25,31,62] [] 0 0 (by decide)
  have Xvb:=zp false [3,29,63] [] 0 0 (by decide)
  have Xvc:=zc 8 (by decide)
  have Xvd:=zp false [17,20,29] [] 0 0 (by decide)
  have Xve:=zp true [19,21] [16] 1 0 (by decide)
  have Xvf:=zp true [19,21,31] [] 0 0 (by decide)
  have Xvg:=zb 31 1 (by decide)
  have Xvh:=zp false [23,27,63] [] 0 0 (by decide)
  have Xvi:=zp true [14,19,31] [] 0 0 (by decide)
  have Xvj:=zp true [21,25,62] [] 0 0 (by decide)
  have Xvk:=zp true [21,59,62] [] 0 0 (by decide)
  have Xvl:=zp false [29,63] [40] 0 0 (by decide)
  have Xvm:=zb 44 5 (by decide)
  have Xvn:=zp false [53,54,63] [] 0 0 (by decide)
  have Xvo:=zp true [14,26,37] [] 0 0 (by decide)
  have Xvp:=zp true [25,37,59] [] 0 0 (by decide)
  have Xvq:=zp false [5,23,29] [] 0 0 (by decide)
  have Xvr:=zb 61 1 (by decide)
  have Xvs:=zp true [26,35,55] [] 0 0 (by decide)
  have Xvt:=zp false [17,24,29] [] 0 0 (by decide)
  have Xvu:=zp true [19,25,31] [] 0 0 (by decide)
  have Xvv:=zb 35 2 (by decide)
  have Xvw:=zp false [23,30,53] [] 0 0 (by decide)
  have Xvx:=zp true [14,21,35] [] 0 0 (by decide)
  have Xvy:=zp true [21,26,62] [] 0 0 (by decide)
  have Xvz:=zp true [25,26,61] [] 0 0 (by decide)
  have XvA:=zp false [3,17,51] [] 0 0 (by decide)
  have XvB:=zb 55 0 (by decide)
  have XvC:=zp true [14,26,62] [] 0 0 (by decide)
  have XvD:=zp true [25,38,59] [] 0 0 (by decide)
  have XvE:=zp false [6,29,63] [] 0 0 (by decide)
  have XvF:=zb 62 0 (by decide)
  have XvG:=zp true [26,55,61] [] 0 0 (by decide)
  have XvH:=zp false [17,29,63] [] 0 0 (by decide)
  have XvI:=zp true [31,55] [32] 0 1 (by decide)
  have XvJ:=zp true [19,31,38] [] 0 0 (by decide)
  have XvK:=zp true [31,55,62] [] 0 0 (by decide)
  have XvL:=zb 37 1 (by decide)
  have XvM:=zp false [23,54,63] [] 0 0 (by decide)
  have XvN:=zp true [14,21,59] [] 0 0 (by decide)
  have XvO:=zp true [21,31,55] [] 0 0 (by decide)
  have XvP:=zp true [21,35,62] [] 0 0 (by decide)
  have XvQ:=zb 38 3 (by decide)
  have XvR:=zp false [27,29,63] [] 0 0 (by decide)
  have XvS:=zp true [14,25,35] [] 0 0 (by decide)
  have XvT:=zp true [25,31,55] [] 0 0 (by decide)
  have XvU:=zp false [3,23,63] [] 0 0 (by decide)
  have XvV:=zb 59 0 (by decide)
  have XvW:=zp true [14,31,59] [] 0 0 (by decide)
  have XvX:=zp true [25,61,62] [] 0 0 (by decide)
  have XvY:=zp false [9,29,57] [] 0 0 (by decide)
  have XvZ:=zb 62 5 (by decide)
  have Xwa:=zp true [14,59,62] [] 0 0 (by decide)
  have Xwb:=zp true [31,35,61] [] 0 0 (by decide)
  have Xwc:=zb 28 1 (by decide)
  have Xwd:=zp false [20,29,53] [] 0 0 (by decide)
  have Xwe:=zp true [38,62] [32] 0 1 (by decide)
  have Xwf:=zp true [21,25,31] [] 0 0 (by decide)
  have Xwg:=zp true [21,55,59] [] 0 0 (by decide)
  have Xwh:=zp true [55,61,62] [] 0 0 (by decide)
  have Xwi:=zb 44 0 (by decide)
  have Xwj:=zp false [29,53,63] [] 0 0 (by decide)
  have Xwk:=zp true [14,25,62] [] 0 0 (by decide)
  have Xwl:=zp false [3,53,63] [] 0 0 (by decide)
  have Xwm:=zp true [14,35,55] [] 0 0 (by decide)
  have Xwn:=zp true [26,31,55] [] 0 0 (by decide)
  have Xwo:=zp false [17,23,29] [] 0 0 (by decide)
  have Xwp:=zp true [19,21] [32] 0 1 (by decide)
  have Xwq:=zp true [19,21,55] [] 0 0 (by decide)
  have Xwr:=zp true [31,37,62] [] 0 0 (by decide)
  have Xws:=zb 31 2 (by decide)
  have Xwt:=zp false [23,29,53] [] 0 0 (by decide)
  have Xwu:=zp true [14,19,62] [] 0 0 (by decide)
  have Xwv:=zp true [21,26,31] [] 0 0 (by decide)
  have Xww:=zp true [25,26,31] [] 0 0 (by decide)
  have Xwx:=zc 4 (by decide)
  have Xwy:=zp true [14,26,38] [] 0 0 (by decide)
  have Xwz:=zp true [25,37,61] [] 0 0 (by decide)
  have XwA:=zp false [5,29,53] [] 0 0 (by decide)
  have XwB:=zc 7 (by decide)
  have XwC:=zp true [14,37,59] [] 0 0 (by decide)
  have XwD:=zp true [26,37,55] [] 0 0 (by decide)
  have XwE:=zp false [17,27,63] [] 0 0 (by decide)
  have XwF:=zp true [26,38] [32] 0 1 (by decide)
  have XwG:=zp true [31,38,62] [] 0 0 (by decide)
  have XwH:=zp false [23,30,54] [] 0 0 (by decide)
  have XwI:=zp true [14,21,37] [] 0 0 (by decide)
  have XwJ:=zp true [21,31,35] [] 0 0 (by decide)
  have XwK:=zp true [25,26,62] [] 0 0 (by decide)
  have XwL:=zp false [3,17,63] [] 0 0 (by decide)
  have XwM:=zb 55 2 (by decide)
  have XwN:=zp true [14,31,35] [] 0 0 (by decide)
  have XwO:=zp true [25,38,61] [] 0 0 (by decide)
  have XwP:=zp false [6,51,54] [] 0 0 (by decide)
  have XwQ:=zc 6 (by decide)
  have XwR:=zp true [14,55,59] [] 0 0 (by decide)
  have XwS:=zp true [26,55,62] [] 0 0 (by decide)
  have XwT:=zp false [18,23,29] [] 0 0 (by decide)
  have XwU:=zp true [31,59] [32] 0 1 (by decide)
  have XwV:=zp true [19,31,55] [] 0 0 (by decide)
  have XwW:=zp true [31,59,61] [] 0 0 (by decide)
  have XwX:=zp true [14,21,61] [] 0 0 (by decide)
  have XwY:=zp true [21,31,59] [] 0 0 (by decide)
  have XwZ:=zp true [21,37,62] [] 0 0 (by decide)
  have Xxa:=zp true [37,59,62] [] 0 0 (by decide)
  have Xxb:=zb 38 4 (by decide)
  have Xxc:=zp false [27,51,63] [] 0 0 (by decide)
  have Xxd:=zp true [14,25,55] [] 0 0 (by decide)
  have Xxe:=zu 6 0 [2,14,38] (by decide)
  have Xxf:=zp true [25,31,59] [] 0 0 (by decide)
  have Xxg:=zp false [3,27,51] [] 0 0 (by decide)
  have Xxh:=zb 59 1 (by decide)
  have Xxi:=zp true [14,31,61] [] 0 0 (by decide)
  have Xxj:=zp true [26,31,35] [] 0 0 (by decide)
  have Xxk:=zp false [17,18,23] [] 0 0 (by decide)
  have Xxl:=zp true [14,38] [32] 0 1 (by decide)
  have Xxm:=zp true [14,61,62] [] 0 0 (by decide)
  have Xxn:=zp true [31,37,55] [] 0 0 (by decide)
  have Xxo:=zb 28 4 (by decide)
  have Xxp:=zp false [20,29,63] [] 0 0 (by decide)
  have Xxq:=zp true [59,61] [32] 0 1 (by decide)
  have Xxr:=zp true [21,55,61] [] 0 0 (by decide)
  have Xxs:=zp false [6,29] [40] 0 0 (by decide)
  have Xxt:=zb 44 1 (by decide)
  have Xxu:=zp false [29,54,63] [] 0 0 (by decide)
  have Xxv:=zp true [14,26,31] [] 0 0 (by decide)
  have Xxw:=zp true [25,35,61] [] 0 0 (by decide)
  have Xxx:=zp false [5,17,29] [] 0 0 (by decide)
  have Xxy:=zb 59 4 (by decide)
  have Xxz:=zp true [14,35,61] [] 0 0 (by decide)
  have XxA:=zp true [26,31,59] [] 0 0 (by decide)
  have XxB:=zp false [17,23,51] [] 0 0 (by decide)
  have XxC:=zp true [25,38] [32] 0 1 (by decide)
  have XxD:=zp true [19,21,59] [] 0 0 (by decide)
  have XxE:=zp true [31,38,55] [] 0 0 (by decide)
  have XxF:=zb 31 3 (by decide)
  have XxG:=zp false [23,29,63] [] 0 0 (by decide)
  have XxH:=zp true [14,21,26] [] 0 0 (by decide)
  have XxI:=zp true [25,26,55] [] 0 0 (by decide)
  have XxJ:=zp false [3,17,18] [] 0 0 (by decide)
  have XxK:=zp true [14,26,55] [] 0 0 (by decide)
  have XxL:=zp true [25,37,62] [] 0 0 (by decide)
  have XxM:=zp false [5,29,63] [] 0 0 (by decide)
  have XxN:=zb 61 4 (by decide)
  have XxO:=zp true [14,37,61] [] 0 0 (by decide)
  have XxP:=zp true [26,37,62] [] 0 0 (by decide)
  have XxQ:=zp false [17,29,53] [] 0 0 (by decide)
  have XxR:=zp true [31,35] [32] 0 1 (by decide)
  have XxS:=zp true [19,31,35] [] 0 0 (by decide)
  have XxT:=zp true [31,55,59] [] 0 0 (by decide)
  have XxU:=zp false [23,51,54] [] 0 0 (by decide)
  have XxV:=zp true [21,31,37] [] 0 0 (by decide)
  have XxW:=zp true [25,31,35] [] 0 0 (by decide)
  have XxX:=zp false [3,18,23] [] 0 0 (by decide)
  have XxY:=zb 55 3 (by decide)
  have XxZ:=zp true [14,31,37] [] 0 0 (by decide)
  have Xya:=zp true [25,55,59] [] 0 0 (by decide)
  have Xyb:=zb 62 1 (by decide)
  have Xyc:=zp true [14,55,61] [] 0 0 (by decide)
  have Xyd:=zp true [31,35,37] [] 0 0 (by decide)
  have Xye:=zb 25 1 (by decide)
  have Xyf:=zp false [18,23,51] [] 0 0 (by decide)
  have Xyg:=zp true [31,62] [16] 1 0 (by decide)
  have Xyh:=zp true [19,31,59] [] 0 0 (by decide)
  have Xyi:=zp true [31,59,62] [] 0 0 (by decide)
  have Xyj:=zb 38 0 (by decide)
  have Xyk:=zp false [24,29,57] [] 0 0 (by decide)
  have Xyl:=zp true [14,21,62] [] 0 0 (by decide)
  have Xym:=zp true [21,31,61] [] 0 0 (by decide)
  have Xyo:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xyt:=zs 1 (by decide)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u13 := (R u45 (R u29 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 (zu 40 1 [41,42,44] (by decide)) 106) 107) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xac:=bk43.2.2.1.1.2.1
  have Xae:=bk113.2.1.1.1.1
  have Xaj:=bk113.1.1.1.1.2.2
  have Xak:=bk65.2.1.2.2.1.2
  have Xal:=bk113.2.1.2.2.1
  have Xas:=bk113.2.1.1.1.2.2
  have Xau:=bk113.2.2.1.1.2.2
  have Xay:=bk113.1.2.1.2.2.1
  have XaB:=bk43.1.2.2.1.2.1
  have XaC:=bk113.2.2.1.2.2.2
  have XaH:=bk113.1.2.2.2.2.2
  have XaK:=bk45.2.1.1.1.1
  have XaM:=bk113.1.1.2.1.2.2
  have XaN:=bk65.2.1.2.2.2.1
  have XaO:=bk113.2.1.2.1.2.1
  have XaR:=bk109.2.1.2.1.1
  have XaT:=bk113.1.2.2.1.1
  have XaU:=bk43.1.1.2.1.2.2
  have XaV:=bk113.2.1.1.2.2.2
  have XaX:=bk113.2.2.1.1.2.1
  have Xbb:=bk113.1.2.2.2.2.1
  have Xbe:=bk43.1.2.1.2.2.2
  have Xbf:=bk113.2.2.1.2.2.1
  have Xbg:=bk43.2.1.1.2.2.2
  have Xbi:=bk113.1.1.1.2.1
  have Xbk:=bk113.1.2.1.2.1
  have Xbn:=bk45.1.2.2.1.2.1
  have Xbp:=bk113.1.1.2.1.2.1
  have Xbr:=bk113.2.1.2.1.1
  have Xbs:=bk43.1.2.1.2.1.1
  have Xbw:=bk113.1.2.2.1.2.1
  have Xby:=bk113.2.1.1.1.2.1
  have Xbz:=bk43.2.1.1.1.1
  have XbA:=bk113.2.2.1.1.1
  have XbC:=bk43.2.2.1.1.2.2
  have XbE:=bk113.1.2.2.2.1
  have XbF:=bk45.1.1.2.2.1
  have XbH:=bk43.1.2.1.2.2.1
  have XbI:=bk113.2.1.2.2.2.2
  have XbL:=bk113.1.1.1.2.2.1
  have XbM:=bk65.2.1.2.2.1.1
  have XbN:=bk113.2.1.2.1.2.2
  have XbQ:=bk45.1.2.1.2.2.1
  have XbS:=bk113.1.1.2.2.2.2
  have XbT:=bk113.2.1.1.2.1
  have XbV:=bk113.2.2.1.2.1
  have XbY:=bk45.2.1.2.1.2.1
  have Xca:=bk113.1.2.1.2.2.2
  have Xcd:=bk43.1.2.2.2.1.1
  have Xce:=bk113.2.2.2.1.1
  have Xcg:=bk43.2.2.1.2.1.1
  have Xci:=bk113.1.2.2.1.2.2
  have Xcl:=bk43.2.1.1.2.1.2
  have XcL:=bk65.1.2.2.2.1.1
  have XcP:=bk65.1.2.2.2.1.2
  have XcV:=bk1.2.2.1.2.1.2
  have XcX:=bk43.1.1.1.2.2.1
  have Xdd:=bk65.2.2.2.2.2.2
  have Xdr:=bk65.1.2.1.1.2.1
  have Xdv:=bk65.1.2.2.2.2.1
  have XdJ:=bk65.2.2.2.2.1.2
  have XdW:=bk65.2.1.1.1.2.1
  have Xea:=bk65.1.2.2.2.2.2
  have Xet:=bk65.1.2.2.1.2.2
  have XeB:=bk65.2.1.1.1.2.2
  have XeF:=bk65.2.1.1.1.1
  have XeS:=bk107.2.2.2.1.2.1
  have XeT:=bk65.1.1.1.1.1
  have XeV:=bk109.2.2.2.1.1
  have Xfb:=bk65.1.1.2.2.1.2
  have Xfk:=bk43.2.2.2.2.2.1
  have Xfn:=bk65.1.1.1.1.2.1
  have Xfu:=bk107.2.2.2.2.2.2
  have Xfv:=bk65.1.1.1.1.2.2
  have Xfx:=bk109.2.2.2.2.2.2
  have XfD:=bk65.1.1.2.2.2.2
  have XfO:=bk107.2.2.2.2.1.1
  have XfR:=bk65.1.1.1.2.1
  have XfT:=bk109.2.2.2.1.2.2
  have XfX:=bk107.2.2.2.2.2.1
  have XfY:=bk65.1.1.2.1.2.2
  have Xga:=bk109.2.2.2.2.2.1
  have Xgg:=bk65.1.2.1.1.1
  have Xgk:=bk43.2.2.2.2.1.2
  have Xgr:=bk107.2.2.2.2.1.2
  have Xgu:=bk65.1.1.1.2.2.1
  have Xgw:=bk109.2.2.2.1.2.1
  have XgC:=bk65.1.1.2.2.2.1
  have XgM:=bk113.2.2.2.1.2.1
  have XgN:=bk43.2.2.2.1.2.1
  have XgU:=bk107.2.2.2.1.2.2
  have XgV:=bk45.2.2.2.2.1.1
  have Xha:=bk49.2.2.1.2.1
  have Xhe:=bk107.2.1.1.1.2.2
  have Xhm:=bk45.1.2.2.2.1
  have Xhp:=bk49.1.2.2.2.2.1
  have Xhq:=bk65.1.2.1.2.2.2
  have XhI:=bk43.1.2.2.2.1.2
  have XhM:=bk107.2.2.1.1.2.2
  have XhO:=bk107.1.1.2.2.2.1
  have XhS:=bk65.2.2.1.1.2.1
  have XhW:=bk107.2.1.1.2.1.2
  have XhY:=bk113.1.1.2.2.2.1
  have Xig:=bk1.2.1.2.2.1.1
  have Xin:=bk45.2.2.1.1.2.2
  have Xiq:=bk113.2.1.1.2.2.1
  have Xiw:=bk43.1.2.2.1.2.2
  have Xix:=bk1.1.2.2.2.2.2
  have Xiz:=bk45.2.2.2.2.2.2
  have XiF:=bk65.2.2.2.1.1
  have XiJ:=bk107.1.1.2.1.2.1
  have XiK:=bk43.2.1.2.2.2.2
  have XiN:=bk49.1.2.1.2.2.2
  have XiP:=bk109.1.1.2.1.1
  have XiQ:=bk113.2.1.2.2.2.1
  have XiU:=bk109.1.1.1.1.2
  have XiV:=bk109.1.2.2.2.1
  have XiW:=bk1.2.1.2.1.1
  have Xjc:=bk49.2.2.2.1.1
  have Xjj:=bk65.2.2.2.2.1.1
  have Xjp:=bk49.2.2.1.1.2.2
  have Xjt:=bk43.2.2.2.1.2.2
  have Xjv:=bk49.1.2.2.2.1
  have Xjy:=bk109.1.1.2.2.2.1
  have XjE:=bk109.2.1.1.2.2.2
  have XjJ:=bk65.2.1.1.2.2.2
  have XjO:=bk113.2.2.2.2.1.2
  have XjQ:=bk43.2.2.1.2.1.2
  have XjR:=bk107.1.1.2.1.2.2
  have XjX:=bk107.1.2.2.2.2.2
  have Xkh:=bk1.2.2.1.1.2.2
  have Xkl:=bk107.2.1.1.2.1.1
  have Xkn:=bk113.1.1.2.1.1
  have Xks:=bk43.2.2.1.2.2.1
  have Xkv:=bk49.1.2.1.1.2.2
  have Xkw:=bk65.1.2.2.1.1
  have XkM:=bk107.2.2.1.2.1.1
  have XkO:=bk107.1.2.1.1.1
  have XkS:=bk65.2.2.1.1.2.2
  have XkX:=bk113.1.2.1.1.2.2
  have Xla:=bk45.1.1.2.2.2.2
  have Xlf:=bk1.2.1.2.2.1.2
  have Xlk:=bk43.1.2.1.2.1.2
  have Xlt:=bk65.2.2.2.2.2.1
  have Xlv:=bk43.1.2.2.1.1
  have Xlx:=bk1.2.1.1.1.1
  have XlE:=bk65.2.1.2.2.2.2
  have XlI:=bk107.1.1.1.2.1.2
  have XlM:=bk49.1.2.2.1.1
  have XlP:=bk109.1.1.2.2.1
  have XlV:=bk109.2.1.1.1.1
  have XlY:=bk1.2.1.2.1.2.1
  have Xme:=bk113.2.2.2.1.2.2
  have Xmi:=bk43.1.1.2.2.2.2
  have Xms:=bk49.2.2.1.1.1
  have XmA:=bk49.1.2.2.1.2.2
  have XmG:=bk109.2.1.1.1.2
  have XmK:=bk49.2.1.2.1.2.1
  have XmL:=bk65.2.1.2.1.1
  have XmQ:=bk113.2.2.2.2.2.2
  have XmT:=bk107.1.1.2.2.1.2
  have XmY:=bk107.1.2.2.2.1.2
  have Xnb:=bk113.1.1.1.1.2.1
  have Xnh:=bk1.2.2.1.2.1.1
  have Xnm:=bk107.1.2.1.2.2.2
  have Xnp:=bk113.1.2.1.1.1
  have Xnw:=bk45.2.1.1.2.2.1
  have XnN:=bk1.1.2.2.2.1.2
  have XnP:=bk107.2.2.1.1.2.1
  have XnQ:=bk45.2.2.2.1.2.1
  have XnT:=bk65.2.2.1.2.1.1
  have Xoa:=bk113.1.2.1.1.2.1
  have Xod:=bk45.1.2.1.1.1
  have Xoi:=bk107.2.2.2.1.1
  have Xoj:=bk1.2.1.2.2.2.1
  have Xoz:=bk43.2.1.1.1.2.2
  have XoH:=bk65.2.2.1.1.1
  have XoL:=bk107.1.1.1.2.2.1
  have XoP:=bk49.1.2.1.2.2.1
  have XoR:=bk109.1.1.2.1.2
  have XoY:=bk109.1.2.2.1.2
  have XoZ:=bk107.2.2.1.2.2.1
  have Xpa:=bk1.2.1.1.2.2.1
  have Xpg:=bk113.2.2.2.2.1.1
  have Xpl:=bk43.1.2.1.1.1
  have Xpu:=bk49.2.1.2.2.2.2
  have XpB:=bk43.2.2.2.1.1
  have XpE:=bk49.1.2.2.1.2.1
  have XpN:=bk109.1.2.1.2.1
  have XpQ:=bk49.2.1.2.1.1
  have XpS:=bk65.2.1.2.1.2.1
  have Xqa:=bk107.1.1.2.2.1.1
  have Xqf:=bk107.2.1.1.1.1
  have Xqp:=bk65.2.2.1.2.1.2
  have Xqt:=bk107.1.2.1.2.2.1
  have XqA:=bk45.1.2.2.1.1
  have XqG:=bk43.1.2.1.1.2.2
  have XqJ:=bk45.2.2.1.1.1
  have XqR:=bk1.2.2.2.2.1.2
  have XqU:=bk1.1.2.2.2.2.1
  have Xrc:=bk65.2.2.1.2.2.2
  have Xrg:=bk107.1.1.2.1.1
  have Xri:=bk43.2.1.2.2.2.1
  have Xrr:=bk109.1.1.1.2.1
  have Xrt:=bk109.1.2.2.2.2.2
  have Xru:=bk107.2.2.1.2.2.2
  have Xrv:=bk1.2.1.2.1.2.2
  have XrI:=bk43.2.1.1.2.1.1
  have XrL:=bk49.1.1.1.1.2.2
  have XrU:=bk107.1.1.1.2.2.2
  have XrW:=bk49.1.2.1.2.1
  have XrY:=bk109.1.1.2.2.2.2
  have Xse:=bk109.2.1.1.2.1
  have Xsi:=bk65.2.1.2.1.2.2
  have Xso:=bk109.2.1.2.1.2
  have XsA:=bk113.1.1.1.2.2.2
  have XsK:=bk107.2.1.1.2.2.2
  have XsL:=bk43.2.2.2.2.2.2
  have XsO:=bk49.1.2.2.2.2.2
  have XsP:=bk65.1.2.2.1.2.1
  have XsW:=bk109.1.2.1.1.2
  have XsZ:=bk49.2.1.1.2.2.2
  have Xta:=bk65.2.1.1.2.1.2
  have Xtg:=bk43.1.2.2.2.2.1
  have Xtk:=bk107.1.1.2.2.2.2
  have Xto:=bk107.1.2.2.2.1.1
  have Xtq:=bk113.1.1.2.2.1
  by_cases h112 : (∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
    have u108 := (R u112 (R u107 (R u106 (zu 43 1 [42,41,47] (by decide)) 106) 107) 112)
    have u110 := (R u112 (R u109 (R u106 (zu 45 1 [44,47,41] (by decide)) 106) 109) 112)
    have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
    have u104 := (R (R u112 (R (R (R (zl 47 1 [46,45,43,39,63] (by decide)) u108 108) u110 110) u111 111) 112) u128 128)
    have u80 := (R (R u112 (R (R (R (zl 47 1 [46,45,43,63,15] (by decide)) u108 108) u110 110) u111 111) 112) u128 128)
    have u71 := (R u104 (R u80 (R u72 XeJ 72) 80) 104)
    have u70 := (R u104 (R u80 (R u72 XeK 72) 80) 104)
    have u68 := (R u104 (R u80 (R u72 XeL 72) 80) 104)
    have u79 := (R u112 (R u80 (R u72 (zu 15 1 [14,7,47] (by decide)) 72) 80) 112)
    have u96 := (R u112 (R u80 (R u72 (zu 15 1 [7,31,47] (by decide)) 72) 80) 112)
    have u40 := (R u104 XeM 104)
    have u103 := (R u112 (R u104 (R u72 (zu 39 1 [38,47,7] (by decide)) 72) 104) 112)
    have u102 := (R u112 (R u104 (R u72 (zu 39 1 [37,47,7] (by decide)) 72) 104) 112)
    have u100 := (R u112 (R u104 (R u72 (zu 39 1 [35,47,7] (by decide)) 72) 104) 112)
    have u120 := (R u112 (R u104 (R u72 (zu 39 1 [47,55,7] (by decide)) 72) 104) 112)
    have good : Claims4 f s10704 := ⟨⟨⟨⟨⟨(R u1 XeN 1),(zu 53 0 [55,49,37] (by decide)),(R Xtt u96 96),(R u1 XeN 1)⟩,⟨Xcn,(R u45 (R u29 XeO 29) 45),(R Xtu u96 96),Xcn⟩,⟨(R u12 Xco 12),Xtv,(R (R (R Xtw u30 30) u64 64) u128 128),(R u12 Xco 12)⟩,⟨(R u43 Xaa 43),(R Xtx u79 79),(R u43 Xaa 43),(R u43 Xaa 43)⟩⟩,⟨⟨(R u12 Xcp 12),(R (R (R XeP u87 87) u103 103) u120 120),(R (R Xty u96 96) u102 102),(R u12 Xcp 12)⟩,⟨Xcq,(R (R XeQ u110 110) u128 128),(R Xtz u68 68),Xcq⟩,⟨(R Xab u96 96),XtA,(R Xab u96 96),(R Xab u96 96)⟩,⟨(R u45 Xac 45),(R (R (R XtB u79 79) u96 96) u103 103),(R u45 Xac 45),(R u45 Xac 45)⟩⟩,⟨⟨(R u43 (R u12 Xcr 12) 43),(R u106 XeR 106),(R XtC u120 120),(R u43 (R u12 Xcr 12) 43)⟩,⟨(R u23 Xcs 23),(zb 11 3 (by decide)),(R XtD u30 30),(R u23 Xcs 23)⟩,⟨(R (R (R (R Xad u16 16) u30 30) u31 31) u64 64),XtE,(R (R (R (R Xad u16 16) u30 30) u31 31) u64 64),(R (R (R (R Xad u16 16) u30 30) u31 31) u64 64)⟩,⟨Xae,(R (R XtF u79 79) u120 120),Xae,Xae⟩⟩,⟨⟨Xct,XeS,(R (R (R XtG u96 96) u100 100) u120 120),Xct⟩,⟨Xcu,XtH,(R (R (R XtI u30 30) u64 64) u128 128),Xcu⟩,⟨(R Xaf u40 40),(R XtJ u103 103),(R Xaf u40 40),(R Xaf u40 40)⟩,⟨Xag,(R XtK u96 96),Xag,Xag⟩⟩⟩,⟨⟨⟨XeT,XeU,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u103 103) u120 120),XeT⟩,⟨Xcv,XeV,(R XtL u102 102),Xcv⟩,⟨(R u12 Xcw 12),XtM,(R (R (R (R XtN u30 30) u31 31) u64 64) u128 128),(R u12 Xcw 12)⟩,⟨(R u43 (R u12 Xah 12) 43),(R XtO u79 79),(R u43 (R u12 Xah 12) 43),(R u43 (R u12 Xah 12) 43)⟩⟩,⟨⟨(R u23 Xcx 23),XeW,(R XtP u96 96),(R u23 Xcx 23)⟩,⟨Xcy,(R (R XeX u31 31) u64 64),(R (R (R XtQ u64 64) u68 68) u128 128),Xcy⟩,⟨(R (R (R u29 (R Xai u13 13) 29) u30 30) u31 31),XtR,(R (R (R u29 (R Xai u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Xai u13 13) 29) u30 30) u31 31)⟩,⟨Xaj,(R (R XtS u79 79) u96 96),Xaj,Xaj⟩⟩,⟨⟨(R (R u12 Xcz 12) u16 16),(R u106 XeY 106),(R (R XtT u96 96) u102 102),(R (R u12 Xcz 12) u16 16)⟩,⟨XcA,XeZ,XtU,XcA⟩,⟨(R u113 Xak 113),(R XtV u79 79),(R u113 Xak 113),(R u113 Xak 113)⟩,⟨Xal,XtW,Xal,Xal⟩⟩,⟨⟨(R XcB u87 87),(R Xfa u64 64),(R (R XtX u96 96) u102 102),(R XcB u87 87)⟩,⟨XcC,XtY,XtZ,XcC⟩,⟨(R Xam u40 40),(R Xua u79 79),(R Xam u40 40),(R Xam u40 40)⟩,⟨(R (R Xan u100 100) u120 120),Xub,(R (R Xan u100 100) u120 120),(R (R Xan u100 100) u120 120)⟩⟩⟩,⟨⟨⟨Xfb,(R (R Xfc u102 102) u120 120),(R Xuc u120 120),Xfb⟩,⟨(R (R XcD u68 68) u88 88),(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64),(R (zp false [29,53] [40] 0 0 (by decide)) u30 30),(R (R XcD u68 68) u88 88)⟩,⟨(R u12 XcE 12),Xud,(R (R (R Xue u31 31) u64 64) u128 128),(R u12 XcE 12)⟩,⟨(R u45 (R Xao u13 13) 45),(R (R Xuf u79 79) u100 100),(R u45 (R Xao u13 13) 45),(R u45 (R Xao u13 13) 45)⟩⟩,⟨⟨XcF,(R (zl 55 0 [54,53,51,63,23] (by decide)) u64 64),(R (R Xug u102 102) u120 120),XcF⟩,⟨(R (R XcG u70 70) u88 88),(R (R Xfd u111 111) u128 128),(R (R Xuh u30 30) u70 70),(R (R XcG u70 70) u88 88)⟩,⟨(R (R (R Xap u78 78) u93 93) u96 96),Xui,(R (R (R Xap u78 78) u93 93) u96 96),(R (R (R Xap u78 78) u93 93) u96 96)⟩,⟨(R u113 Xaq 113),(R (R Xuj u79 79) u100 100),(R u113 Xaq 113),(R u113 Xaq 113)⟩⟩,⟨⟨(R (R (R u14 (R XcH u13 13) 14) u16 16) u30 30),Xfe,(R Xuk u96 96),(R (R (R u14 (R XcH u13 13) 14) u16 16) u30 30)⟩,⟨(R XcI u93 93),Xff,(R (R (R Xul u64 64) u88 88) u128 128),(R XcI u93 93)⟩,⟨(R (R Xar u100 100) u102 102),(zp true [25,61] [16] 0 0 (by decide)),(R (R Xar u100 100) u102 102),(R (R Xar u100 100) u102 102)⟩,⟨Xas,Xum,Xas,Xas⟩⟩,⟨⟨XcJ,Xfg,(R (R Xun u96 96) u103 103),XcJ⟩,⟨XcK,XgZ,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u31 31) u88 88),XcK⟩,⟨(R (R (R u106 (R Xat u105 105) 106) u108 108) u110 110),(R (R Xuo u79 79) u96 96),(R (R (R u106 (R Xat u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Xat u105 105) 106) u108 108) u110 110)⟩,⟨Xau,Xup,Xau,Xau⟩⟩⟩,⟨⟨⟨XcL,(R u23 Xfh 23),Xuq,XcL⟩,⟨(R (R XcM u87 87) u93 93),(R (R Xfi u30 30) u64 64),(R (R Xur u68 68) u88 88),(R (R XcM u87 87) u93 93)⟩,⟨Xav,Xus,Xav,Xav⟩,⟨(R u45 (R u14 Xaw 14) 45),(R Xut u79 79),(R u45 (R u14 Xaw 14) 45),(R u45 (R u14 Xaw 14) 45)⟩⟩,⟨⟨(R u106 XcN 106),(R Xfj u105 105),(R (R Xuu u103 103) u120 120),(R u106 XcN 106)⟩,⟨(R u23 XcO 23),XgZ,(R (R (R Xuv u30 30) u71 71) u88 88),(R u23 XcO 23)⟩,⟨(R (R (R (R Xax u79 79) u87 87) u93 93) u96 96),Xuw,(R (R (R (R Xax u79 79) u87 87) u93 93) u96 96),(R (R (R (R Xax u79 79) u87 87) u93 93) u96 96)⟩,⟨Xay,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u79 79) u102 102),Xay,Xay⟩⟩,⟨⟨(R u113 XcP 113),Xfk,(R Xux u120 120),(R u113 XcP 113)⟩,⟨XcQ,Xfl,(R Xuy u30 30),XcQ⟩,⟨Xaz,(R (R Xuz u96 96) u103 103),Xaz,Xaz⟩,⟨XaA,(R (R XuA u96 96) u102 102),XaA,XaA⟩⟩,⟨⟨XcR,(R (R Xfm u108 108) u128 128),(R (R XuB u96 96) u120 120),XcR⟩,⟨XcS,XuC,(R (R (R XuD u64 64) u88 88) u128 128),XcS⟩,⟨XaB,(R (R XuE u79 79) u120 120),XaB,XaB⟩,⟨XaC,(R (R XuF u96 96) u103 103),XaC,XaC⟩⟩⟩⟩,⟨⟨⟨⟨Xfn,Xfo,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u100 100) u120 120),Xfn⟩,⟨XcT,(R u45 (R u29 Xfp 29) 45),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u102 102) u103 103),XcT⟩,⟨(R u12 XcU 12),XuG,(R (zp false [27,29,51] [] 0 0 (by decide)) u30 30),(R u12 XcU 12)⟩,⟨(R (R (R u107 (R XaD u105 105) 107) u108 108) u111 111),(R (R XuH u79 79) u96 96),(R (R (R u107 (R XaD u105 105) 107) u108 108) u111 111),(R (R (R u107 (R XaD u105 105) 107) u108 108) u111 111)⟩⟩,⟨⟨XcV,(R (R (R Xfq u87 87) u103 103) u120 120),(R (R XuI u96 96) u103 103),XcV⟩,⟨XcW,Xfr,(R (R XuJ u68 68) u88 88),XcW⟩,⟨(R (R XaE u76 76) u96 96),XuK,(R (R XaE u76 76) u96 96),(R (R XaE u76 76) u96 96)⟩,⟨(R u49 XaF 49),(R (R (R XuL u79 79) u96 96) u120 120),(R u49 XaF 49),(R u49 XaF 49)⟩⟩,⟨⟨XcX,Xfs,(R XuM u120 120),XcX⟩,⟨(R u23 XcY 23),Xft,(R XuN u30 30),(R u23 XcY 23)⟩,⟨(R (R (R XaG u16 16) u31 31) u64 64),XuO,(R (R (R XaG u16 16) u31 31) u64 64),(R (R (R XaG u16 16) u31 31) u64 64)⟩,⟨XaH,(R XuP u79 79),XaH,XaH⟩⟩,⟨⟨XcZ,Xfu,(R (R XuQ u96 96) u100 100),XcZ⟩,⟨Xda,XuR,(R (R XuS u30 30) u88 88),Xda⟩,⟨(R XaI u40 40),(R XuT u103 103),(R XaI u40 40),(R XaI u40 40)⟩,⟨XaJ,(R XuU u96 96),XaJ,XaJ⟩⟩⟩,⟨⟨⟨Xfv,(R (R Xfw u102 102) u120 120),(R XuV u103 103),Xfv⟩,⟨Xdb,Xfx,(R XuW u120 120),Xdb⟩,⟨Xdc,XuX,(R (R (R XuY u30 30) u64 64) u128 128),Xdc⟩,⟨XaK,(R XuZ u79 79),XaK,XaK⟩⟩,⟨⟨Xdd,Xfy,(R Xva u96 96),Xdd⟩,⟨Xde,(R Xfz u31 31),(R (R (R (R Xvb u30 30) u64 64) u68 68) u128 128),Xde⟩,⟨XaL,Xvc,XaL,XaL⟩,⟨XaM,(R (R (R (zp true [14,35,37] [] 0 0 (by decide)) u79 79) u100 100) u102 102),XaM,XaM⟩⟩,⟨⟨(R (R u12 Xdf 12) u16 16),(R u106 XfA 106),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u96 96) u103 103),(R (R u12 Xdf 12) u16 16)⟩,⟨Xdg,XfB,(R Xvd u30 30),Xdg⟩,⟨(R u113 XaN 113),Xve,(R u113 XaN 113),(R u113 XaN 113)⟩,⟨XaO,(R Xvf u96 96),XaO,XaO⟩⟩,⟨⟨(R Xdh u87 87),(R XfC u64 64),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u102 102),(R Xdh u87 87)⟩,⟨Xdi,Xvg,(R (R (R Xvh u64 64) u88 88) u128 128),Xdi⟩,⟨(R XaP u40 40),(R (R Xvi u79 79) u96 96),(R XaP u40 40),(R XaP u40 40)⟩,⟨(R (R XaQ u100 100) u120 120),Xvj,(R (R XaQ u100 100) u120 120),(R (R XaQ u100 100) u120 120)⟩⟩⟩,⟨⟨⟨XfD,XfE,Xvk,XfD⟩,⟨(R (R Xdj u68 68) u88 88),(R (R XfF u30 30) u64 64),(R (R (R Xvl u30 30) u64 64) u128 128),(R (R Xdj u68 68) u88 88)⟩,⟨(R u12 Xdk 12),Xvm,(R (R Xvn u64 64) u128 128),(R u12 Xdk 12)⟩,⟨XaR,(R (R Xvo u79 79) u102 102),XaR,XaR⟩⟩,⟨⟨(R u14 (R u12 Xdl 12) 14),(R (zl 55 0 [54,53,51,39,23] (by decide)) u40 40),(R Xvp u102 102),(R u14 (R u12 Xdl 12) 14)⟩,⟨(R (R Xdm u70 70) u88 88),(R (R XfG u111 111) u128 128),(R (R (R Xvq u30 30) u70 70) u88 88),(R (R Xdm u70 70) u88 88)⟩,⟨(R (R XaS u78 78) u96 96),Xvr,(R (R XaS u78 78) u96 96),(R (R XaS u78 78) u96 96)⟩,⟨XaT,(R (R (R (zp true [14,37,55] [] 0 0 (by decide)) u79 79) u102 102) u120 120),XaT,XaT⟩⟩,⟨⟨(R (R (R Xdn u13 13) u16 16) u31 31),XfH,(R (R Xvs u100 100) u120 120),(R (R (R Xdn u13 13) u16 16) u31 31)⟩,⟨Xdo,XfI,(R Xvt u30 30),Xdo⟩,⟨XaU,(zp true [25,61] [32] 0 0 (by decide)),XaU,XaU⟩,⟨XaV,(R Xvu u96 96),XaV,XaV⟩⟩,⟨⟨Xdp,(R (R XfJ u108 108) u128 128),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u103 103),Xdp⟩,⟨Xdq,Xvv,(R (R Xvw u31 31) u88 88),Xdq⟩,⟨(R (R (R u106 (R XaW u105 105) 106) u108 108) u110 110),(R (R Xvx u79 79) u100 100),(R (R (R u106 (R XaW u105 105) 106) u108 108) u110 110),(R (R (R u106 (R XaW u105 105) 106) u108 108) u110 110)⟩,⟨XaX,Xvy,XaX,XaX⟩⟩⟩,⟨⟨⟨Xdr,(R u23 XfK 23),Xvz,Xdr⟩,⟨Xds,(R (R XfL u110 110) u128 128),(R XvA u68 68),Xds⟩,⟨XaY,XvB,XaY,XaY⟩,⟨(R u45 (R u14 XaZ 14) 45),(R XvC u79 79),(R u45 (R u14 XaZ 14) 45),(R u45 (R u14 XaZ 14) 45)⟩⟩,⟨⟨(R (R Xdt u76 76) u78 78),XfM,(R XvD u103 103),(R (R Xdt u76 76) u78 78)⟩,⟨(R u23 Xdu 23),XfN,(R (R (R (R XvE u30 30) u64 64) u71 71) u128 128),(R u23 Xdu 23)⟩,⟨(R (R (R Xba u16 16) u30 30) u31 31),XvF,(R (R (R Xba u16 16) u30 30) u31 31),(R (R (R Xba u16 16) u30 30) u31 31)⟩,⟨Xbb,(R (R (R (zp true [14,38,55] [] 0 0 (by decide)) u79 79) u103 103) u120 120),Xbb,Xbb⟩⟩,⟨⟨(R u113 Xdv 113),XfO,(R XvG u120 120),(R u113 Xdv 113)⟩,⟨(R Xdw u30 30),XfP,(R (R (R XvH u30 30) u64 64) u128 128),(R Xdw u30 30)⟩,⟨(R Xbc u40 40),(R (R XvI u96 96) u120 120),(R Xbc u40 40),(R Xbc u40 40)⟩,⟨Xbd,(R (R XvJ u96 96) u103 103),Xbd,Xbd⟩⟩,⟨⟨Xdx,(R (R XfQ u108 108) u128 128),(R (R XvK u96 96) u120 120),Xdx⟩,⟨Xdy,XvL,(R (R (R XvM u64 64) u88 88) u128 128),Xdy⟩,⟨Xbe,(R XvN u79 79),Xbe,Xbe⟩,⟨Xbf,(R (R XvO u96 96) u120 120),Xbf,Xbf⟩⟩⟩⟩,⟨⟨⟨⟨XfR,XfS,(R XvP u100 100),XfR⟩,⟨Xdz,XfT,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u120 120),Xdz⟩,⟨(R u12 XdA 12),XvQ,(R (R (R XvR u30 30) u64 64) u128 128),(R u12 XdA 12)⟩,⟨Xbg,(R (R XvS u79 79) u100 100),Xbg,Xbg⟩⟩,⟨⟨(R u14 XdB 14),(R (R (R XfU u87 87) u103 103) u120 120),(R (R XvT u96 96) u120 120),(R u14 XdB 14)⟩,⟨XdC,(R (R XfV u31 31) u64 64),(R (R (R (R XvU u64 64) u68 68) u88 88) u128 128),XdC⟩,⟨(R (R Xbh u76 76) u96 96),XvV,(R (R Xbh u76 76) u96 96),(R (R Xbh u76 76) u96 96)⟩,⟨Xbi,(R (R XvW u79 79) u96 96),Xbi,Xbi⟩⟩,⟨⟨(R (R u12 XdD 12) u16 16),(R u106 XfW 106),XvX,(R (R u12 XdD 12) u16 16)⟩,⟨(R u23 XdE 23),(zb 11 5 (by decide)),(R XvY u30 30),(R u23 XdE 23)⟩,⟨(R (R (R Xbj u16 16) u30 30) u64 64),XvZ,(R (R (R Xbj u16 16) u30 30) u64 64),(R (R (R Xbj u16 16) u30 30) u64 64)⟩,⟨Xbk,(R Xwa u79 79),Xbk,Xbk⟩⟩,⟨⟨XdF,XfX,(R (R Xwb u96 96) u100 100),XdF⟩,⟨XdG,Xwc,(R Xwd u30 30),XdG⟩,⟨(R Xbl u40 40),(R Xwe u103 103),(R Xbl u40 40),(R Xbl u40 40)⟩,⟨(R (R Xbm u100 100) u120 120),(R Xwf u96 96),(R (R Xbm u100 100) u120 120),(R (R Xbm u100 100) u120 120)⟩⟩⟩,⟨⟨⟨XfY,(R (R XfZ u102 102) u120 120),(R Xwg u120 120),XfY⟩,⟨(R (R XdH u68 68) u88 88),Xga,(R Xwh u120 120),(R (R XdH u68 68) u88 88)⟩,⟨(R u12 XdI 12),Xwi,(R (R (R Xwj u30 30) u64 64) u128 128),(R u12 XdI 12)⟩,⟨Xbn,(R Xwk u79 79),Xbn,Xbn⟩⟩,⟨⟨XdJ,Xgb,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u100 100) u120 120),XdJ⟩,⟨XdK,Xgc,(R (R (R Xwl u64 64) u68 68) u128 128),XdK⟩,⟨(R (R (R Xbo u78 78) u93 93) u96 96),(zb 59 3 (by decide)),(R (R (R Xbo u78 78) u93 93) u96 96),(R (R (R Xbo u78 78) u93 93) u96 96)⟩,⟨Xbp,(R (R (R Xwm u79 79) u100 100) u120 120),Xbp,Xbp⟩⟩,⟨⟨(R (R (R XdL u78 78) u79 79) u93 93),(R u106 Xgd 106),(R (R Xwn u96 96) u120 120),(R (R (R XdL u78 78) u79 79) u93 93)⟩,⟨(R u29 XdM 29),Xge,(R (R Xwo u30 30) u88 88),(R u29 XdM 29)⟩,⟨Xbq,Xwp,Xbq,Xbq⟩,⟨Xbr,(R Xwq u120 120),Xbr,Xbr⟩⟩,⟨⟨(R XdN u87 87),(R Xgf u64 64),(R (R Xwr u96 96) u102 102),(R XdN u87 87)⟩,⟨(R XdO u31 31),Xws,(R (R Xwt u30 30) u88 88),(R XdO u31 31)⟩,⟨(R u45 Xbs 45),(R Xwu u79 79),(R u45 Xbs 45),(R u45 Xbs 45)⟩,⟨Xha,(R Xwv u96 96),Xha,Xha⟩⟩⟩,⟨⟨⟨Xgg,(zu 54 0 [55,50,38] (by decide)),(R Xww u96 96),Xgg⟩,⟨(R u29 (R u23 XdP 23) 29),(R (R Xgh u30 30) u64 64),(R (R (zp false [51,63] [40] 0 0 (by decide)) u64 64) u128 128),(R u29 (R u23 XdP 23) 29)⟩,⟨(R u12 Xbt 12),Xwx,(R u12 Xbt 12),(R u12 Xbt 12)⟩,⟨(R (R (R u109 (R Xbu u105 105) 109) u110 110) u111 111),(R (R Xwy u79 79) u103 103),(R (R (R u109 (R Xbu u105 105) 109) u110 110) u111 111),(R (R (R u109 (R Xbu u105 105) 109) u110 110) u111 111)⟩⟩,⟨⟨(R u14 (R u12 XdQ 12) 14),(R (R Xgi u40 40) u64 64),(R Xwz u102 102),(R u14 (R u12 XdQ 12) 14)⟩,⟨(R XdR u70 70),Xgj,(R (R XwA u30 30) u70 70),(R XdR u70 70)⟩,⟨(R (R (R (R Xbv u79 79) u87 87) u93 93) u96 96),XwB,(R (R (R (R Xbv u79 79) u87 87) u93 93) u96 96),(R (R (R (R Xbv u79 79) u87 87) u93 93) u96 96)⟩,⟨Xbw,(R (R XwC u79 79) u102 102),Xbw,Xbw⟩⟩,⟨⟨(R (R (R XdS u13 13) u16 16) u31 31),Xgk,(R (R XwD u102 102) u120 120),(R (R (R XdS u13 13) u16 16) u31 31)⟩,⟨XdT,Xgl,(R (R XwE u64 64) u128 128),XdT⟩,⟨(R (R Xbx u100 100) u103 103),(R XwF u103 103),(R (R Xbx u100 100) u103 103),(R (R Xbx u100 100) u103 103)⟩,⟨Xby,(R (zp true [19,25,55] [] 0 0 (by decide)) u120 120),Xby,Xby⟩⟩,⟨⟨XdU,(R (R Xgm u108 108) u128 128),(R (R XwG u96 96) u103 103),XdU⟩,⟨XdV,(zb 35 3 (by decide)),(R (R XwH u31 31) u88 88),XdV⟩,⟨Xbz,(R (R XwI u79 79) u102 102),Xbz,Xbz⟩,⟨XbA,(R (R XwJ u96 96) u100 100),XbA,XbA⟩⟩⟩,⟨⟨⟨XdW,(R u23 Xgn 23),XwK,XdW⟩,⟨XdX,(R (R Xgo u110 110) u128 128),(R (R (R XwL u64 64) u68 68) u128 128),XdX⟩,⟨XbB,XwM,XbB,XbB⟩,⟨(R u45 XbC 45),(R (R (R XwN u79 79) u96 96) u100 100),(R u45 XbC 45),(R u45 XbC 45)⟩⟩,⟨⟨XdY,Xgp,(R XwO u103 103),XdY⟩,⟨(R u23 XdZ 23),Xgq,(R XwP u71 71),(R u23 XdZ 23)⟩,⟨(R (R (R XbD u30 30) u31 31) u64 64),XwQ,(R (R (R XbD u30 30) u31 31) u64 64),(R (R (R XbD u30 30) u31 31) u64 64)⟩,⟨XbE,(R (R XwR u79 79) u120 120),XbE,XbE⟩⟩,⟨⟨(R u113 Xea 113),Xgr,(R XwS u120 120),(R u113 Xea 113)⟩,⟨Xeb,Xgs,(R (R XwT u30 30) u88 88),Xeb⟩,⟨XbF,(R XwU u96 96),XbF,XbF⟩,⟨XbG,(R (R XwV u96 96) u120 120),XbG,XbG⟩⟩,⟨⟨Xec,Xgt,(R XwW u96 96),Xec⟩,⟨Xed,(zb 37 3 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),Xed⟩,⟨XbH,(R XwX u79 79),XbH,XbH⟩,⟨XbI,(R XwY u96 96),XbI,XbI⟩⟩⟩⟩,⟨⟨⟨⟨Xgu,Xgv,(R XwZ u102 102),Xgu⟩,⟨Xee,Xgw,(R Xxa u102 102),Xee⟩,⟨(R u12 Xef 12),Xxb,(R (R Xxc u64 64) u128 128),(R u12 Xef 12)⟩,⟨(R u43 (R u12 XbJ 12) 43),(R (R Xxd u79 79) u120 120),(R u43 (R u12 XbJ 12) 43),(R u43 (R u12 XbJ 12) 43)⟩⟩,⟨⟨Xxe,Xgx,(R Xxf u96 96),Xxe⟩,⟨Xeg,(R (R Xgy u31 31) u64 64),(R Xxg u68 68),Xeg⟩,⟨(R (R (R u29 (R XbK u13 13) 29) u30 30) u31 31),Xxh,(R (R (R u29 (R XbK u13 13) 29) u30 30) u31 31),(R (R (R u29 (R XbK u13 13) 29) u30 30) u31 31)⟩,⟨XbL,(R (R Xxi u79 79) u96 96),XbL,XbL⟩⟩,⟨⟨(R (R u12 Xeh 12) u16 16),Xgz,(R (R Xxj u96 96) u100 100),(R (R u12 Xeh 12) u16 16)⟩,⟨Xei,XgA,(R Xxk u88 88),Xei⟩,⟨(R u113 XbM 113),(R (R Xxl u79 79) u103 103),(R u113 XbM 113),(R u113 XbM 113)⟩,⟨XbN,(R Xxm u79 79),XbN,XbN⟩⟩,⟨⟨Xej,XgB,(R (R (R Xxn u96 96) u102 102) u120 120),Xej⟩,⟨Xek,Xxo,(R (R (R Xxp u30 30) u64 64) u128 128),Xek⟩,⟨(R XbO u40 40),Xxq,(R XbO u40 40),(R XbO u40 40)⟩,⟨(R (R XbP u100 100) u120 120),(R (zp true [21,25,55] [] 0 0 (by decide)) u120 120),(R (R XbP u100 100) u120 120),(R (R XbP u100 100) u120 120)⟩⟩⟩,⟨⟨⟨XgC,(R (R XgD u102 102) u120 120),(R Xxr u120 120),XgC⟩,⟨(R (R Xel u68 68) u88 88),XgE,(R (R Xxs u30 30) u71 71),(R (R Xel u68 68) u88 88)⟩,⟨(R u12 Xem 12),Xxt,(R (R (R Xxu u30 30) u64 64) u128 128),(R u12 Xem 12)⟩,⟨XbQ,(R (R Xxv u79 79) u96 96),XbQ,XbQ⟩⟩,⟨⟨(R Xen u105 105),(R (R XgF u40 40) u64 64),(R Xxw u100 100),(R Xen u105 105)⟩,⟨Xeo,(R (R XgG u111 111) u128 128),(R (R Xxx u30 30) u70 70),Xeo⟩,⟨(R (R (R XbR u78 78) u93 93) u96 96),Xxy,(R (R (R XbR u78 78) u93 93) u96 96),(R (R (R XbR u78 78) u93 93) u96 96)⟩,⟨XbS,(R (R Xxz u79 79) u100 100),XbS,XbS⟩⟩,⟨⟨(R (R (R u14 (R Xep u13 13) 14) u16 16) u30 30),(R u106 XgH 106),(R XxA u96 96),(R (R (R u14 (R Xep u13 13) 14) u16 16) u30 30)⟩,⟨(R Xeq u93 93),XgI,(R XxB u88 88),(R Xeq u93 93)⟩,⟨Xhb,(R XxC u103 103),Xhb,Xhb⟩,⟨XbT,XxD,XbT,XbT⟩⟩,⟨⟨(R Xer u87 87),(R XgJ u64 64),(R (R (R XxE u96 96) u103 103) u120 120),(R Xer u87 87)⟩,⟨Xes,XxF,(R (R (R (R XxG u30 30) u64 64) u88 88) u128 128),Xes⟩,⟨(R (R (R u106 (R XbU u105 105) 106) u108 108) u110 110),(R XxH u79 79),(R (R (R u106 (R XbU u105 105) 106) u108 108) u110 110),(R (R (R u106 (R XbU u105 105) 106) u108 108) u110 110)⟩,⟨XbV,(R (zp true [21,26,35] [] 0 0 (by decide)) u100 100),XbV,XbV⟩⟩⟩,⟨⟨⟨Xet,XgK,(R XxI u120 120),Xet⟩,⟨(R (R Xeu u87 87) u93 93),(R (R XgL u30 30) u64 64),(R XxJ u68 68),(R (R Xeu u87 87) u93 93)⟩,⟨XbW,XbX,XbW,XbW⟩,⟨XbY,(R (R XxK u79 79) u120 120),XbY,XbY⟩⟩,⟨⟨(R u14 (R u12 Xev 12) 14),XgM,(R XxL u102 102),(R u14 (R u12 Xev 12) 14)⟩,⟨(R (R Xew u70 70) u88 88),XbX,(R (R (R (R XxM u30 30) u64 64) u70 70) u128 128),(R (R Xew u70 70) u88 88)⟩,⟨(R (R (R XbZ u79 79) u93 93) u96 96),XxN,(R (R (R XbZ u79 79) u93 93) u96 96),(R (R (R XbZ u79 79) u93 93) u96 96)⟩,⟨Xca,(R (R XxO u79 79) u102 102),Xca,Xca⟩⟩,⟨⟨(R (R Xex u16 16) u31 31),XgN,(R XxP u102 102),(R (R Xex u16 16) u31 31)⟩,⟨Xey,XgO,(R XxQ u30 30),Xey⟩,⟨(R Xcb u40 40),(R (R XxR u96 96) u100 100),(R Xcb u40 40),(R Xcb u40 40)⟩,⟨Xcc,(R (R XxS u96 96) u100 100),Xcc,Xcc⟩⟩,⟨⟨Xez,(R XgP u108 108),(R (R XxT u96 96) u120 120),Xez⟩,⟨XeA,(zb 35 5 (by decide)),(R XxU u88 88),XeA⟩,⟨Xcd,(R (R (zp true [14,21,38] [] 0 0 (by decide)) u79 79) u103 103),Xcd,Xcd⟩,⟨Xce,(R (R XxV u96 96) u102 102),Xce,Xce⟩⟩⟩,⟨⟨⟨XeB,(R (R XgQ u103 103) u120 120),(R (R XxW u96 96) u100 100),XeB⟩,⟨XeC,(R (R XgR u110 110) u128 128),(R (R XxX u68 68) u88 88),XeC⟩,⟨(R (R Xcf u76 76) u96 96),XxY,(R (R Xcf u76 76) u96 96),(R (R Xcf u76 76) u96 96)⟩,⟨(R u45 Xcg 45),(R (R (R XxZ u79 79) u96 96) u102 102),(R u45 Xcg 45),(R u45 Xcg 45)⟩⟩,⟨⟨(R u43 (R u12 XeD 12) 43),XgS,(R Xya u120 120),(R u43 (R u12 XeD 12) 43)⟩,⟨(R u23 XeE 23),XgT,(R (R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u71 71) u128 128),(R u23 XeE 23)⟩,⟨(R (R (R (R Xch u16 16) u30 30) u31 31) u64 64),Xyb,(R (R (R (R Xch u16 16) u30 30) u31 31) u64 64),(R (R (R (R Xch u16 16) u30 30) u31 31) u64 64)⟩,⟨Xci,(R (R Xyc u79 79) u120 120),Xci,Xci⟩⟩,⟨⟨(R u113 XeF 113),XgU,(R (R (R Xyd u96 96) u100 100) u102 102),(R u113 XeF 113)⟩,⟨XeG,Xye,(R Xyf u88 88),XeG⟩,⟨(R (R Xcj u102 102) u103 103),(R Xyg u96 96),(R (R Xcj u102 102) u103 103),(R (R Xcj u102 102) u103 103)⟩,⟨Xck,(R Xyh u96 96),Xck,Xck⟩⟩,⟨⟨XeH,XgV,(R Xyi u96 96),XeH⟩,⟨XeI,Xyj,(R Xyk u30 30),XeI⟩,⟨Xcl,(R Xyl u79 79),Xcl,Xcl⟩,⟨Xcm,(R Xym u96 96),Xcm,Xcm⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10704 ok10704)
  · have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
    have u8 := (R u72 (zs 7 (by decide)) 72)
    have u42 := (R u106 (zs 41 (by decide)) 106)
    have good : Claims4 f s40943 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 0 (by decide)),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.1.2.1.2.2⟩,⟨(R Xdj u88 88),(zp true [31,62] [32] 0 1 (by decide)),(R Xdj u88 88),(R Xdj u88 88)⟩,⟨Xbc,XxA,Xbc,Xbc⟩,⟨XaJ,(R XtD u30 30),XaJ,XaJ⟩⟩,⟨⟨XcV,(zb 47 1 (by decide)),XcV,XcV⟩,⟨Xhc,Xuo,Xhc,Xhc⟩,⟨Xam,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Xam,Xam⟩,⟨(R u23 XfK 23),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),(R u23 XfK 23),(R u23 XfK 23)⟩⟩,⟨⟨(R (R Xdt u76 76) u78 78),(zp true [14,26] [16] 1 0 (by decide)),(R (R Xdt u76 76) u78 78),(R (R Xdt u76 76) u78 78)⟩,⟨Xhd,(zp true [19,21,61] [] 0 0 (by decide)),Xhd,Xhd⟩,⟨Xhe,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Xhe,Xhe⟩,⟨(R u106 XfW 106),(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u31 31),(R u106 XfW 106),(R u106 XfW 106)⟩⟩,⟨⟨Xhf,(zp true [25,35] [16] 0 0 (by decide)),Xhf,Xhf⟩,⟨(R (R Xax u87 87) u93 93),XvP,(R (R Xax u87 87) u93 93),(R (R Xax u87 87) u93 93)⟩,⟨Xbp,(zp false [5,20,53] [] 0 0 (by decide)),Xbp,Xbp⟩,⟨(R (R XgL u30 30) u64 64),(R (zp false [20,30,53] [] 0 0 (by decide)) u31 31),(R (R XgL u30 30) u64 64),(R (R XgL u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Xyo 65),XtH,(R (zp false [30,53,57] [] 0 0 (by decide)) u31 31),(R u65 Xyo 65)⟩,⟨Xeg,(R (zp true [37,47] [32] 0 0 (by decide)) u112 112),Xeg,Xeg⟩,⟨Xhg,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Xhg,Xhg⟩,⟨XbV,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),XbV,XbV⟩⟩,⟨⟨(R u14 Xhh 14),(zb 53 1 (by decide)),(R u14 Xhh 14),(R u14 Xhh 14)⟩,⟨Xhi,XuZ,Xhi,Xhi⟩,⟨Xhj,(R (zp false [3,15] [46] 0 0 (by decide)) u16 16),Xhj,Xhj⟩,⟨(R XfU u87 87),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),(R XfU u87 87),(R XfU u87 87)⟩⟩,⟨⟨(R u12 Xhk 12),XtV,(R u12 Xhk 12),(R u12 Xhk 12)⟩,⟨Xhl,XuA,Xhl,Xhl⟩,⟨Xhm,(R (R XwL u64 64) u128 128),Xhm,Xhm⟩,⟨Xfk,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),Xfk,Xfk⟩⟩,⟨⟨(R u23 Xhn 23),(zp true [25,62] [16] 1 0 (by decide)),(R u23 Xhn 23),(R u23 Xhn 23)⟩,⟨(R (R Xho u88 88) u128 128),Xvk,(R (R Xho u88 88) u128 128),(R (R Xho u88 88) u128 128)⟩,⟨Xhp,(R (zp false [5,30,53] [] 0 0 (by decide)) u31 31),Xhp,Xhp⟩,⟨(R (R Xgy u31 31) u64 64),(R (R (R Xvh u64 64) u88 88) u128 128),(R (R Xgy u31 31) u64 64),(R (R Xgy u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Xhq,XgZ,Xhq,Xhq⟩,⟨(R Xhr u88 88),(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),(R Xhr u88 88),(R Xhr u88 88)⟩,⟨Xhs,Xxn,Xhs,Xhs⟩,⟨Xht,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Xht,Xht⟩⟩,⟨⟨(R u72 Xhu 72),Xxh,(R u72 Xhu 72),(R u72 Xhu 72)⟩,⟨Xhv,XvW,Xhv,Xhv⟩,⟨(R u72 Xhw 72),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u72 Xhw 72),(R u72 Xhw 72)⟩,⟨Xhx,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xhx,Xhx⟩⟩,⟨⟨Xhy,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Xhy,Xhy⟩,⟨Xhz,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Xhz,Xhz⟩,⟨XaR,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),XaR,XaR⟩,⟨(R XhA u64 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R XhA u64 64),(R XhA u64 64)⟩⟩,⟨⟨XhB,(zp true [26,55] [16] 1 0 (by decide)),XhB,XhB⟩,⟨XhC,Xxf,XhC,XhC⟩,⟨XbN,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),XbN,XbN⟩,⟨Xgj,(R (R (R XuD u64 64) u88 88) u128 128),Xgj,Xgj⟩⟩⟩,⟨⟨⟨XdW,Xtv,XdW,XdW⟩,⟨(R u23 XhD 23),(zp true [59,62] [16] 1 0 (by decide)),(R u23 XhD 23),(R u23 XhD 23)⟩,⟨XhE,Xtu,XhE,XhE⟩,⟨XhF,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),XhF,XhF⟩⟩,⟨⟨(R (R u72 XhG 72) u88 88),Xyb,(R (R u72 XhG 72) u88 88),(R (R u72 XhG 72) u88 88)⟩,⟨(R XhH u31 31),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R XhH u31 31),(R XhH u31 31)⟩,⟨XhI,(R (zp false [27,29] [40] 0 0 (by decide)) u30 30),XhI,XhI⟩,⟨XhJ,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u31 31) u88 88),XhJ,XhJ⟩⟩,⟨⟨(R (R (R XhK u76 76) u78 78) u112 112),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R (R (R XhK u76 76) u78 78) u112 112),(R (R (R XhK u76 76) u78 78) u112 112)⟩,⟨XhL,Xup,XhL,XhL⟩,⟨(R u109 XhM 109),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u109 XhM 109),(R u109 XhM 109)⟩,⟨Xgt,(R (zp false [20,24,30] [] 0 0 (by decide)) u31 31),Xgt,Xgt⟩⟩,⟨⟨XhN,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),XhN,XhN⟩,⟨XhO,XwO,XhO,XhO⟩,⟨Xbd,(zp false [6,27,51] [] 0 0 (by decide)),Xbd,Xbd⟩,⟨XgA,(R (R (zp false [24,53,63] [] 0 0 (by decide)) u64 64) u128 128),XgA,XgA⟩⟩⟩⟩,⟨⟨⟨⟨Xgu,(zb 21 3 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u31 31),Xgu⟩,⟨(R u29 (R u23 XhP 23) 29),(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),(R u29 (R u23 XhP 23) 29),(R u29 (R u23 XhP 23) 29)⟩,⟨XhQ,Xvs,XhQ,XhQ⟩,⟨XhR,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),XhR,XhR⟩⟩,⟨⟨XhS,XbX,XhS,XhS⟩,⟨XhT,XuE,XhT,XhT⟩,⟨XhU,(zp true [38,61,62] [] 0 0 (by decide)),XhU,XhU⟩,⟨(R u23 Xgn 23),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),(R u23 Xgn 23),(R u23 Xgn 23)⟩⟩,⟨⟨(R u43 (R u12 XhV 12) 43),(zp true [14,31] [32] 0 0 (by decide)),(R u43 (R u12 XhV 12) 43),(R u43 (R u12 XhV 12) 43)⟩,⟨Xdy,(zp true [19,25,37] [] 0 0 (by decide)),Xdy,Xdy⟩,⟨XhW,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),XhW,XhW⟩,⟨(R u106 XfA 106),(R XxQ u30 30),(R u106 XfA 106),(R u106 XfA 106)⟩⟩,⟨⟨XhX,XxC,XhX,XhX⟩,⟨(R (R (R XbD u30 30) u31 31) u64 64),XwZ,(R (R (R XbD u30 30) u31 31) u64 64),(R (R (R XbD u30 30) u31 31) u64 64)⟩,⟨XhY,(R (R Xvq u30 30) u88 88),XhY,XhY⟩,⟨XhZ,XtZ,XhZ,XhZ⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,XuR,(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.1.1.2.2⟩,⟨Xeo,(zp true [37,61] [16] 1 0 (by decide)),Xeo,Xeo⟩,⟨XbF,(zp true [26,59,61] [] 0 0 (by decide)),XbF,XbF⟩,⟨Xce,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u128 128),Xce,Xce⟩⟩,⟨⟨(R u72 Xia 72),XgW,(R u72 Xia 72),(R u72 Xia 72)⟩,⟨(R Xib u30 30),Xvo,(R Xib u30 30),(R Xib u30 30)⟩,⟨Xic,(R (zp false [6,23] [40] 0 0 (by decide)) u88 88),Xic,Xic⟩,⟨XeW,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u31 31),XeW,XeW⟩⟩,⟨⟨(R u12 Xid 12),Xve,(R u12 Xid 12),(R u12 Xid 12)⟩,⟨Xie,Xyh,Xie,Xie⟩,⟨Xbn,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xbn,Xbn⟩,⟨XgU,(R Xyf u88 88),XgU,XgU⟩⟩,⟨⟨Xif,(zp true [26,31] [32] 0 1 (by decide)),Xif,Xif⟩,⟨(R u49 Xig 49),(zp true [25,26,37] [] 0 0 (by decide)),(R u49 Xig 49),(R u49 Xig 49)⟩,⟨Xca,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xca,Xca⟩,⟨Xih,(R (R Xwt u30 30) u88 88),Xih,Xih⟩⟩⟩,⟨⟨⟨Xdr,(zb 33 3 (by decide)),Xdr,Xdr⟩,⟨(R Xew u88 88),(R (zp true [47,61] [16] 0 0 (by decide)) u112 112),(R Xew u88 88),(R Xew u88 88)⟩,⟨Xii,XxE,Xii,Xii⟩,⟨Xij,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Xij,Xij⟩⟩,⟨⟨(R u72 Xik 72),(zb 59 5 (by decide)),(R u72 Xik 72),(R u72 Xik 72)⟩,⟨XdG,Xwm,XdG,XdG⟩,⟨(R u45 Xbs 45),(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u45 Xbs 45),(R u45 Xbs 45)⟩,⟨(R Xil u88 88),(zp false [17,18,27] [] 0 0 (by decide)),(R Xil u88 88),(R Xil u88 88)⟩⟩,⟨⟨Xim,(zp true [19,62] [32] 0 1 (by decide)),Xim,Xim⟩,⟨(R Xcf u76 76),(zp true [19,59,62] [] 0 0 (by decide)),(R Xcf u76 76),(R Xcf u76 76)⟩,⟨Xin,(zp false [3,39,57] [] 0 0 (by decide)),Xin,Xin⟩,⟨(R Xgf u64 64),(zp false [18,39,51] [] 0 0 (by decide)),(R Xgf u64 64),(R Xgf u64 64)⟩⟩,⟨⟨Xio,(zp true [26,59] [32] 0 1 (by decide)),Xio,Xio⟩,⟨(R u106 Xip 106),(zp true [25,35,59] [] 0 0 (by decide)),(R u106 Xip 106),(R u106 Xip 106)⟩,⟨Xiq,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Xiq,Xiq⟩,⟨Xir,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xir,Xir⟩⟩⟩,⟨⟨⟨(R u12 Xis 12),XtM,(R u12 Xis 12),(R u12 Xis 12)⟩,⟨(R u23 XcY 23),Xua,(R u23 XcY 23),(R u23 XcY 23)⟩,⟨Xit,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Xit,Xit⟩,⟨XeU,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),XeU,XeU⟩⟩,⟨⟨(R Xiu u13 13),XvZ,(R Xiu u13 13),(R Xiu u13 13)⟩,⟨(R Xiv u31 31),XuP,(R Xiv u31 31),(R Xiv u31 31)⟩,⟨Xiw,(R (zp false [29,39] [40] 0 0 (by decide)) u30 30),Xiw,Xiw⟩,⟨Xgp,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Xgp,Xgp⟩⟩,⟨⟨(R u49 Xix 49),(zp true [21,59] [32] 0 1 (by decide)),(R u49 Xix 49),(R u49 Xix 49)⟩,⟨(R (R Xbo u78 78) u93 93),XxV,(R (R Xbo u78 78) u93 93),(R (R Xbo u78 78) u93 93)⟩,⟨(R Xiy u16 16),(zp false [5,17,20] [] 0 0 (by decide)),(R Xiy u16 16),(R Xiy u16 16)⟩,⟨Xiz,(zp false [20,27,51] [] 0 0 (by decide)),Xiz,Xiz⟩⟩,⟨⟨XiA,(zp true [31,55] [16] 0 0 (by decide)),XiA,XiA⟩,⟨XiB,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),XiB,XiB⟩,⟨XiC,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),XiC,XiC⟩,⟨XgI,(R (zp false [27,29,54] [] 0 0 (by decide)) u30 30),XgI,XgI⟩⟩⟩⟩,⟨⟨⟨⟨XfY,(zb 23 4 (by decide)),(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XfY⟩,⟨(R XiD u93 93),(zp true [35,59] [32] 0 1 (by decide)),(R XiD u93 93),(R XiD u93 93)⟩,⟨XiE,XxP,XiE,XiE⟩,⟨XbP,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u31 31) u88 88),XbP,XbP⟩⟩,⟨⟨XiF,(zb 48 5 (by decide)),XiF,XiF⟩,⟨XiG,Xtx,XiG,XiG⟩,⟨XiH,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),XiH,XiH⟩,⟨XiI,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30),XiI,XiI⟩⟩,⟨⟨XiJ,(zp true [14,37] [32] 0 1 (by decide)),XiJ,XiJ⟩,⟨(R u12 Xco 12),(zp true [19,25,62] [] 0 0 (by decide)),(R u12 Xco 12),(R u12 Xco 12)⟩,⟨XiK,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),XiK,XiK⟩,⟨(R u106 XiL 106),(R (zp false [17,30,53] [] 0 0 (by decide)) u31 31),(R u106 XiL 106),(R u106 XiL 106)⟩⟩,⟨⟨XiM,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),XiM,XiM⟩,⟨(R (R (R Xbj u16 16) u30 30) u64 64),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R (R (R Xbj u16 16) u30 30) u64 64),(R (R (R Xbj u16 16) u30 30) u64 64)⟩,⟨XiN,(R (zp false [5,24,30] [] 0 0 (by decide)) u31 31),XiN,XiN⟩,⟨(R XfL u128 128),(R (R (zp false [23,24,30] [] 0 0 (by decide)) u31 31) u88 88),(R XfL u128 128),(R XfL u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 28 5 (by decide)),(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.2.1.1⟩,⟨XiO,XtJ,XiO,XiO⟩,⟨XiP,(zp true [31,35,38] [] 0 0 (by decide)),XiP,XiP⟩,⟨XiQ,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XiQ,XiQ⟩⟩,⟨⟨(R XiR u78 78),XtA,(R XiR u78 78),(R XiR u78 78)⟩,⟨XiS,(zp true [14,26,59] [] 0 0 (by decide)),XiS,XiS⟩,⟨XiT,(R (R (zp false [15,23] [46] 0 0 (by decide)) u16 16) u88 88),XiT,XiT⟩,⟨Xgb,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xgb,Xgb⟩⟩,⟨⟨XiU,(zp true [19,26] [16] 1 0 (by decide)),XiU,XiU⟩,⟨(R u12 Xdk 12),(zp true [19,35,38] [] 0 0 (by decide)),(R u12 Xdk 12),(R u12 Xdk 12)⟩,⟨XiV,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u31 31) u88 88),XiV,XiV⟩,⟨Xfu,(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Xfu,Xfu⟩⟩,⟨⟨(R XdN u87 87),(zp true [26,37] [32] 0 1 (by decide)),(R XdN u87 87),(R XdN u87 87)⟩,⟨(R u113 Xak 113),Xuq,(R u113 Xak 113),(R u113 Xak 113)⟩,⟨Xci,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xci,Xci⟩,⟨(R Xfd u128 128),(R (R Xvw u31 31) u88 88),(R Xfd u128 128),(R Xfd u128 128)⟩⟩⟩,⟨⟨⟨XiW,(zb 34 5 (by decide)),XiW,XiW⟩,⟨(R u23 XiX 23),(R (zp true [47,62] [16] 0 0 (by decide)) u112 112),(R u23 XiX 23),(R u23 XiX 23)⟩,⟨XaI,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),XaI,XaI⟩,⟨XiY,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),XiY,XiY⟩⟩,⟨⟨(R u72 XiZ 72),Xvr,(R u72 XiZ 72),(R u72 XiZ 72)⟩,⟨Xja,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Xja,Xja⟩,⟨(R u106 Xjb 106),(R (zp false [20,29] [40] 0 0 (by decide)) u30 30),(R u106 Xjb 106),(R u106 Xjb 106)⟩,⟨Xjc,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xjc,Xjc⟩⟩,⟨⟨Xjd,(zp true [21,26] [32] 0 1 (by decide)),Xjd,Xjd⟩,⟨(R Xje u76 76),(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),(R Xje u76 76),(R Xje u76 76)⟩,⟨(R u45 (R u14 XaZ 14) 45),(zp false [5,6,18] [] 0 0 (by decide)),(R u45 (R u14 XaZ 14) 45),(R u45 (R u14 XaZ 14) 45)⟩,⟨Xfg,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xfg,Xfg⟩⟩,⟨⟨Xcn,(zp true [31,35] [16] 0 0 (by decide)),Xcn,Xcn⟩,⟨XaU,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),XaU,XaU⟩,⟨Xby,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),Xby,Xby⟩,⟨Xjf,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u128 128),Xjf,Xjf⟩⟩⟩,⟨⟨⟨(R Xjg u8 8),(zb 42 4 (by decide)),(R Xjg u8 8),(R Xjg u8 8)⟩,⟨XcA,(zp true [14,19,35] [] 0 0 (by decide)),XcA,XcA⟩,⟨Xjh,(zp true [35,61,62] [] 0 0 (by decide)),Xjh,Xjh⟩,⟨Xji,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Xji,Xji⟩⟩,⟨⟨Xjj,(zp true [14,19] [16] 1 0 (by decide)),Xjj,Xjj⟩,⟨XcK,XtW,XcK,XcK⟩,⟨Xbe,(R (R (zp false [33,63] [40] 0 0 (by decide)) u64 64) u128 128),Xbe,Xbe⟩,⟨(R Xjk u42 42),(R (zp false [17,24,30] [] 0 0 (by decide)) u31 31),(R Xjk u42 42),(R Xjk u42 42)⟩⟩,⟨⟨(R u113 Xea 113),(zp true [21,62] [16] 1 0 (by decide)),(R u113 Xea 113),(R u113 Xea 113)⟩,⟨(R XaS u78 78),XwY,(R XaS u78 78),(R XaS u78 78)⟩,⟨(R u49 XaF 49),(zp false [5,17,53] [] 0 0 (by decide)),(R u49 XaF 49),(R u49 XaF 49)⟩,⟨XfT,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),XfT,XfT⟩⟩,⟨⟨Xjl,(zp true [31,59] [16] 1 0 (by decide)),Xjl,Xjl⟩,⟨Xjm,XuM,Xjm,Xjm⟩,⟨Xjn,(zp false [6,53,54] [] 0 0 (by decide)),Xjn,Xjn⟩,⟨XgO,(R (zp false [27,30,51] [] 0 0 (by decide)) u31 31),XgO,XgO⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 24 5 (by decide)),(R (R (R Xwj u30 30) u64 64) u128 128),bk65.1.1.2.2.1.1⟩,⟨XeC,(zp true [35,62] [32] 0 1 (by decide)),XeC,XeC⟩,⟨Xjo,(zp true [26,38,62] [] 0 0 (by decide)),Xjo,Xjo⟩,⟨Xjp,(zp false [9,24,27] [] 0 0 (by decide)),Xjp,Xjp⟩⟩,⟨⟨Xjq,(zb 51 4 (by decide)),Xjq,Xjq⟩,⟨XdT,(zp true [14,25,38] [] 0 0 (by decide)),XdT,XdT⟩,⟨XeM,(zp true [55,59,62] [] 0 0 (by decide)),XeM,XeM⟩,⟨XgQ,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),XgQ,XgQ⟩⟩,⟨⟨(R Xjr u76 76),(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),(R Xjr u76 76),(R Xjr u76 76)⟩,⟨Xjs,(zp true [19,26,55] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨(R u43 (R u12 Xah 12) 43),(R Xur u88 88),(R u43 (R u12 Xah 12) 43),(R u43 (R u12 Xah 12) 43)⟩,⟨Xjt,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xjt,Xjt⟩⟩,⟨⟨Xej,(zp true [25,59] [32] 0 1 (by decide)),Xej,Xej⟩,⟨Xju,Xwg,Xju,Xju⟩,⟨Xjv,(zp false [5,27,53] [] 0 0 (by decide)),Xjv,Xjv⟩,⟨Xjw,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u31 31) u88 88),Xjw,Xjw⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,Xws,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.2.1.2.2.1⟩,⟨Xjx,(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),Xjx,Xjx⟩,⟨Xjy,Xwb,Xjy,Xjy⟩,⟨Xjz,(R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xjz,Xjz⟩⟩,⟨⟨(R u23 XjA 23),(zb 57 3 (by decide)),(R u23 XjA 23),(R u23 XjA 23)⟩,⟨XjB,XxZ,XjB,XjB⟩,⟨(R u72 XjC 72),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u31 31),(R u72 XjC 72),(R u72 XjC 72)⟩,⟨(R XjD u64 64),(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XjD u64 64),(R XjD u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Xep u13 13) 14) u16 16) u30 30),(zp true [19,38] [32] 0 1 (by decide)),(R (R (R u14 (R Xep u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Xep u13 13) 14) u16 16) u30 30)⟩,⟨Xav,(zp true [19,37,59] [] 0 0 (by decide)),Xav,Xav⟩,⟨XjE,(zp false [3,27,39] [] 0 0 (by decide)),XjE,XjE⟩,⟨XjF,(zp false [18,27,39] [] 0 0 (by decide)),XjF,XjF⟩⟩,⟨⟨XcJ,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),XcJ,XcJ⟩,⟨(R XjG u42 42),Xty,(R XjG u42 42),(R XjG u42 42)⟩,⟨XjH,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),XjH,XjH⟩,⟨XjI,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),XjI,XjI⟩⟩⟩,⟨⟨⟨XjJ,(zb 36 4 (by decide)),XjJ,XjJ⟩,⟨(R u23 XjK 23),(zp true [55,59] [32] 0 1 (by decide)),(R u23 XjK 23),(R u23 XjK 23)⟩,⟨XjL,XuB,XjL,XjL⟩,⟨XjM,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u31 31),XjM,XjM⟩⟩,⟨⟨(R u72 XeK 72),XxN,(R u72 XeK 72),(R u72 XeK 72)⟩,⟨XjN,(zp true [14,38,61] [] 0 0 (by decide)),XjN,XjN⟩,⟨(R u106 (R XaW u105 105) 106),(R (R (zp false [23,30] [40] 0 0 (by decide)) u31 31) u88 88),(R u106 (R XaW u105 105) 106),(R u106 (R XaW u105 105) 106)⟩,⟨XjO,(zp false [17,20,53] [] 0 0 (by decide)),XjO,XjO⟩⟩,⟨⟨XjP,(zp true [21,31] [32] 0 1 (by decide)),XjP,XjP⟩,⟨(R (R (R u29 (R XbK u13 13) 29) u30 30) u31 31),Xwv,(R (R (R u29 (R XbK u13 13) 29) u30 30) u31 31),(R (R (R u29 (R XbK u13 13) 29) u30 30) u31 31)⟩,⟨(R u45 XjQ 45),(R (zp false [5,9,30] [] 0 0 (by decide)) u31 31),(R u45 XjQ 45),(R u45 XjQ 45)⟩,⟨(R Xgm u128 128),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u31 31) u88 88),(R Xgm u128 128),(R Xgm u128 128)⟩⟩,⟨⟨Xee,(zp true [31,37] [16] 0 0 (by decide)),Xee,Xee⟩,⟨XjR,XxL,XjR,XjR⟩,⟨XjS,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XjS,XjS⟩,⟨XfN,(R (R (R Xtw u30 30) u64 64) u128 128),XfN,XfN⟩⟩⟩,⟨⟨⟨(R u72 XjT 72),Xud,(R u72 XjT 72),(R u72 XjT 72)⟩,⟨(R u29 XjU 29),(zp true [14,19,61] [] 0 0 (by decide)),(R u29 XjU 29),(R u29 XjU 29)⟩,⟨XjV,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),XjV,XjV⟩,⟨Xfc,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u88 88),Xfc,Xfc⟩⟩,⟨⟨(R u14 (R u12 XdQ 12) 14),(zp true [14,25] [16] 0 0 (by decide)),(R u14 (R u12 XdQ 12) 14),(R u14 (R u12 XdQ 12) 14)⟩,⟨XjW,(zp true [19,21,38] [] 0 0 (by decide)),XjW,XjW⟩,⟨XjX,(R (R (zp false [53,63] [40] 0 0 (by decide)) u64 64) u128 128),XjX,XjX⟩,⟨(R u106 XjY 106),(R (zp false [17,27,30] [] 0 0 (by decide)) u31 31),(R u106 XjY 106),(R u106 XjY 106)⟩⟩,⟨⟨XjZ,(zp true [25,26] [32] 0 1 (by decide)),XjZ,XjZ⟩,⟨Xka,(zp true [21,35,38] [] 0 0 (by decide)),Xka,Xka⟩,⟨Xaj,(zp false [5,20,24] [] 0 0 (by decide)),Xaj,Xaj⟩,⟨Xga,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),Xga,Xga⟩⟩,⟨⟨(R XdH u88 88),(zp true [31,61] [32] 0 1 (by decide)),(R XdH u88 88),(R XdH u88 88)⟩,⟨Xkb,Xxj,Xkb,Xkb⟩,⟨Xkc,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Xkc,Xkc⟩,⟨Xkd,(zp false [27,39,53] [] 0 0 (by decide)),Xkd,Xkd⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XeN 1),(zb 19 0 (by decide)),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u1 XeN 1)⟩,⟨Xke,(zp true [35,37] [32] 0 1 (by decide)),Xke,Xke⟩,⟨Xkf,(zp true [26,31,61] [] 0 0 (by decide)),Xkf,Xkf⟩,⟨Xkg,(zp false [9,17,39] [] 0 0 (by decide)),Xkg,Xkg⟩⟩,⟨⟨Xkh,(zb 47 2 (by decide)),Xkh,Xkh⟩,⟨Xki,Xvx,Xki,Xki⟩,⟨XaP,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),XaP,XaP⟩,⟨Xkj,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Xkj,Xkj⟩⟩,⟨⟨XdY,(zp true [14,26] [32] 0 0 (by decide)),XdY,XdY⟩,⟨Xkk,Xum,Xkk,Xkk⟩,⟨Xkl,(zp false [3,6,27] [] 0 0 (by decide)),Xkl,Xkl⟩,⟨Xgz,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),Xgz,Xgz⟩⟩,⟨⟨Xct,(zp true [25,35] [32] 0 0 (by decide)),Xct,Xct⟩,⟨(R (R Xkm u87 87) u93 93),(zp true [21,37,38] [] 0 0 (by decide)),(R (R Xkm u87 87) u93 93),(R (R Xkm u87 87) u93 93)⟩,⟨Xkn,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),Xkn,Xkn⟩,⟨(R Xko u30 30),(R (zp false [20,30,57] [] 0 0 (by decide)) u31 31),(R Xko u30 30),(R Xko u30 30)⟩⟩⟩,⟨⟨⟨Xyt,(zb 26 2 (by decide)),(R (R (R (zp false [30,53,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),Xyt⟩,⟨Xcy,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Xcy,Xcy⟩,⟨Xkp,Xux,Xkp,Xkp⟩,⟨Xau,(R (zp false [9,27,29] [] 0 0 (by decide)) u30 30),Xau,Xau⟩⟩,⟨⟨(R u14 XdB 14),(zb 53 2 (by decide)),(R u14 XdB 14),(R u14 XdB 14)⟩,⟨XcQ,Xwk,XcQ,XcQ⟩,⟨Xkq,(zp false [5,9] [40] 0 0 (by decide)),Xkq,Xkq⟩,⟨(R Xkr u87 87),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R Xkr u87 87),(R Xkr u87 87)⟩⟩,⟨⟨(R (R u12 XdD 12) u16 16),(zp true [14,61] [16] 1 0 (by decide)),(R (R u12 XdD 12) u16 16),(R (R u12 XdD 12) u16 16)⟩,⟨(R u12 Xcw 12),XvJ,(R u12 Xcw 12),(R u12 Xcw 12)⟩,⟨XaK,(R XxX u88 88),XaK,XaK⟩,⟨Xks,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),Xks,Xks⟩⟩,⟨⟨(R u23 Xkt 23),(zp true [25,62] [32] 0 0 (by decide)),(R u23 Xkt 23),(R u23 Xkt 23)⟩,⟨(R (R Xku u88 88) u128 128),(zp true [21,61,62] [] 0 0 (by decide)),(R (R Xku u88 88) u128 128),(R (R Xku u88 88) u128 128)⟩,⟨Xkv,(R (zp false [5,30,57] [] 0 0 (by decide)) u31 31),Xkv,Xkv⟩,⟨(R (R XeX u31 31) u64 64),(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u31 31) u88 88),(R (R XeX u31 31) u64 64),(R (R XeX u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Xkw,(zb 33 0 (by decide)),Xkw,Xkw⟩,⟨(R Xkx u88 88),(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),(R Xkx u88 88),(R Xkx u88 88)⟩,⟨Xky,XtX,Xky,Xky⟩,⟨Xfo,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Xfo,Xfo⟩⟩,⟨⟨(R u72 Xkz 72),XtR,(R u72 Xkz 72),(R u72 Xkz 72)⟩,⟨XkA,Xxi,XkA,XkA⟩,⟨(R u72 XkB 72),(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u72 XkB 72),(R u72 XkB 72)⟩,⟨XkC,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XkC,XkC⟩⟩,⟨⟨(R (R (R Xdn u13 13) u16 16) u31 31),(zp true [19,59] [32] 0 1 (by decide)),(R (R (R Xdn u13 13) u16 16) u31 31),(R (R (R Xdn u13 13) u16 16) u31 31)⟩,⟨XkD,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),XkD,XkD⟩,⟨(R u109 (R Xbu u105 105) 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),(R u109 (R Xbu u105 105) 109),(R u109 (R Xbu u105 105) 109)⟩,⟨(R Xfa u64 64),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),(R Xfa u64 64),(R Xfa u64 64)⟩⟩,⟨⟨Xez,(zp true [26,55] [32] 0 0 (by decide)),Xez,Xez⟩,⟨(R u106 XkE 106),XtP,(R u106 XkE 106),(R u106 XkE 106)⟩,⟨Xal,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Xal,Xal⟩,⟨XgX,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),XgX,XgX⟩⟩⟩,⟨⟨⟨XeB,XuG,XeB,XeB⟩,⟨(R u23 XkF 23),(zp true [59,62] [32] 0 1 (by decide)),(R u23 XkF 23),(R u23 XkF 23)⟩,⟨XkG,(zp true [35,37,62] [] 0 0 (by decide)),XkG,XkG⟩,⟨XkH,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),XkH,XkH⟩⟩,⟨⟨(R (R u72 XkI 72) u88 88),(zb 62 2 (by decide)),(R (R u72 XkI 72) u88 88),(R (R u72 XkI 72) u88 88)⟩,⟨(R XdO u31 31),XwR,(R XdO u31 31),(R XdO u31 31)⟩,⟨Xbz,(R (zp false [27,30] [40] 0 0 (by decide)) u31 31),Xbz,Xbz⟩,⟨XkJ,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),XkJ,XkJ⟩⟩,⟨⟨XkK,(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),XkK,XkK⟩,⟨XkL,(zp true [21,26,61] [] 0 0 (by decide)),XkL,XkL⟩,⟨(R u109 XkM 109),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u109 XkM 109),(R u109 XkM 109)⟩,⟨XgV,(zp false [20,24,53] [] 0 0 (by decide)),XgV,XgV⟩⟩,⟨⟨XkN,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),XkN,XkN⟩,⟨XkO,(zp true [25,38,62] [] 0 0 (by decide)),XkO,XkO⟩,⟨XbG,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u128 128),XbG,XbG⟩,⟨XeZ,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u64 64) u128 128),XeZ,XeZ⟩⟩⟩⟩,⟨⟨⟨⟨XeT,(zb 22 3 (by decide)),(R (R (R (R XtN u30 30) u31 31) u64 64) u128 128),XeT⟩,⟨(R (R XkP u87 87) u93 93),(R (zp true [35,47] [32] 0 0 (by decide)) u112 112),(R (R XkP u87 87) u93 93),(R (R XkP u87 87) u93 93)⟩,⟨XkQ,(zp true [26,35,62] [] 0 0 (by decide)),XkQ,XkQ⟩,⟨XkR,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),XkR,XkR⟩⟩,⟨⟨XkS,(zb 47 5 (by decide)),XkS,XkS⟩,⟨(R XkT u93 93),XvN,(R XkT u93 93),(R XkT u93 93)⟩,⟨XkU,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),XkU,XkU⟩,⟨XkV,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u31 31),XkV,XkV⟩⟩,⟨⟨(R u43 (R u12 Xcr 12) 43),(zp true [14,31] [32] 0 1 (by decide)),(R u43 (R u12 Xcr 12) 43),(R u43 (R u12 Xcr 12) 43)⟩,⟨Xed,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Xed,Xed⟩,⟨(R u107 (R XaD u105 105) 107),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u107 (R XaD u105 105) 107),(R u107 (R XaD u105 105) 107)⟩,⟨(R u106 Xgd 106),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),(R u106 Xgd 106),(R u106 Xgd 106)⟩⟩,⟨⟨XkW,(R (zp true [25,47] [16] 0 0 (by decide)) u112 112),XkW,XkW⟩,⟨(R (R (R (R Xch u16 16) u30 30) u31 31) u64 64),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R (R (R (R Xch u16 16) u30 30) u31 31) u64 64),(R (R (R (R Xch u16 16) u30 30) u31 31) u64 64)⟩,⟨XkX,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u31 31) u88 88),XkX,XkX⟩,⟨XkY,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),XkY,XkY⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,Xwc,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.1.2.1.1⟩,⟨(R XkZ u30 30),(zp true [37,61] [32] 0 1 (by decide)),(R XkZ u30 30),(R XkZ u30 30)⟩,⟨Xla,(zp true [26,59,62] [] 0 0 (by decide)),Xla,Xla⟩,⟨XaC,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u31 31),XaC,XaC⟩⟩,⟨⟨(R u72 Xlb 72),XvB,(R u72 Xlb 72),(R u72 Xlb 72)⟩,⟨Xlc,Xwy,Xlc,Xlc⟩,⟨Xld,(R Xxs u30 30),Xld,Xld⟩,⟨Xfy,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u31 31),Xfy,Xfy⟩⟩,⟨⟨(R (R u12 Xcz 12) u16 16),Xwp,(R (R u12 Xcz 12) u16 16),(R (R u12 Xcz 12) u16 16)⟩,⟨(R u12 Xem 12),XtK,(R u12 Xem 12),(R u12 Xem 12)⟩,⟨XbQ,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),XbQ,XbQ⟩,⟨XeS,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),XeS,XeS⟩⟩,⟨⟨Xle,(zp true [26,35] [16] 1 0 (by decide)),Xle,Xle⟩,⟨(R u49 Xlf 49),(zp true [25,26,38] [] 0 0 (by decide)),(R u49 Xlf 49),(R u49 Xlf 49)⟩,⟨Xay,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xay,Xay⟩,⟨Xgc,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88),Xgc,Xgc⟩⟩⟩,⟨⟨⟨Xlg,(zb 33 4 (by decide)),Xlg,Xlg⟩,⟨(R u23 Xlh 23),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),(R u23 Xlh 23),(R u23 Xlh 23)⟩,⟨Xaf,Xun,Xaf,Xaf⟩,⟨Xli,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Xli,Xli⟩⟩,⟨⟨(R u72 Xlj 72),XgY,(R u72 Xlj 72),(R u72 Xlj 72)⟩,⟨Xek,(zp true [14,35,59] [] 0 0 (by decide)),Xek,Xek⟩,⟨(R u45 Xlk 45),(R (zp false [18,30] [40] 0 0 (by decide)) u31 31),(R u45 Xlk 45),(R u45 Xlk 45)⟩,⟨(R (R Xll u88 88) u128 128),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),(R (R Xll u88 88) u128 128),(R (R Xll u88 88) u128 128)⟩⟩,⟨⟨Xlm,(zp true [21,25] [16] 1 0 (by decide)),Xlm,Xlm⟩,⟨Xab,(zp true [19,61,62] [] 0 0 (by decide)),Xab,Xab⟩,⟨(R u45 (R u14 Xln 14) 45),(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 (R u14 Xln 14) 45),(R u45 (R u14 Xln 14) 45)⟩,⟨(R XgJ u64 64),(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R XgJ u64 64),(R XgJ u64 64)⟩⟩,⟨⟨Xdx,(zp true [26,61] [16] 1 0 (by decide)),Xdx,Xdx⟩,⟨(R u106 Xlo 106),Xxw,(R u106 Xlo 106),(R u106 Xlo 106)⟩,⟨XbT,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),XbT,XbT⟩,⟨Xlp,(R (zp false [24,27,29] [] 0 0 (by decide)) u30 30),Xlp,Xlp⟩⟩⟩,⟨⟨⟨(R u12 Xlq 12),(zb 39 1 (by decide)),(R u12 Xlq 12),(R u12 Xlq 12)⟩,⟨(R u23 XdE 23),(zp true [14,19,25] [] 0 0 (by decide)),(R u23 XdE 23),(R u23 XdE 23)⟩,⟨Xlr,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Xlr,Xlr⟩,⟨Xls,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Xls,Xls⟩⟩,⟨⟨Xlt,(zp true [31] [16,32] 0 1 (by decide)),Xlt,Xlt⟩,⟨Xlu,Xwa,Xlu,Xlu⟩,⟨Xlv,(R (R (R Xvl u30 30) u64 64) u128 128),Xlv,Xlv⟩,⟨Xlw,(R (R (R Xul u64 64) u88 88) u128 128),Xlw,Xlw⟩⟩,⟨⟨(R u49 Xlx 49),(zp true [21,61] [16] 1 0 (by decide)),(R u49 Xlx 49),(R u49 Xlx 49)⟩,⟨(R (R XbR u78 78) u93 93),XuF,(R (R XbR u78 78) u93 93),(R (R XbR u78 78) u93 93)⟩,⟨(R (R Xly u16 16) u64 64),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R (R Xly u16 16) u64 64),(R (R Xly u16 16) u64 64)⟩,⟨(R u45 (R u29 Xfp 29) 45),(zp false [20,27,53] [] 0 0 (by decide)),(R u45 (R u29 Xfp 29) 45),(R u45 (R u29 Xfp 29) 45)⟩⟩,⟨⟨Xlz,(zp true [31,55] [16] 1 0 (by decide)),Xlz,Xlz⟩,⟨XlA,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),XlA,XlA⟩,⟨XlB,(R (R (R XvE u30 30) u64 64) u128 128),XlB,XlB⟩,⟨Xff,(R (zp false [27,29,57] [] 0 0 (by decide)) u30 30),Xff,Xff⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 23 5 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),bk65.1.1.1.2.2.2⟩,⟨(R (R XcM u87 87) u93 93),(zp true [35,61] [16] 1 0 (by decide)),(R (R XcM u87 87) u93 93),(R (R XcM u87 87) u93 93)⟩,⟨XlC,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),XlC,XlC⟩,⟨XlD,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),XlD,XlD⟩⟩,⟨⟨XlE,(zb 51 0 (by decide)),XlE,XlE⟩,⟨XlF,XuH,XlF,XlF⟩,⟨XlG,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),XlG,XlG⟩,⟨XlH,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u31 31),XlH,XlH⟩⟩,⟨⟨XlI,Xxl,XlI,XlI⟩,⟨XlJ,(zp true [19,26,31] [] 0 0 (by decide)),XlJ,XlJ⟩,⟨(R u43 (R u12 XlK 12) 43),(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u43 (R u12 XlK 12) 43),(R u43 (R u12 XlK 12) 43)⟩,⟨Xfe,(R (R (R (zp false [17,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),Xfe,Xfe⟩⟩,⟨⟨XcZ,(zp true [25,55] [16] 1 0 (by decide)),XcZ,XcZ⟩,⟨XlL,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),XlL,XlL⟩,⟨XlM,(zp false [5,24,53] [] 0 0 (by decide)),XlM,XlM⟩,⟨(R XlN u128 128),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R XlN u128 128),(R XlN u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,XgX,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.2.2.1.1⟩,⟨XlO,(zp true [38,61] [16] 1 0 (by decide)),XlO,XlO⟩,⟨XlP,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),XlP,XlP⟩,⟨XlQ,(R (zp false [9,30,53] [] 0 0 (by decide)) u31 31),XlQ,XlQ⟩⟩,⟨⟨XlR,XuK,XlR,XlR⟩,⟨XlS,Xut,XlS,XlS⟩,⟨XlT,(R (zp false [15,27] [40] 0 0 (by decide)) u16 16),XlT,XlT⟩,⟨XlU,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),XlU,XlU⟩⟩,⟨⟨(R (R XdL u78 78) u93 93),(zp true [19,31] [16] 1 0 (by decide)),(R (R XdL u78 78) u93 93),(R (R XdL u78 78) u93 93)⟩,⟨(R u12 Xbt 12),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u12 Xbt 12),(R u12 Xbt 12)⟩,⟨XlV,(R XuJ u88 88),XlV,XlV⟩,⟨XfX,(R (zp false [18,24,30] [] 0 0 (by decide)) u31 31),XfX,XfX⟩⟩,⟨⟨XlW,(zp true [26,38] [16] 1 0 (by decide)),XlW,XlW⟩,⟨(R u113 XaN 113),Xvz,(R u113 XaN 113),(R u113 XaN 113)⟩,⟨Xae,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Xae,Xae⟩,⟨(R XlX u128 128),(R (R XwH u31 31) u88 88),(R XlX u128 128),(R XlX u128 128)⟩⟩⟩,⟨⟨⟨XlY,(zb 35 0 (by decide)),XlY,XlY⟩,⟨(R u23 XlZ 23),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R u23 XlZ 23),(R u23 XlZ 23)⟩,⟨Xma,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Xma,Xma⟩,⟨Xmb,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Xmb,Xmb⟩⟩,⟨⟨(R u72 XeJ 72),XwB,(R u72 XeJ 72),(R u72 XeJ 72)⟩,⟨Xmc,XwC,Xmc,Xmc⟩,⟨(R u106 Xmd 106),(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),(R u106 Xmd 106),(R u106 Xmd 106)⟩,⟨Xme,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Xme,Xme⟩⟩,⟨⟨Xmf,(zp true [21,31] [16] 0 0 (by decide)),Xmf,Xmf⟩,⟨(R Xbh u76 76),Xub,(R Xbh u76 76),(R Xbh u76 76)⟩,⟨(R u109 (R u106 Xmg 106) 109),(zp false [5,6,54] [] 0 0 (by decide)),(R u109 (R u106 Xmg 106) 109),(R u109 (R u106 Xmg 106) 109)⟩,⟨Xmh,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Xmh,Xmh⟩⟩,⟨⟨XcT,(zp true [31,35] [16] 1 0 (by decide)),XcT,XcT⟩,⟨Xmi,Xug,Xmi,Xmi⟩,⟨Xmj,(R (R Xuv u30 30) u88 88),Xmj,Xmj⟩,⟨Xmk,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u31 31),Xmk,Xmk⟩⟩⟩,⟨⟨⟨(R u72 Xml 72),(zb 42 5 (by decide)),(R u72 Xml 72),(R u72 Xml 72)⟩,⟨(R Xmm u8 8),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R Xmm u8 8),(R Xmm u8 8)⟩,⟨Xmn,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Xmn,Xmn⟩,⟨XfZ,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),XfZ,XfZ⟩⟩,⟨⟨(R Xen u105 105),(zp true [14,19] [32] 0 0 (by decide)),(R Xen u105 105),(R Xen u105 105)⟩,⟨Xdq,Xvf,Xdq,Xdq⟩,⟨XbH,(zp false [39,57] [40] 0 0 (by decide)),XbH,XbH⟩,⟨XgS,(zp false [17,24,57] [] 0 0 (by decide)),XgS,XgS⟩⟩,⟨⟨(R u113 XeF 113),(zp true [21,62] [32] 0 0 (by decide)),(R u113 XeF 113),(R u113 XeF 113)⟩,⟨Xmo,Xym,Xmo,Xmo⟩,⟨Xbi,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xbi,Xbi⟩,⟨Xgw,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Xgw,Xgw⟩⟩,⟨⟨Xdb,(zp true [31,59] [32] 0 0 (by decide)),Xdb,Xdb⟩,⟨Xmp,(zp true [25,59,61] [] 0 0 (by decide)),Xmp,Xmp⟩,⟨Xmq,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Xmq,Xmq⟩,⟨Xfl,(R (zp false [27,30,53] [] 0 0 (by decide)) u31 31),Xfl,Xfl⟩⟩⟩⟩,⟨⟨⟨⟨Xfb,Xye,(R (R (R Xxu u30 30) u64 64) u128 128),Xfb⟩,⟨Xcq,(zp true [37,38] [32] 0 1 (by decide)),Xcq,Xcq⟩,⟨Xmr,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Xmr,Xmr⟩,⟨Xms,(R XuN u30 30),Xms,Xms⟩⟩,⟨⟨(R u14 Xmt 14),(zb 51 5 (by decide)),(R u14 Xmt 14),(R u14 Xmt 14)⟩,⟨Xey,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Xey,Xey⟩,⟨Xmu,Xwh,Xmu,Xmu⟩,⟨(R Xmv u87 87),(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),(R Xmv u87 87),(R Xmv u87 87)⟩⟩,⟨⟨(R u12 Xmw 12),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u12 Xmw 12),(R u12 Xmw 12)⟩,⟨(R u12 XdA 12),(zp true [19,26,59] [] 0 0 (by decide)),(R u12 XdA 12),(R u12 XdA 12)⟩,⟨(R u107 (R u106 Xmx 106) 107),(zp false [3,17,27] [] 0 0 (by decide)),(R u107 (R u106 Xmx 106) 107),(R u107 (R u106 Xmx 106) 107)⟩,⟨XgN,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),XgN,XgN⟩⟩,⟨⟨Xmy,(zp true [25,61] [16] 1 0 (by decide)),Xmy,Xmy⟩,⟨(R Xmz u88 88),Xxr,(R Xmz u88 88),(R Xmz u88 88)⟩,⟨XmA,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u128 128),XmA,XmA⟩,⟨(R XeQ u128 128),(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),(R XeQ u128 128),(R XeQ u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,XxF,(R (R Xvn u64 64) u128 128),bk65.1.2.1.1.2.2⟩,⟨XmB,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),XmB,XmB⟩,⟨Xcj,(zp true [31,35,62] [] 0 0 (by decide)),Xcj,Xcj⟩,⟨XmC,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),XmC,XmC⟩⟩,⟨⟨(R u23 Xcx 23),(zb 57 5 (by decide)),(R u23 Xcx 23),(R u23 Xcx 23)⟩,⟨XmD,XtB,XmD,XmD⟩,⟨(R u72 XmE 72),(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),(R u72 XmE 72),(R u72 XmE 72)⟩,⟨(R Xgi u64 64),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R Xgi u64 64),(R Xgi u64 64)⟩⟩,⟨⟨(R (R (R u14 (R XcH u13 13) 14) u16 16) u30 30),(R (zp true [19,47] [16] 0 0 (by decide)) u112 112),(R (R (R u14 (R XcH u13 13) 14) u16 16) u30 30),(R (R (R u14 (R XcH u13 13) 14) u16 16) u30 30)⟩,⟨XmF,(zp true [19,37,62] [] 0 0 (by decide)),XmF,XmF⟩,⟨XmG,Xxg,XmG,XmG⟩,⟨XmH,(zp false [18,27,51] [] 0 0 (by decide)),XmH,XmH⟩⟩,⟨⟨XmI,(R (zp true [26,47] [32] 0 0 (by decide)) u112 112),XmI,XmI⟩,⟨(R XmJ u42 42),XuI,(R XmJ u42 42),(R XmJ u42 42)⟩,⟨XmK,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u31 31),XmK,XmK⟩,⟨XgY,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),XgY,XgY⟩⟩⟩,⟨⟨⟨XmL,XuC,XmL,XmL⟩,⟨(R u23 XmM 23),(zp true [55,61] [32] 0 1 (by decide)),(R u23 XmM 23),(R u23 XmM 23)⟩,⟨XmN,XvK,XmN,XmN⟩,⟨XmO,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),XmO,XmO⟩⟩,⟨⟨(R u72 XeL 72),Xuw,(R u72 XeL 72),(R u72 XeL 72)⟩,⟨Xdi,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Xdi,Xdi⟩,⟨(R u106 (R XmP u105 105) 106),(R (R (zp false [23,30] [46] 0 0 (by decide)) u31 31) u88 88),(R u106 (R XmP u105 105) 106),(R u106 (R XmP u105 105) 106)⟩,⟨XmQ,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),XmQ,XmQ⟩⟩,⟨⟨XmR,(zp true [21,37] [32] 0 1 (by decide)),XmR,XmR⟩,⟨(R (R (R u29 (R Xai u13 13) 29) u30 30) u31 31),(zp true [21,26,37] [] 0 0 (by decide)),(R (R (R u29 (R Xai u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Xai u13 13) 29) u30 30) u31 31)⟩,⟨(R u45 XbC 45),(zp false [5,9,53] [] 0 0 (by decide)),(R u45 XbC 45),(R u45 XbC 45)⟩,⟨XgP,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),XgP,XgP⟩⟩,⟨⟨XmS,(zp true [31,37] [16] 1 0 (by decide)),XmS,XmS⟩,⟨XmT,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),XmT,XmT⟩,⟨XmU,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),XmU,XmU⟩,⟨Xgq,(R (zp false [24,30,53] [] 0 0 (by decide)) u31 31),Xgq,Xgq⟩⟩⟩,⟨⟨⟨(R u72 XmV 72),Xvm,(R u72 XmV 72),(R u72 XmV 72)⟩,⟨(R u29 XmW 29),Xwu,(R u29 XmW 29),(R u29 XmW 29)⟩,⟨XmX,(zp true [37,55,62] [] 0 0 (by decide)),XmX,XmX⟩,⟨XfE,(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u31 31) u88 88),XfE,XfE⟩⟩,⟨⟨(R u14 (R u12 Xev 12) 14),(zp true [14,25] [16] 1 0 (by decide)),(R u14 (R u12 Xev 12) 14),(R u14 (R u12 Xev 12) 14)⟩,⟨XeA,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),XeA,XeA⟩,⟨XmY,(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128),XmY,XmY⟩,⟨XmZ,(zp false [17,27,51] [] 0 0 (by decide)),XmZ,XmZ⟩⟩,⟨⟨Xna,(zp true [25,31] [16] 1 0 (by decide)),Xna,Xna⟩,⟨(R (R Xbv u87 87) u93 93),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R (R Xbv u87 87) u93 93),(R (R Xbv u87 87) u93 93)⟩,⟨Xnb,(zp false [5,20,27] [] 0 0 (by decide)),Xnb,Xnb⟩,⟨XgE,(R (R (R Xxp u30 30) u64 64) u128 128),XgE,XgE⟩⟩,⟨⟨(R Xnc u88 88),(zp true [31,62] [16] 0 0 (by decide)),(R Xnc u88 88),(R Xnc u88 88)⟩,⟨Xcb,XtT,Xcb,Xcb⟩,⟨Xnd,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xnd,Xnd⟩,⟨Xne,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xne,Xne⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xfn,(zb 19 2 (by decide)),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xfn⟩,⟨(R u29 (R u23 XdP 23) 29),(zp true [35,38] [32] 0 1 (by decide)),(R u29 (R u23 XdP 23) 29),(R u29 (R u23 XdP 23) 29)⟩,⟨Xnf,Xuk,Xnf,Xnf⟩,⟨Xng,(zp false [9,17,57] [] 0 0 (by decide)),Xng,Xng⟩⟩,⟨⟨Xnh,(zb 47 3 (by decide)),Xnh,Xnh⟩,⟨(R Xeq u93 93),XwI,(R Xeq u93 93),(R Xeq u93 93)⟩,⟨Xni,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Xni,Xni⟩,⟨(R u23 Xnj 23),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),(R u23 Xnj 23),(R u23 Xnj 23)⟩⟩,⟨⟨(R u43 (R u12 Xnk 12) 43),(zp true [14,26] [32] 0 1 (by decide)),(R u43 (R u12 Xnk 12) 43),(R u43 (R u12 Xnk 12) 43)⟩,⟨Xnl,(zp true [19,25,26] [] 0 0 (by decide)),Xnl,Xnl⟩,⟨Xnm,(R (zp false [3,6,30] [] 0 0 (by decide)) u31 31),Xnm,Xnm⟩,⟨(R u106 XeY 106),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),(R u106 XeY 106),(R u106 XeY 106)⟩⟩,⟨⟨Xnn,(zp true [25,35] [32] 0 1 (by decide)),Xnn,Xnn⟩,⟨Xno,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Xno,Xno⟩,⟨Xnp,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Xnp,Xnp⟩,⟨(R (R Xfi u30 30) u64 64),(R (R (R (zp false [20,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),(R (R Xfi u30 30) u64 64),(R (R Xfi u30 30) u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 26 4 (by decide)),(R (R (R (zp false [30,54,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),bk1.1.2.1.2.1.2⟩,⟨Xde,(zp true [37,55] [32] 0 1 (by decide)),Xde,Xde⟩,⟨Xnq,XvG,Xnq,Xnq⟩,⟨XaX,(zp false [9,27,39] [] 0 0 (by decide)),XaX,XaX⟩⟩,⟨⟨(R Xnr u8 8),(zb 53 4 (by decide)),(R Xnr u8 8),(R Xnr u8 8)⟩,⟨(R Xns u30 30),Xxv,(R Xns u30 30),(R Xns u30 30)⟩,⟨Xnt,(R (zp false [5,30] [46] 0 1 (by decide)) u31 31),Xnt,Xnt⟩,⟨Xnu,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Xnu,Xnu⟩⟩,⟨⟨(R (R u12 Xnv 12) u16 16),(zp true [14,61] [32] 0 1 (by decide)),(R (R u12 Xnv 12) u16 16),(R (R u12 Xnv 12) u16 16)⟩,⟨Xdc,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Xdc,Xdc⟩,⟨Xnw,(zp false [3,18,27] [] 0 0 (by decide)),Xnw,Xnw⟩,⟨XfO,(R (R XwT u30 30) u88 88),XfO,XfO⟩⟩,⟨⟨Xnx,(zp true [25,62] [32] 0 1 (by decide)),Xnx,Xnx⟩,⟨(R (R Xny u88 88) u128 128),Xww,(R (R Xny u88 88) u128 128),(R (R Xny u88 88) u128 128)⟩,⟨XaT,(R (R (R (zp false [5,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),XaT,XaT⟩,⟨(R Xfz u31 31),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88),(R Xfz u31 31),(R Xfz u31 31)⟩⟩⟩,⟨⟨⟨Xet,(zb 33 1 (by decide)),Xet,Xet⟩,⟨(R Xdm u88 88),(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(R Xdm u88 88),(R Xdm u88 88)⟩,⟨Xnz,Xwr,Xnz,Xnz⟩,⟨XnA,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),XnA,XnA⟩⟩,⟨⟨(R u72 XnB 72),Xvc,(R u72 XnB 72),(R u72 XnB 72)⟩,⟨Xcu,XtS,Xcu,Xcu⟩,⟨(R XnC u112 112),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R XnC u112 112),(R XnC u112 112)⟩,⟨(R XnD u128 128),(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XnD u128 128),(R XnD u128 128)⟩⟩,⟨⟨(R (R (R XdS u13 13) u16 16) u31 31),(zp true [19,61] [32] 0 1 (by decide)),(R (R (R XdS u13 13) u16 16) u31 31),(R (R (R XdS u13 13) u16 16) u31 31)⟩,⟨XbB,(zp true [19,55,59] [] 0 0 (by decide)),XbB,XbB⟩,⟨XnE,(R (R (R Xvb u30 30) u64 64) u128 128),XnE,XnE⟩,⟨(R XfC u64 64),(R (R (R XtI u30 30) u64 64) u128 128),(R XfC u64 64),(R XfC u64 64)⟩⟩,⟨⟨XcR,(zp true [26,55] [32] 0 1 (by decide)),XcR,XcR⟩,⟨(R u106 XnF 106),Xva,(R u106 XnF 106),(R u106 XnF 106)⟩,⟨XaO,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XaO,XaO⟩,⟨XbX,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XbX,XbX⟩⟩⟩,⟨⟨⟨XnG,XvQ,XnG,XnG⟩,⟨(R u23 XnH 23),(zp true [61,62] [16] 1 0 (by decide)),(R u23 XnH 23),(R u23 XnH 23)⟩,⟨XnI,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),XnI,XnI⟩,⟨XnJ,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),XnJ,XnJ⟩⟩,⟨⟨(R (R u72 XnK 72) u88 88),XtE,(R (R u72 XnK 72) u88 88),(R (R u72 XnK 72) u88 88)⟩,⟨XnL,Xyc,XnL,XnL⟩,⟨Xcd,(zp false [27,39] [40] 0 0 (by decide)),Xcd,Xcd⟩,⟨XnM,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),XnM,XnM⟩⟩,⟨⟨(R u49 XnN 49),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R u49 XnN 49),(R u49 XnN 49)⟩,⟨XnO,Xvy,XnO,XnO⟩,⟨(R u109 XnP 109),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u109 XnP 109),(R u109 XnP 109)⟩,⟨XnQ,(R (zp false [20,27,29] [] 0 0 (by decide)) u30 30),XnQ,XnQ⟩⟩,⟨⟨XnR,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),XnR,XnR⟩,⟨Xbx,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Xbx,Xbx⟩,⟨Xck,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u31 31),Xck,Xck⟩,⟨XfB,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u31 31),XfB,XfB⟩⟩⟩⟩,⟨⟨⟨⟨Xfv,(zb 23 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Xfv⟩,⟨(R (R Xeu u87 87) u93 93),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R Xeu u87 87) u93 93),(R (R Xeu u87 87) u93 93)⟩,⟨XnS,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),XnS,XnS⟩,⟨Xbm,(R (zp false [9,20,30] [] 0 0 (by decide)) u31 31),Xbm,Xbm⟩⟩,⟨⟨XnT,(zb 48 0 (by decide)),XnT,XnT⟩,⟨(R XnU u93 93),XwX,(R XnU u93 93),(R XnU u93 93)⟩,⟨XnV,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),XnV,XnV⟩,⟨XnW,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),XnW,XnW⟩⟩,⟨⟨XcX,(zp true [14,35] [32] 0 1 (by decide)),XcX,XcX⟩,⟨XeI,(zp true [19,25,59] [] 0 0 (by decide)),XeI,XeI⟩,⟨XnX,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u31 31),XnX,XnX⟩,⟨XnY,(R Xuy u30 30),XnY,XnY⟩⟩,⟨⟨XnZ,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),XnZ,XnZ⟩,⟨(R (R (R (R Xad u16 16) u30 30) u31 31) u64 64),(zp true [21,38,59] [] 0 0 (by decide)),(R (R (R (R Xad u16 16) u30 30) u31 31) u64 64),(R (R (R (R Xad u16 16) u30 30) u31 31) u64 64)⟩,⟨Xoa,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Xoa,Xoa⟩,⟨Xob,(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xob,Xob⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 28 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Xoc,(zp true [37,62] [32] 0 1 (by decide)),Xoc,Xoc⟩,⟨Xod,(zp true [26,61,62] [] 0 0 (by decide)),Xod,Xod⟩,⟨Xbf,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),Xbf,Xbf⟩⟩,⟨⟨(R u72 Xoe 72),XwM,(R u72 Xoe 72),(R u72 Xoe 72)⟩,⟨Xof,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Xof,Xof⟩,⟨Xog,(zp false [9,39] [40] 0 0 (by decide)),Xog,Xog⟩,⟨Xoh,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u31 31),Xoh,Xoh⟩⟩,⟨⟨(R (R u12 Xdf 12) u16 16),(zp true [19,25] [16] 1 0 (by decide)),(R (R u12 Xdf 12) u16 16),(R (R u12 Xdf 12) u16 16)⟩,⟨(R u12 XcE 12),XuU,(R u12 XcE 12),(R u12 XcE 12)⟩,⟨(R u45 (R Xao u13 13) 45),(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),(R u45 (R Xao u13 13) 45),(R u45 (R Xao u13 13) 45)⟩,⟨Xoi,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xoi,Xoi⟩⟩,⟨⟨(R XcB u87 87),(zp true [26,35] [32] 0 1 (by decide)),(R XcB u87 87),(R XcB u87 87)⟩,⟨(R u49 Xoj 49),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u49 Xoj 49),(R u49 Xoj 49)⟩,⟨Xbb,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xbb,Xbb⟩,⟨Xok,(R (R (R (R XxG u30 30) u64 64) u88 88) u128 128),Xok,Xok⟩⟩⟩,⟨⟨⟨Xol,(zb 33 5 (by decide)),Xol,Xol⟩,⟨(R u23 XcO 23),(R (zp true [47,61] [32] 0 0 (by decide)) u112 112),(R u23 XcO 23),(R u23 XcO 23)⟩,⟨Xom,XwG,Xom,Xom⟩,⟨Xon,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Xon,Xon⟩⟩,⟨⟨(R u72 Xoo 72),(zc 1 (by decide)),(R u72 Xoo 72),(R u72 Xoo 72)⟩,⟨XcC,Xxz,XcC,XcC⟩,⟨(R u106 Xop 106),(R (R (zp false [18,63] [40] 0 0 (by decide)) u64 64) u128 128),(R u106 Xop 106),(R u106 Xop 106)⟩,⟨(R (R Xoq u88 88) u128 128),(zp false [17,18,39] [] 0 0 (by decide)),(R (R Xoq u88 88) u128 128),(R (R Xoq u88 88) u128 128)⟩⟩,⟨⟨Xor,(zp true [21,25] [32] 0 1 (by decide)),Xor,Xor⟩,⟨(R XaE u76 76),(zp true [21,25,26] [] 0 0 (by decide)),(R XaE u76 76),(R XaE u76 76)⟩,⟨XbY,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),XbY,XbY⟩,⟨Xos,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xos,Xos⟩⟩,⟨⟨Xec,(zp true [26,61] [32] 0 1 (by decide)),Xec,Xec⟩,⟨Xar,(zp true [25,35,62] [] 0 0 (by decide)),Xar,Xar⟩,⟨Xas,(zp false [6,18,53] [] 0 0 (by decide)),Xas,Xas⟩,⟨Xot,(R (zp false [24,27,30] [] 0 0 (by decide)) u31 31),Xot,Xot⟩⟩⟩,⟨⟨⟨(R u12 Xou 12),(zb 42 0 (by decide)),(R u12 Xou 12),(R u12 Xou 12)⟩,⟨Xov,(zp true [14,19,26] [] 0 0 (by decide)),Xov,Xov⟩,⟨Xow,(zp true [35,55,59] [] 0 0 (by decide)),Xow,Xow⟩,⟨Xox,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Xox,Xox⟩⟩,⟨⟨Xdd,(R (zp true [47] [16,32] 1 0 (by decide)) u112 112),Xdd,Xdd⟩,⟨Xoy,Xxm,Xoy,Xoy⟩,⟨Xoz,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u30 30) u64 64) u128 128),Xoz,Xoz⟩,⟨XoA,(zp false [17,24,27] [] 0 0 (by decide)),XoA,XoA⟩⟩,⟨⟨(R u113 XcP 113),(zp true [21,61] [32] 0 1 (by decide)),(R u113 XcP 113),(R u113 XcP 113)⟩,⟨(R (R Xap u78 78) u93 93),(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),(R (R Xap u78 78) u93 93),(R (R Xap u78 78) u93 93)⟩,⟨(R (R XoB u16 16) u64 64),(R Xxx u30 30),(R (R XoB u16 16) u64 64),(R (R XoB u16 16) u64 64)⟩,⟨(R u45 (R u29 XoC 29) 45),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 (R u29 XoC 29) 45),(R u45 (R u29 XoC 29) 45)⟩⟩,⟨⟨XoD,XvI,XoD,XoD⟩,⟨XoE,Xya,XoE,XoE⟩,⟨XoF,(R (zp false [6,30,54] [] 0 0 (by decide)) u31 31),XoF,XoF⟩,⟨XfI,(R (R (R XvR u30 30) u64 64) u128 128),XfI,XfI⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 24 0 (by decide)),(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),bk65.1.1.2.1.1⟩,⟨Xds,(zp true [35,61] [32] 0 1 (by decide)),Xds,Xds⟩,⟨XoG,(zp true [26,38,55] [] 0 0 (by decide)),XoG,XoG⟩,⟨Xan,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Xan,Xan⟩⟩,⟨⟨XoH,(zb 51 1 (by decide)),XoH,XoH⟩,⟨XoI,XvS,XoI,XoI⟩,⟨XoJ,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),XoJ,XoJ⟩,⟨XoK,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),XoK,XoK⟩⟩,⟨⟨XoL,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),XoL,XoL⟩,⟨XoM,(zp true [19,26,35] [] 0 0 (by decide)),XoM,XoM⟩,⟨Xbg,XxJ,Xbg,Xbg⟩,⟨XfH,(zp false [17,39,51] [] 0 0 (by decide)),XfH,XfH⟩⟩,⟨⟨XoN,(zp true [25,55] [32] 0 1 (by decide)),XoN,XoN⟩,⟨XoO,(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),XoO,XoO⟩,⟨XoP,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),XoP,XoP⟩,⟨(R Xgo u128 128),(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R Xgo u128 128),(R Xgo u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,XtY,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.1.1.2.1⟩,⟨XoQ,XuT,XoQ,XoQ⟩,⟨XoR,XtG,XoR,XoR⟩,⟨Xcm,(R (R (R (zp false [9,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),Xcm,Xcm⟩⟩,⟨⟨(R u23 XoS 23),(zb 57 0 (by decide)),(R u23 XoS 23),(R u23 XoS 23)⟩,⟨XoT,XvC,XoT,XoT⟩,⟨(R u72 XoU 72),(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u31 31),(R u72 XoU 72),(R u72 XoU 72)⟩,⟨XoV,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),XoV,XoV⟩⟩,⟨⟨(R (R (R u14 (R XoW u13 13) 14) u16 16) u30 30),(zp true [19,31] [32] 0 1 (by decide)),(R (R (R u14 (R XoW u13 13) 14) u16 16) u30 30),(R (R (R u14 (R XoW u13 13) 14) u16 16) u30 30)⟩,⟨XoX,(zp true [19,35,62] [] 0 0 (by decide)),XoX,XoX⟩,⟨XoY,(R (R (R XvU u64 64) u88 88) u128 128),XoY,XoY⟩,⟨XoZ,(R (zp false [18,27,29] [] 0 0 (by decide)) u30 30),XoZ,XoZ⟩⟩,⟨⟨(R Xer u87 87),XwF,(R Xer u87 87),(R Xer u87 87)⟩,⟨Xbq,XwK,Xbq,Xbq⟩,⟨XaH,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),XaH,XaH⟩,⟨(R XfG u128 128),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u31 31) u88 88),(R XfG u128 128),(R XfG u128 128)⟩⟩⟩,⟨⟨⟨Xpa,Xvv,Xpa,Xpa⟩,⟨(R u23 Xpb 23),(R (zp true [47,62] [32] 0 0 (by decide)) u112 112),(R u23 Xpb 23),(R u23 Xpb 23)⟩,⟨Xpc,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Xpc,Xpc⟩,⟨Xpd,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Xpd,Xpd⟩⟩,⟨⟨(R u72 Xpe 72),(zb 61 2 (by decide)),(R u72 Xpe 72),(R u72 Xpe 72)⟩,⟨Xpf,XxO,Xpf,Xpf⟩,⟨(R u106 (R XbU u105 105) 106),(R (R (zp false [23,29] [40] 0 0 (by decide)) u30 30) u88 88),(R u106 (R XbU u105 105) 106),(R u106 (R XbU u105 105) 106)⟩,⟨Xpg,(R Xvd u30 30),Xpg,Xpg⟩⟩,⟨⟨Xph,(zp true [21,31] [16] 1 0 (by decide)),Xph,Xph⟩,⟨(R u29 Xpi 29),(zp true [21,25,61] [] 0 0 (by decide)),(R u29 Xpi 29),(R u29 Xpi 29)⟩,⟨(R u109 (R u106 Xpj 106) 109),(zp false [5,9,20] [] 0 0 (by decide)),(R u109 (R u106 Xpj 106) 109),(R u109 (R u106 Xpj 106) 109)⟩,⟨(R XfJ u128 128),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),(R XfJ u128 128),(R XfJ u128 128)⟩⟩,⟨⟨Xpk,(zp true [31,35] [32] 0 0 (by decide)),Xpk,Xpk⟩,⟨Xpl,Xvp,Xpl,Xpl⟩,⟨Xcc,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u31 31) u88 88),Xcc,Xcc⟩,⟨Xpm,(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),Xpm,Xpm⟩⟩⟩,⟨⟨⟨(R u72 Xpn 72),Xwi,(R u72 Xpn 72),(R u72 Xpn 72)⟩,⟨Xdg,(zp true [14,19,55] [] 0 0 (by decide)),Xdg,Xdg⟩,⟨Xpo,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Xpo,Xpo⟩,⟨XgD,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XgD,XgD⟩⟩,⟨⟨XcF,(zp true [14,21] [16] 1 0 (by decide)),XcF,XcF⟩,⟨XdV,(zp true [19,21,35] [] 0 0 (by decide)),XdV,XdV⟩,⟨Xcl,(R (R (zp false [39,63] [40] 0 0 (by decide)) u64 64) u128 128),Xcl,Xcl⟩,⟨(R u106 XeR 106),(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R u106 XeR 106),(R u106 XeR 106)⟩⟩,⟨⟨Xpp,(zp true [21,62] [32] 0 1 (by decide)),Xpp,Xpp⟩,⟨Xpq,Xtt,Xpq,Xpq⟩,⟨XbL,(zp false [5,18,54] [] 0 0 (by decide)),XbL,XbL⟩,⟨XeV,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),XeV,XeV⟩⟩,⟨⟨Xpr,XwU,Xpr,Xpr⟩,⟨Xps,(zp true [25,59,62] [] 0 0 (by decide)),Xps,Xps⟩,⟨Xag,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Xag,Xag⟩,⟨XfP,(R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),XfP,XfP⟩⟩⟩⟩,⟨⟨⟨⟨XfD,(zb 25 2 (by decide)),(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XfD⟩,⟨XcW,(R (zp true [37,47] [16] 0 0 (by decide)) u112 112),XcW,XcW⟩,⟨Xpt,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Xpt,Xpt⟩,⟨Xpu,(R (zp false [9,24,30] [] 0 0 (by decide)) u31 31),Xpu,Xpu⟩⟩,⟨⟨(R u14 Xpv 14),(zb 52 1 (by decide)),(R u14 Xpv 14),(R u14 Xpv 14)⟩,⟨Xpw,Xxd,Xpw,Xpw⟩,⟨Xpx,(zp true [59,61,62] [] 0 0 (by decide)),Xpx,Xpx⟩,⟨(R XeP u87 87),(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XeP u87 87),(R XeP u87 87)⟩⟩,⟨⟨(R u12 Xpy 12),(zp true [14,55] [32] 0 1 (by decide)),(R u12 Xpy 12),(R u12 Xpy 12)⟩,⟨Xpz,(zp true [19,26,62] [] 0 0 (by decide)),Xpz,Xpz⟩,⟨(R u107 (R u106 XpA 106) 107),(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),(R u107 (R u106 XpA 106) 107),(R u107 (R u106 XpA 106) 107)⟩,⟨XpB,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),XpB,XpB⟩⟩,⟨⟨(R u23 XpC 23),(zp true [25,61] [32] 0 1 (by decide)),(R u23 XpC 23),(R u23 XpC 23)⟩,⟨(R (R XpD u88 88) u128 128),Xuc,(R (R XpD u88 88) u128 128),(R (R XpD u88 88) u128 128)⟩,⟨XpE,(R XwA u30 30),XpE,XpE⟩,⟨Xfr,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Xfr,Xfr⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 4 (by decide)),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.2.1.2.1.1⟩,⟨XpF,(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),XpF,XpF⟩,⟨XpG,(zp true [31,37,38] [] 0 0 (by decide)),XpG,XpG⟩,⟨XpH,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u128 128),XpH,XpH⟩⟩,⟨⟨(R u72 XpI 72),(zc 2 (by decide)),(R u72 XpI 72),(R u72 XpI 72)⟩,⟨Xeb,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Xeb,Xeb⟩,⟨XpJ,(R (zp false [15,33] [46] 0 0 (by decide)) u16 16),XpJ,XpJ⟩,⟨XpK,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XpK,XpK⟩⟩,⟨⟨(R (R u14 (R XpL u13 13) 14) u30 30),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R (R u14 (R XpL u13 13) 14) u30 30),(R (R u14 (R XpL u13 13) 14) u30 30)⟩,⟨XpM,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),XpM,XpM⟩,⟨XpN,(R (R XtQ u64 64) u128 128),XpN,XpN⟩,⟨XpO,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128),XpO,XpO⟩⟩,⟨⟨Xdp,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Xdp,Xdp⟩,⟨(R u106 XpP 106),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R u106 XpP 106),(R u106 XpP 106)⟩,⟨XpQ,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),XpQ,XpQ⟩,⟨XpR,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XpR,XpR⟩⟩⟩,⟨⟨⟨XpS,XvL,XpS,XpS⟩,⟨(R u23 XeE 23),(zp true [55,62] [32] 0 1 (by decide)),(R u23 XeE 23),(R u23 XeE 23)⟩,⟨XpT,XwW,XpT,XpT⟩,⟨XpU,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XpU,XpU⟩⟩,⟨⟨(R (R u72 XpV 72) u88 88),XvF,(R (R u72 XpV 72) u88 88),(R (R u72 XpV 72) u88 88)⟩,⟨XpW,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),XpW,XpW⟩,⟨(R u106 (R XpX u105 105) 106),(R (zp false [23,39] [40] 0 0 (by decide)) u88 88),(R u106 (R XpX u105 105) 106),(R u106 (R XpX u105 105) 106)⟩,⟨(R Xfj u105 105),(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),(R Xfj u105 105),(R Xfj u105 105)⟩⟩,⟨⟨XpY,(zp true [21,38] [32] 0 1 (by decide)),XpY,XpY⟩,⟨(R (R u29 (R XpZ u13 13) 29) u30 30),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R (R u29 (R XpZ u13 13) 29) u30 30),(R (R u29 (R XpZ u13 13) 29) u30 30)⟩,⟨(R u45 Xcg 45),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 Xcg 45),(R u45 Xcg 45)⟩,⟨(R Xfm u128 128),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R Xfm u128 128),(R Xfm u128 128)⟩⟩,⟨⟨Xcv,(zp true [31,37] [32] 0 1 (by decide)),Xcv,Xcv⟩,⟨Xqa,Xuu,Xqa,Xqa⟩,⟨Xqb,(R (zp false [6,27,29] [] 0 0 (by decide)) u30 30),Xqb,Xqb⟩,⟨XgT,(R (R (R (zp false [24,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),XgT,XgT⟩⟩⟩,⟨⟨⟨(R Xqc u76 76),Xwx,(R Xqc u76 76),(R Xqc u76 76)⟩,⟨Xqd,(zp true [14,21,25] [] 0 0 (by decide)),Xqd,Xqd⟩,⟨Xbl,Xxa,Xbl,Xbl⟩,⟨XgK,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),XgK,XgK⟩⟩,⟨⟨(R u106 Xqe 106),(zp true [14,25] [32] 0 0 (by decide)),(R u106 Xqe 106),(R u106 Xqe 106)⟩,⟨XcS,Xwq,XcS,XcS⟩,⟨Xqf,(zp false [3,5,27] [] 0 0 (by decide)),Xqf,Xqf⟩,⟨(R u106 Xqg 106),(zp false [17,27,57] [] 0 0 (by decide)),(R u106 Xqg 106),(R u106 Xqg 106)⟩⟩,⟨⟨Xqh,(zp true [25,31] [32] 0 0 (by decide)),Xqh,Xqh⟩,⟨(R (R Xqi u87 87) u93 93),(zp true [21,35,59] [] 0 0 (by decide)),(R (R Xqi u87 87) u93 93),(R (R Xqi u87 87) u93 93)⟩,⟨XaM,(R Xuh u30 30),XaM,XaM⟩,⟨(R (R XfF u30 30) u64 64),(R (zp false [20,30,39] [] 0 0 (by decide)) u31 31),(R (R XfF u30 30) u64 64),(R (R XfF u30 30) u64 64)⟩⟩,⟨⟨(R Xel u88 88),Xyg,(R Xel u88 88),(R Xel u88 88)⟩,⟨Xqj,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Xqj,Xqj⟩,⟨Xqk,(zp false [9,17,24] [] 0 0 (by decide)),Xqk,Xqk⟩,⟨Xql,(zp false [27,51,53] [] 0 0 (by decide)),Xql,Xql⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨XfR,(zb 19 4 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u31 31),XfR⟩,⟨(R u29 (R u23 Xqm 23) 29),(R (zp true [35,47] [16] 0 0 (by decide)) u112 112),(R u29 (R u23 Xqm 23) 29),(R u29 (R u23 Xqm 23) 29)⟩,⟨Xqn,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Xqn,Xqn⟩,⟨Xqo,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xqo,Xqo⟩⟩,⟨⟨Xqp,(zb 47 4 (by decide)),Xqp,Xqp⟩,⟨(R XcI u93 93),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R XcI u93 93),(R XcI u93 93)⟩,⟨Xqq,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Xqq,Xqq⟩,⟨Xqr,(R (R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u88 88) u128 128),Xqr,Xqr⟩⟩,⟨⟨(R u43 (R u12 XeD 12) 43),(zp true [14,31] [16] 1 0 (by decide)),(R u43 (R u12 XeD 12) 43),(R u43 (R u12 XeD 12) 43)⟩,⟨Xqs,Xvu,Xqs,Xqs⟩,⟨Xqt,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Xqt,Xqt⟩,⟨Xqu,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),Xqu,Xqu⟩⟩,⟨⟨Xqv,(zp true [25,37] [32] 0 1 (by decide)),Xqv,Xqv⟩,⟨(R (R (R Xba u16 16) u30 30) u31 31),(zp true [21,37,59] [] 0 0 (by decide)),(R (R (R Xba u16 16) u30 30) u31 31),(R (R (R Xba u16 16) u30 30) u31 31)⟩,⟨XbS,(R (zp false [5,23,27] [] 0 0 (by decide)) u88 88),XbS,XbS⟩,⟨Xqw,(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xqw,Xqw⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 5 (by decide)),(R (R (R (zp false [30,57,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),bk1.1.2.1.2.2.1⟩,⟨XdK,(zp true [37,59] [32] 0 1 (by decide)),XdK,XdK⟩,⟨Xqx,XwS,Xqx,Xqx⟩,⟨XbA,(zp false [9,27,57] [] 0 0 (by decide)),XbA,XbA⟩⟩,⟨⟨(R u72 Xqy 72),(zb 53 5 (by decide)),(R u72 Xqy 72),(R u72 Xqy 72)⟩,⟨(R Xdw u30 30),Xuf,(R Xdw u30 30),(R Xdw u30 30)⟩,⟨Xqz,(zp false [6,20] [40] 0 0 (by decide)),Xqz,Xqz⟩,⟨Xgx,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u30 30) u64 64) u128 128),Xgx,Xgx⟩⟩,⟨⟨(R (R u12 Xeh 12) u16 16),(zp true [14,62] [32] 0 1 (by decide)),(R (R u12 Xeh 12) u16 16),(R (R u12 Xeh 12) u16 16)⟩,⟨(R u12 XdI 12),XwV,(R u12 XdI 12),(R u12 XdI 12)⟩,⟨XqA,Xtz,XqA,XqA⟩,⟨Xgr,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Xgr,Xgr⟩⟩,⟨⟨XqB,(zp true [26,31] [16] 1 0 (by decide)),XqB,XqB⟩,⟨XqC,(zp true [25,26,35] [] 0 0 (by decide)),XqC,XqC⟩,⟨Xbw,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xbw,Xbw⟩,⟨XqD,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88),XqD,XqD⟩⟩⟩,⟨⟨⟨XcL,(zb 33 2 (by decide)),XcL,XcL⟩,⟨XdR,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),XdR,XdR⟩,⟨XqE,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),XqE,XqE⟩,⟨XfS,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u31 31),XfS,XfS⟩⟩,⟨⟨(R XqF u87 87),Xxy,(R XqF u87 87),(R XqF u87 87)⟩,⟨Xda,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Xda,Xda⟩,⟨(R u45 XqG 45),(R (zp false [17,30] [46] 0 1 (by decide)) u31 31),(R u45 XqG 45),(R u45 XqG 45)⟩,⟨(R (R XqH u88 88) u128 128),(R Xxk u88 88),(R (R XqH u88 88) u128 128),(R (R XqH u88 88) u128 128)⟩⟩,⟨⟨(R (R Xex u16 16) u31 31),(zp true [19,62] [16] 1 0 (by decide)),(R (R Xex u16 16) u31 31),(R (R Xex u16 16) u31 31)⟩,⟨XqI,(zp true [19,59,61] [] 0 0 (by decide)),XqI,XqI⟩,⟨XqJ,(R (R (R (zp false [3,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),XqJ,XqJ⟩,⟨XqK,(R (R (R (zp false [18,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),XqK,XqK⟩⟩,⟨⟨XqL,(zp true [26,59] [16] 1 0 (by decide)),XqL,XqL⟩,⟨(R u106 XqM 106),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u106 XqM 106),(R u106 XqM 106)⟩,⟨Xbr,(zp false [6,17,20] [] 0 0 (by decide)),Xbr,Xbr⟩,⟨XqN,(R (R (R XvM u64 64) u88 88) u128 128),XqN,XqN⟩⟩⟩,⟨⟨⟨XqO,Xxb,XqO,XqO⟩,⟨(R u23 Xcs 23),(zp true [61,62] [32] 0 1 (by decide)),(R u23 Xcs 23),(R u23 Xcs 23)⟩,⟨XqP,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),XqP,XqP⟩,⟨XqQ,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u31 31),XqQ,XqQ⟩⟩,⟨⟨XqR,XuO,XqR,XqR⟩,⟨(R XqS u31 31),XtF,(R XqS u31 31),(R XqS u31 31)⟩,⟨XaB,(R (R (zp false [27,63] [40] 0 0 (by decide)) u64 64) u128 128),XaB,XaB⟩,⟨XqT,(R XxB u88 88),XqT,XqT⟩⟩,⟨⟨(R u49 XqU 49),(zp true [21,59] [16] 1 0 (by decide)),(R u49 XqU 49),(R u49 XqU 49)⟩,⟨XaL,XwJ,XaL,XaL⟩,⟨(R XqV u64 64),(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XqV u64 64),(R XqV u64 64)⟩,⟨(R u45 (R u29 XeO 29) 45),(R (zp false [20,27,30] [] 0 0 (by decide)) u31 31),(R u45 (R u29 XeO 29) 45),(R u45 (R u29 XeO 29) 45)⟩⟩,⟨⟨XqW,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),XqW,XqW⟩,⟨XqX,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),XqX,XqX⟩,⟨XqY,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),XqY,XqY⟩,⟨Xge,(R (zp false [27,29,39] [] 0 0 (by decide)) u30 30),Xge,Xge⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 2 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),bk65.1.1.2.1.2.1⟩,⟨(R XqZ u87 87),(zp true [35,55] [32] 0 1 (by decide)),(R XqZ u87 87),(R XqZ u87 87)⟩,⟨Xra,XwD,Xra,Xra⟩,⟨Xrb,(zp false [9,20,53] [] 0 0 (by decide)),Xrb,Xrb⟩⟩,⟨⟨Xrc,Xus,Xrc,Xrc⟩,⟨Xrd,Xyl,Xrd,Xrd⟩,⟨Xre,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Xre,Xre⟩,⟨Xrf,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xrf,Xrf⟩⟩,⟨⟨Xrg,(zp true [14,37] [16] 0 0 (by decide)),Xrg,Xrg⟩,⟨Xrh,(zp true [19,25,61] [] 0 0 (by decide)),Xrh,Xrh⟩,⟨Xri,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Xri,Xri⟩,⟨(R u106 XgH 106),(R (R (R XvH u30 30) u64 64) u128 128),(R u106 XgH 106),(R u106 XgH 106)⟩⟩,⟨⟨Xrj,(R (zp true [25,47] [32] 0 0 (by decide)) u112 112),Xrj,Xrj⟩,⟨(R (R (R XaG u16 16) u31 31) u64 64),XuV,(R (R (R XaG u16 16) u31 31) u64 64),(R (R (R XaG u16 16) u31 31) u64 64)⟩,⟨(R u113 Xaq 113),(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R u113 Xaq 113),(R u113 Xaq 113)⟩,⟨Xrk,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),Xrk,Xrk⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,Xxo,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.1.2.2.2⟩,⟨Xrl,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Xrl,Xrl⟩,⟨Xrm,Xyd,Xrm,Xrm⟩,⟨XbI,(R XvY u30 30),XbI,XbI⟩⟩,⟨⟨(R u72 Xrn 72),XxY,(R u72 Xrn 72),(R u72 Xrn 72)⟩,⟨Xro,XxK,Xro,Xro⟩,⟨(R Xrp u8 8),(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),(R Xrp u8 8),(R Xrp u8 8)⟩,⟨Xrq,(R (R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u31 31) u64 64) u128 128),Xrq,Xrq⟩⟩,⟨⟨Xrr,(zp true [19,25] [32] 0 1 (by decide)),Xrr,Xrr⟩,⟨Xrs,(zp true [19,35,37] [] 0 0 (by decide)),Xrs,Xrs⟩,⟨Xrt,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88),Xrt,Xrt⟩,⟨Xru,(zp false [18,24,27] [] 0 0 (by decide)),Xru,Xru⟩⟩,⟨⟨(R Xdh u87 87),(zp true [26,37] [16] 1 0 (by decide)),(R Xdh u87 87),(R Xdh u87 87)⟩,⟨(R u113 XbM 113),XxI,(R u113 XbM 113),(R u113 XbM 113)⟩,⟨XbE,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),XbE,XbE⟩,⟨(R XgG u128 128),(R (R (zp false [23,30,39] [] 0 0 (by decide)) u31 31) u88 88),(R XgG u128 128),(R XgG u128 128)⟩⟩⟩,⟨⟨⟨Xrv,(zb 34 0 (by decide)),Xrv,Xrv⟩,⟨(R u23 Xdu 23),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u23 Xdu 23),(R u23 Xdu 23)⟩,⟨Xrw,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Xrw,Xrw⟩,⟨Xrx,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xrx,Xrx⟩⟩,⟨⟨(R u72 Xry 72),Xui,(R u72 Xry 72),(R u72 Xry 72)⟩,⟨Xrz,Xuj,Xrz,Xrz⟩,⟨(R u106 XrA 106),(R (zp false [20,23] [40] 0 0 (by decide)) u88 88),(R u106 XrA 106),(R u106 XrA 106)⟩,⟨(R (R XrB u88 88) u128 128),XtU,(R (R XrB u88 88) u128 128),(R (R XrB u88 88) u128 128)⟩⟩,⟨⟨XrC,(zp true [21,26] [16] 1 0 (by decide)),XrC,XrC⟩,⟨(R XrD u76 76),Xwf,(R XrD u76 76),(R XrD u76 76)⟩,⟨(R u45 (R u14 Xaw 14) 45),(R (R Xwl u64 64) u128 128),(R u45 (R u14 Xaw 14) 45),(R u45 (R u14 Xaw 14) 45)⟩,⟨XrE,(zp false [18,53,54] [] 0 0 (by decide)),XrE,XrE⟩⟩,⟨⟨XeH,(zp true [26,62] [32] 0 1 (by decide)),XeH,XeH⟩,⟨XrF,(zp true [25,37,38] [] 0 0 (by decide)),XrF,XrF⟩,⟨XaV,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),XaV,XaV⟩,⟨XrG,(zp false [24,27,57] [] 0 0 (by decide)),XrG,XrG⟩⟩⟩,⟨⟨⟨(R u12 Xcp 12),XuX,(R u12 Xcp 12),(R u12 Xcp 12)⟩,⟨Xei,Xvi,Xei,Xei⟩,⟨XrH,(zp true [35,59,62] [] 0 0 (by decide)),XrH,XrH⟩,⟨Xfw,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Xfw,Xfw⟩⟩,⟨⟨XdJ,(zp true [14,19] [16] 0 0 (by decide)),XdJ,XdJ⟩,⟨Xes,(zp true [19,21,25] [] 0 0 (by decide)),Xes,Xes⟩,⟨XrI,(R (R (R (zp false [30,63] [46] 0 1 (by decide)) u31 31) u64 64) u128 128),XrI,XrI⟩,⟨(R XrJ u42 42),(R Xvt u30 30),(R XrJ u42 42),(R XrJ u42 42)⟩⟩,⟨⟨(R u113 Xdv 113),(zp true [21,62] [16] 0 0 (by decide)),(R u113 Xdv 113),(R u113 Xdv 113)⟩,⟨(R (R XrK u78 78) u93 93),XvO,(R (R XrK u78 78) u93 93),(R (R XrK u78 78) u93 93)⟩,⟨XrL,(R (zp false [5,17,30] [] 0 0 (by decide)) u31 31),XrL,XrL⟩,⟨(R u45 (R u29 XrM 29) 45),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u31 31),(R u45 (R u29 XrM 29) 45),(R u45 (R u29 XrM 29) 45)⟩⟩,⟨⟨XrN,(zp true [31,59] [16] 0 0 (by decide)),XrN,XrN⟩,⟨XrO,XtC,XrO,XrO⟩,⟨XrP,XwP,XrP,XrP⟩,⟨Xgl,(R (zp false [27,30,33] [] 0 0 (by decide)) u31 31),Xgl,Xgl⟩⟩⟩⟩,⟨⟨⟨⟨XgC,(zb 24 4 (by decide)),(R (R (R XuY u30 30) u64 64) u128 128),XgC⟩,⟨XdX,(zp true [35,62] [16] 1 0 (by decide)),XdX,XdX⟩,⟨XrQ,(zp true [26,38,59] [] 0 0 (by decide)),XrQ,XrQ⟩,⟨XaQ,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XaQ,XaQ⟩⟩,⟨⟨XrR,(zb 51 2 (by decide)),XrR,XrR⟩,⟨Xdo,(zp true [14,25,37] [] 0 0 (by decide)),Xdo,Xdo⟩,⟨XrS,XuW,XrS,XrS⟩,⟨XrT,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),XrT,XrT⟩⟩,⟨⟨XrU,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),XrU,XrU⟩,⟨(R u12 XcU 12),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u12 XcU 12),(R u12 XcU 12)⟩,⟨(R u43 (R u12 XbJ 12) 43),(zp false [3,17,20] [] 0 0 (by decide)),(R u43 (R u12 XbJ 12) 43),(R u43 (R u12 XbJ 12) 43)⟩,⟨Xgk,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xgk,Xgk⟩⟩,⟨⟨XdF,(zp true [25,59] [16] 1 0 (by decide)),XdF,XdF⟩,⟨XrV,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),XrV,XrV⟩,⟨XrW,(R (zp false [5,27,30] [] 0 0 (by decide)) u31 31),XrW,XrW⟩,⟨(R XgR u128 128),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u88 88),(R XgR u128 128),(R XgR u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,Xvg,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.2.1.2.1.2⟩,⟨XrX,Xwe,XrX,XrX⟩,⟨XrY,XuQ,XrY,XrY⟩,⟨XrZ,(zp false [9,39,57] [] 0 0 (by decide)),XrZ,XrZ⟩⟩,⟨⟨(R u23 Xsa 23),(zb 57 1 (by decide)),(R u23 Xsa 23),(R u23 Xsa 23)⟩,⟨Xsb,XwN,Xsb,Xsb⟩,⟨Xsc,(R (R (zp false [15,30] [46] 0 0 (by decide)) u16 16) u31 31),Xsc,Xsc⟩,⟨(R XgF u64 64),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R XgF u64 64),(R XgF u64 64)⟩⟩,⟨⟨(R (R u14 (R Xsd u13 13) 14) u16 16),(zp true [19,37] [32] 0 1 (by decide)),(R (R u14 (R Xsd u13 13) 14) u16 16),(R (R u14 (R Xsd u13 13) 14) u16 16)⟩,⟨XbW,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),XbW,XbW⟩,⟨Xse,(R (zp false [3,27,29] [] 0 0 (by decide)) u30 30),Xse,Xse⟩,⟨XgB,(R (zp false [18,27,30] [] 0 0 (by decide)) u31 31),XgB,XgB⟩⟩,⟨⟨Xsf,(R (zp true [26,47] [16] 0 0 (by decide)) u112 112),Xsf,Xsf⟩,⟨Xsg,XxW,Xsg,Xsg⟩,⟨Xbk,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Xbk,Xbk⟩,⟨Xsh,(R (R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u31 31) u64 64) u88 88) u128 128),Xsh,Xsh⟩⟩⟩,⟨⟨⟨Xsi,(zb 35 4 (by decide)),Xsi,Xsi⟩,⟨(R u23 XdZ 23),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u23 XdZ 23),(R u23 XdZ 23)⟩,⟨Xsj,XxT,Xsj,Xsj⟩,⟨Xgv,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Xgv,Xgv⟩⟩,⟨⟨(R u72 Xsk 72),(zb 61 3 (by decide)),(R u72 Xsk 72),(R u72 Xsk 72)⟩,⟨Xsl,(zp true [14,38,59] [] 0 0 (by decide)),Xsl,Xsl⟩,⟨(R u106 (R Xat u105 105) 106),(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u88 88),(R u106 (R Xat u105 105) 106),(R u106 (R Xat u105 105) 106)⟩,⟨XgM,(R (zp false [17,20,30] [] 0 0 (by decide)) u31 31),XgM,XgM⟩⟩,⟨⟨Xsm,(zp true [21,31] [32] 0 0 (by decide)),Xsm,Xsm⟩,⟨(R (R (R u29 (R Xsn u13 13) 29) u30 30) u31 31),Xvj,(R (R (R u29 (R Xsn u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Xsn u13 13) 29) u30 30) u31 31)⟩,⟨Xso,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Xso,Xso⟩,⟨(R Xsp u128 128),(R (R XuS u30 30) u88 88),(R Xsp u128 128),(R Xsp u128 128)⟩⟩,⟨⟨Xdz,XxR,Xdz,Xdz⟩,⟨Xsq,Xwz,Xsq,Xsq⟩,⟨Xsr,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Xsr,Xsr⟩,⟨Xss,(R Xyk u30 30),Xss,Xss⟩⟩⟩,⟨⟨⟨(R u72 Xst 72),Xxt,(R u72 Xst 72),(R u72 Xst 72)⟩,⟨(R u29 XdM 29),(zp true [14,19,59] [] 0 0 (by decide)),(R u29 XdM 29),(R u29 XdM 29)⟩,⟨Xsu,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Xsu,Xsu⟩,⟨Xsv,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88),Xsv,Xsv⟩⟩,⟨⟨(R u14 (R u12 Xdl 12) 14),(zp true [14,21] [32] 0 1 (by decide)),(R u14 (R u12 Xdl 12) 14),(R u14 (R u12 Xdl 12) 14)⟩,⟨Xsw,(zp true [19,21,37] [] 0 0 (by decide)),Xsw,Xsw⟩,⟨(R u43 Xaa 43),(zp false [51,54] [40] 0 0 (by decide)),(R u43 Xaa 43),(R u43 Xaa 43)⟩,⟨Xsx,(R (zp false [17,27,29] [] 0 0 (by decide)) u30 30),Xsx,Xsx⟩⟩,⟨⟨Xsy,(zp true [25,26] [16] 1 0 (by decide)),Xsy,Xsy⟩,⟨Xsz,(zp true [21,35,37] [] 0 0 (by decide)),Xsz,Xsz⟩,⟨XsA,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),XsA,XsA⟩,⟨Xfx,(R Xwd u30 30),Xfx,Xfx⟩⟩,⟨⟨XsB,(zp true [31,61] [16] 1 0 (by decide)),XsB,XsB⟩,⟨XsC,XvX,XsC,XsC⟩,⟨XsD,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),XsD,XsD⟩,⟨Xgs,(zp false [27,39,51] [] 0 0 (by decide)),Xgs,Xgs⟩⟩⟩⟩,⟨⟨⟨⟨Xgg,(zb 26 0 (by decide)),(R (R (R Xue u31 31) u64 64) u128 128),Xgg⟩,⟨XdC,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),XdC,XdC⟩,⟨XsE,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),XsE,XsE⟩,⟨XsF,(zp false [9,24,57] [] 0 0 (by decide)),XsF,XsF⟩⟩,⟨⟨(R u14 XsG 14),(zb 53 0 (by decide)),(R u14 XsG 14),(R u14 XsG 14)⟩,⟨XsH,XtO,XsH,XsH⟩,⟨XsI,(R (zp false [3,15] [40] 0 0 (by decide)) u16 16),XsI,XsI⟩,⟨(R Xfq u87 87),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u31 31),(R Xfq u87 87),(R Xfq u87 87)⟩⟩,⟨⟨(R u12 XsJ 12),(zp true [14,59] [16] 1 0 (by decide)),(R u12 XsJ 12),(R u12 XsJ 12)⟩,⟨(R u12 Xef 12),XxS,(R u12 Xef 12),(R u12 Xef 12)⟩,⟨XsK,XvA,XsK,XsK⟩,⟨XsL,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),XsL,XsL⟩⟩,⟨⟨(R u23 XsM 23),(zp true [25,62] [16] 0 0 (by decide)),(R u23 XsM 23),(R u23 XsM 23)⟩,⟨(R XsN u128 128),(zp true [21,59,61] [] 0 0 (by decide)),(R XsN u128 128),(R XsN u128 128)⟩,⟨XsO,(R (R (R XxM u30 30) u64 64) u128 128),XsO,XsO⟩,⟨(R (R XfV u31 31) u64 64),(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),(R (R XfV u31 31) u64 64),(R (R XfV u31 31) u64 64)⟩⟩⟩,⟨⟨⟨XsP,(zb 31 5 (by decide)),XsP,XsP⟩,⟨(R XcG u88 88),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R XcG u88 88),(R XcG u88 88)⟩,⟨XsQ,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),XsQ,XsQ⟩,⟨XsR,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),XsR,XsR⟩⟩,⟨⟨(R u72 XsS 72),XvV,(R u72 XsS 72),(R u72 XsS 72)⟩,⟨XeG,XuL,XeG,XeG⟩,⟨(R u72 XsT 72),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u72 XsT 72),(R u72 XsT 72)⟩,⟨XsU,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XsU,XsU⟩⟩,⟨⟨(R (R (R u14 XsV 14) u16 16) u30 30),(R (zp true [19,47] [32] 0 0 (by decide)) u112 112),(R (R (R u14 XsV 14) u16 16) u30 30),(R (R (R u14 XsV 14) u16 16) u30 30)⟩,⟨XaY,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),XaY,XaY⟩,⟨XsW,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),XsW,XsW⟩,⟨XsX,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u31 31),XsX,XsX⟩⟩,⟨⟨XdU,(zp true [26,55] [16] 0 0 (by decide)),XdU,XdU⟩,⟨XsY,XvT,XsY,XsY⟩,⟨XsZ,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),XsZ,XsZ⟩,⟨XgW,(R XxU u88 88),XgW,XgW⟩⟩⟩,⟨⟨⟨Xta,Xyj,Xta,Xta⟩,⟨(R (R u23 Xtb 23) u31 31),Xxq,(R (R u23 Xtb 23) u31 31),(R (R u23 Xtb 23) u31 31)⟩,⟨Xtc,Xyi,Xtc,Xtc⟩,⟨Xtd,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Xtd,Xtd⟩⟩,⟨⟨(R (R u72 Xte 72) u88 88),XwQ,(R (R u72 Xte 72) u88 88),(R (R u72 Xte 72) u88 88)⟩,⟨(R Xtf u31 31),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R Xtf u31 31),(R Xtf u31 31)⟩,⟨Xtg,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88) u128 128),Xtg,Xtg⟩,⟨XfM,(R (R Xwo u30 30) u88 88),XfM,XfM⟩⟩,⟨⟨(R u72 Xth 72),(R (zp true [21,47] [16] 0 0 (by decide)) u112 112),(R u72 Xth 72),(R u72 Xth 72)⟩,⟨(R (R u29 (R Xti u13 13) 29) u31 31),(zp true [21,26,55] [] 0 0 (by decide)),(R (R u29 (R Xti u13 13) 29) u31 31),(R (R u29 (R Xti u13 13) 29) u31 31)⟩,⟨(R u45 Xac 45),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u45 Xac 45),(R u45 Xac 45)⟩,⟨(R XfQ u128 128),(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R XfQ u128 128),(R XfQ u128 128)⟩⟩,⟨⟨Xtj,Xuz,Xtj,Xtj⟩,⟨Xtk,XvD,Xtk,Xtk⟩,⟨XaA,(zp false [6,27,39] [] 0 0 (by decide)),XaA,XaA⟩,⟨Xft,(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xft,Xft⟩⟩⟩,⟨⟨⟨Xtl,(zb 47 0 (by decide)),Xtl,Xtl⟩,⟨Xtm,XxH,Xtm,Xtm⟩,⟨XbO,XtL,XbO,XbO⟩,⟨(R u23 Xfh 23),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),(R u23 Xfh 23),(R u23 Xfh 23)⟩⟩,⟨⟨(R u106 XcN 106),(zp true [14,26] [16] 0 0 (by decide)),(R u106 XcN 106),(R u106 XcN 106)⟩,⟨Xtn,XxD,Xtn,Xtn⟩,⟨Xto,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),Xto,Xto⟩,⟨Xfs,(R (R XwE u64 64) u128 128),Xfs,Xfs⟩⟩,⟨⟨Xtp,(zp true [25,31] [32] 0 1 (by decide)),Xtp,Xtp⟩,⟨(R XbZ u93 93),(zp true [21,35,61] [] 0 0 (by decide)),(R XbZ u93 93),(R XbZ u93 93)⟩,⟨Xtq,(R (zp false [5,20,30] [] 0 0 (by decide)) u31 31),Xtq,Xtq⟩,⟨(R (R Xgh u30 30) u64 64),(R (zp false [20,30,51] [] 0 0 (by decide)) u31 31),(R (R Xgh u30 30) u64 64),(R (R Xgh u30 30) u64 64)⟩⟩,⟨⟨(R XcD u88 88),(zp true [31,62] [32] 0 0 (by decide)),(R XcD u88 88),(R XcD u88 88)⟩,⟨Xaz,Xwn,Xaz,Xaz⟩,⟨Xtr,(zp false [9,17,27] [] 0 0 (by decide)),Xtr,Xtr⟩,⟨Xts,(R (R Xxc u64 64) u128 128),Xts,Xts⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
