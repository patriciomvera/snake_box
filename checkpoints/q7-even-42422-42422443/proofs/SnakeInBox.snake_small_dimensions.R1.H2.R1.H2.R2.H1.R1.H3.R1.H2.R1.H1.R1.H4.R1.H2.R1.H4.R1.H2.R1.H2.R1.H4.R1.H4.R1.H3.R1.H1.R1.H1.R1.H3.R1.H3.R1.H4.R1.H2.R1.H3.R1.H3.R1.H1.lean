import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s27543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 15772115107) (lf 8855274910680699322396) (lf 15772115107) (lf 15772115107)) (node (lf 8120885333) (lf 13154803744) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 1062934181703024666) (lf 8389566517) (lf 8389566517))) (node (node (lf 13490266249) (lf 954870334929666092) (lf 13490266249) (lf 13490266249)) (node (lf 1515671) (lf 1080973873006903336) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 5239505895649074839560) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606910172) (lf 8191246171619522560036) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 8265006138411358617658) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 8781641045777941495816) (lf 131407143297191) (lf 131407143297191)) (lf 9482770504547611443392)) (node (node (lf 53328528777241) (lf 9150449835259330035736) (lf 53328528777241) (lf 53328528777241)) (node (lf 647179) (lf 98415417753608) (lf 647179) (lf 647179)) (node (lf 69826572574767) (lf 8781650055176219508748) (lf 69826572574767) (lf 69826572574767)) (lf 3408193))) (node (node (node (lf 1335443) (lf 1026927927625547800) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 9371909845535072895004) (lf 11611185293) (lf 11611185293)) (node (lf 14967087323) (lf 1062947929356861476) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 9445732849527552720922) (lf 974951) (lf 974951))) (node (node (lf 9961593097067773902854) (lf 109964250480692) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639541) (lf 8264952087519248678956) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051105) (lf 7305550239107557474312) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106302) (lf 1062958370958917692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143888236557) (lf 1117019164512288870) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325151) (lf 8855446067257749012544) (lf 17114325151) (lf 17114325151)) (node (lf 16711983273) (lf 8781289767206029213708) (lf 16711983273) (lf 16711983273)) (lf 3211535)) (node (node (lf 55528894308389) (lf 6862900449926877265948) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695943) (lf 1153057303420731400) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017742) (lf 999877188910317582) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3277145))) (node (node (node (lf 1613957) (lf 1026927927893983260) (lf 1613957) (lf 1613957)) (node (lf 3154485289) (lf 7895981169550786134046) (lf 3154485289) (lf 3154485289)) (node (lf 12839492374438441861148) (lf 135802975191110) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 130849266171936) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537345171) (lf 954870336271843392) (lf 10537345171) (lf 10537345171)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 738665108095631368) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590881) (lf 1153030369412382790) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 120956816408716) (lf 8264843990133075312664) (lf 120956816408716) (lf 120956816408716)) (node (lf 1614019) (lf 1117010368754810966) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1062926485121400844) (lf 16846266603) (lf 16846266603)) (lf 3195173)) (node (node (lf 8412490009117514285188) (lf 6420241642551826022428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1974473) (lf 1112511163147206668) (lf 1974473) (lf 1974473)) (node (lf 1974511) (lf 1071934784022216718) (lf 1974511) (lf 1974511)) (lf 3457381))) (node (node (node (lf 13355835527) (lf 878307491728326696) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 900815594260381736) (lf 483379) (lf 483379)) (node (lf 1135028616763703452) (lf 1112511168515915868) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889361469) (lf 1071978764487606304) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 954862087519273092) (lf 131954818703472) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 68723570860061) (lf 1144024268192858158) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 990866690986704904) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969537) (lf 8707863122861712195676) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606218076303) (lf 9297915701458217795608) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093634) (lf 9150593984532266614870) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314358828) (lf 891820487754694668) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3522869)) (node (node (lf 1384489) (lf 8412499009715336232988) (lf 1384489) (lf 1384489)) (node (lf 14832804037) (lf 1062947927880466446) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 8781650056275731136526) (lf 2056439) (lf 2056439)) (lf 3342703)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 128655344107682) (lf 7896071240443822080028) (lf 128655344107682) (lf 128655344107682)) (node (lf 8120885273) (lf 135802974158880) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 990899680496549914) (lf 16980582645) (lf 16980582645))) (node (node (lf 122891) (lf 1116999921515298860) (lf 122891) (lf 122891)) (node (lf 1466519) (lf 9150539916047970631720) (lf 1466519) (lf 1466519)) (node (lf 122610245099679) (lf 882782501905465352) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023726687) (lf 8781650068370359042084) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 32437673631771) (lf 1080987063388209163) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 1144024268998164538) (lf 8523341883) (lf 8523341883)) (node (lf 15504023753) (lf 9445732839631948070920) (lf 15504023753) (lf 15504023753)) (lf 3178761)) (node (node (lf 10625756950164884652056) (lf 1080973871933161496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1794255) (lf 135798813327368) (lf 1794255) (lf 1794255)) (node (lf 110620845065368920025317422) (lf 9445804899425009385484) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211591))) (node (node (node (lf 1089541) (lf 1135014318682636312) (lf 1089541) (lf 1089541)) (node (lf 129753983254668) (lf 8486529180390187106332) (lf 129753983254668) (lf 129753983254668)) (node (lf 14967070931) (lf 16577495100) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 107763145670688) (lf 2023655) (lf 2023655))) (node (node (lf 11745222791) (lf 1080971125033140276) (lf 11745222791) (lf 11745222791)) (node (lf 8120639529) (lf 9150422824656682041388) (lf 8120639529) (lf 8120639529)) (node (lf 8657838173) (lf 8781289765007005958152) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 1062970465587003452) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 1135039060579942512) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575997) (lf 8855464081656258527296) (lf 8657575997) (lf 8657575997)) (node (lf 16174882985) (lf 882790198755409932) (lf 16174882985) (lf 16174882985)) (lf 3326223)) (node (node (lf 88255274378863047984037892) (lf 8264852999531353325596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972615) (lf 1112473779751305228) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 738668408241160206) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293533))) (node (node (node (lf 1543577607) (lf 1144021518205829148) (lf 1543577607) (lf 1543577607)) (node (lf 7583686697) (lf 963880282023968798) (lf 7583686697) (lf 7583686697)) (node (lf 139103322218715) (lf 129755526881388) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816747) (lf 122058944790560) (lf 17114816747) (lf 17114816747))) (node (node (lf 12147990681) (lf 1035935129564659776) (lf 12147990681) (lf 12147990681)) (node (lf 12819325083) (lf 9150395804158429397038) (lf 12819325083) (lf 12819325083)) (node (lf 1603345246266892386) (lf 990866690986475528) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 70926889394241) (lf 1153042464040288348) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 34636831121435) (lf 9297861658262689251352) (lf 34636831121435) (lf 34636831121435)) (node (lf 1026937276696404162) (lf 1135030264822464608) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958123) (lf 7305649320498383061004) (lf 1958123) (lf 1958123)) (lf 3457321)) (node (node (lf 6912548903) (lf 7822194192156302082076) (lf 6912548903) (lf 6912548903)) (node (lf 14430150867) (lf 1153057303689166860) (lf 14430150867) (lf 14430150867)) (node (lf 17248952557) (lf 999906878946000910) (lf 17248952557) (lf 17248952557)) (lf 3424615))) (node (node (node (lf 1122313) (lf 1026927928699289640) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 6862999535715749363752) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 1112519964609069148) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 1153052355081388064) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671562903) (lf 963886881576763476) (lf 10671562903) (lf 10671562903)) (node (lf 35738221912093) (lf 9298276001523035996206) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081079493) (lf 1152996279987961864) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751841) (lf 9445804943405474496604) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 855771350710796430) (lf 7822194189957278826520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512069) (lf 9372026976508780085344) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823917) (lf 1071964472849842188) (lf 132507057823917) (lf 132507057823917)) (lf 3473719)) (node (node (lf 11342766217) (lf 9297942725255005323292) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 1153019920428040206) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 738675003700281370) (lf 2056371) (lf 2056371)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 3020201997) (lf 9298023790048298139676) (lf 3020201997) (lf 3020201997)) (node (lf 8120967193) (lf 135805524607008) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 1153029267082182682) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206988890263601156) (lf 109964250431534) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1368215) (lf 9298167911833444024360) (lf 1368215) (lf 1368215)) (node (lf 8265145767599913156766) (lf 8707493781512778776584) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 108864805060668) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 102815008776339) (lf 1144037459110920259) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575599) (lf 1008916280579457088) (lf 12953575599) (lf 12953575599)) (node (lf 16175128745) (lf 639588115048153100) (lf 16175128745) (lf 16175128745)) (lf 3326217)) (node (node (lf 1335331) (lf 8265096191712208519192) (lf 1335331) (lf 1335331)) (node (lf 1925339) (lf 135802840481800) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 882790198889627662) (lf 140203907735783) (lf 140203907735783)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 878297595318222876) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 9371972895929856196636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16846119067) (lf 129754385449020) (lf 16846119067) (lf 16846119067)) (node (lf 17249018101) (lf 1062939679260966944) (lf 17249018101) (lf 17249018101))) (node (node (lf 1171593) (lf 878307492936286266) (lf 1171593) (lf 1171593)) (node (lf 12416622745) (lf 8265006130714777223212) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 693629113432489992) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841345) (lf 1071978764487606332) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 51131384602653) (lf 1144050657881211000) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953567416) (lf 9298239982621621616704) (lf 12953567416) (lf 12953567416)) (node (lf 1080990369708572840) (lf 8781343810401557757964) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3490077)) (node (node (lf 99517145063587) (lf 6346436651858344083484) (lf 99517145063587) (lf 99517145063587)) (node (lf 14966972559) (lf 98415686418444) (lf 14966972559) (lf 14966972559)) (node (lf 7584211053) (lf 8191093037137563779086) (lf 7584211053) (lf 7584211053)) (lf 3244383))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 2617368583) (lf 2617368583)) (node (lf 7583834157) (lf 8855401012569777553438) (lf 7583834157) (lf 7583834157)) (node (lf 139103053766813) (lf 140750643159168) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 990900775847247904) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295670937) (lf 1144021520621748288) (lf 14295670937) (lf 14295670937)) (node (lf 35738222026797) (lf 9297996778346138517550) (lf 35738222026797) (lf 35738222026797)) (node (lf 1603345246266892324) (lf 1152996279987732488) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 70926084087873) (lf 1071986466840494188) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 52229017165839) (lf 8264852997332330070040) (lf 52229017165839) (lf 52229017165839)) (node (lf 1630279) (lf 1117024662405972080) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 9445471633052583362572) (lf 68727060930667) (lf 68727060930667)) (lf 3211569)) (node (node (lf 11342766215) (lf 8855211860285916020764) (lf 11342766215) (lf 11342766215)) (node (lf 8043744303020015894674) (lf 1112479277443743758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 8117459183229922230286) (lf 811091) (lf 811091)) (lf 3244397))) (node (node (node (lf 1188972293469052934) (lf 1135014319756378152) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11363716797751741530148) (lf 9297996775047603634216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105784551419033653416149022) (lf 1112518865231642718) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180253) (lf 1062939679261163556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 1117009268907638868) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 8265006135112823734324) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1062957273326649352) (lf 1892455) (lf 1892455)) (node (lf 141304224555201) (lf 9445804952201567518828) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999903581552427150) (lf 7084387477402337886232) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13490512009) (lf 9298276037806919712880) (lf 13490512009) (lf 13490512009)) (node (lf 1080994218402152620) (lf 8707754992490189996044) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506491)) (node (node (lf 828755251310133384) (lf 900818891990007836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122609976631447) (lf 135800021057562) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 990876586591125530) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 109964250251288) (lf 1597573) (lf 1597573)) (node (lf 7315234829) (lf 1144024266984898588) (lf 7315234829) (lf 7315234829)) (node (lf 1794139) (lf 98417297031204) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 8191345245313766752282) (lf 16443547829) (lf 16443547829))) (node (node (lf 11611119757) (lf 1135014320159031342) (lf 11611119757) (lf 11611119757)) (node (lf 1515577) (lf 9372080988917983051816) (lf 1515577) (lf 1515577)) (node (lf 9371950412022486253726) (lf 639585916024897544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358756543) (lf 130855037943868) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 981886983952629915) (lf 1117018065000661092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1135017070146060352) (lf 12819325087) (lf 12819325087)) (node (lf 16712081637) (lf 7305550241306580729868) (lf 16712081637) (lf 16712081637)) (lf 3260685)) (node (node (lf 1859747) (lf 9150593950447406153752) (lf 1859747) (lf 1859747)) (node (lf 5302181903) (lf 1062947927477813256) (lf 5302181903) (lf 5302181903)) (node (lf 140203773485287) (lf 78069352366094) (lf 140203773485287) (lf 140203773485287)) (lf 3293515))) (node (node (node (lf 1155205) (lf 109964250284060) (lf 1155205) (lf 1155205)) (node (lf 16040583343) (lf 9298275991627431346204) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057693) (lf 140749501890620) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 108856349261856) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 1080971125435793466) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 1144024268058640428) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 8191047997842755108872) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023743073) (lf 990900782826750022) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10537361549) (lf 6641530511643681980440) (lf 10537361549) (lf 10537361549)) (node (lf 140750441922744) (lf 9372081002112122585152) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925227) (lf 107761535025164) (lf 1925227) (lf 1925227)) (lf 3244321)) (node (node (lf 95119098552453) (lf 8412471988117571960860) (lf 95119098552453) (lf 95119098552453)) (node (lf 1843407) (lf 1112497969007476748) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 107761669472270) (lf 16175194349) (lf 16175194349)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667130412) (lf 8264916056523206393896) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 139103053717661) (lf 1112518863621029958) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019261) (lf 999920069864292384) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 954848893111255172) (lf 125357748936804) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 33539064504349) (lf 9298023799943902789678) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681093) (lf 8191093033839028895752) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002337) (lf 8707854103567829532742) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 86441664369572614550765582) (lf 900812294651707416) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12027736550504384708614) (lf 1144052857240010876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792429613) (lf 999876089398919180) (lf 68726792429613) (lf 68726792429613)) (lf 3375413)) (node (node (lf 11745419399) (lf 6862972507520915324956) (lf 11745419399) (lf 11745419399)) (node (lf 121510330785989) (lf 990869989521514510) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 8707854072781503954958) (lf 2056437) (lf 2056437)) (lf 3162479))) (node (node (node (lf 110511187370119) (lf 878304193461829676) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104730989123072213014) (lf 9298023796645367906344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195735) (lf 1071986465699643500) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 999906880422395940) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7895918115861830975622) (lf 1035945575126450262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95509714830349899516968988) (lf 1135017069340753972) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007367) (lf 8191246156226359771144) (lf 15504007367) (lf 15504007367)) (lf 9482770506747171700960)) (node (node (lf 35736342749209) (lf 9150422813661565763608) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490495625) (lf 806221308240166920) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8707854071681992327180) (lf 1957999) (lf 1957999)) (lf 3309885)) (node (node (lf 15772000419) (lf 900822190524940316) (lf 15772000419) (lf 15772000419)) (node (lf 1108003719927611542) (lf 1112518860668239898) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131093) (lf 107762474778650) (lf 8121131093) (lf 8121131093)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 102266259734690) (lf 9150422815860589019164) (lf 102266259734690) (lf 102266259734690)) (node (lf 5839167513) (lf 13154312224) (lf 5839167513) (lf 5839167513)) (node (lf 7852564565) (lf 1071941381091983386) (lf 7852564565) (lf 7852564565))) (node (node (lf 110512261243017) (lf 1026927928967725100) (lf 110512261243017) (lf 110512261243017)) (node (lf 2023609) (lf 1144024267790204968) (lf 2023609) (lf 2023609)) (node (lf 140202833862863) (lf 5682227753418909384712) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548161054703836) (lf 9445624768634053771300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416393353) (lf 1144031966183538774) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 9150449853951027707962) (lf 8523358271) (lf 8523358271)) (node (lf 9076870067985174806694) (lf 9445723832432693313544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482761497348356702400)) (node (node (lf 53330676293661) (lf 9371810764144247308312) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 74774776905736) (lf 876635) (lf 876635)) (node (lf 69826438324271) (lf 9445732841830971326476) (lf 69826438324271) (lf 69826438324271)) (lf 3522881))) (node (node (node (lf 1597587) (lf 1035935126880305176) (lf 1597587) (lf 1597587)) (node (lf 15906218149) (lf 8855446047466539712540) (lf 15906218149) (lf 15906218149)) (node (lf 14832853203) (lf 1071955128611618852) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 8781713113267584204826) (lf 974935) (lf 974935))) (node (node (lf 9961593105863866925062) (lf 963877534721294388) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 8117206978352254140424) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099733975230) (lf 1071965570347876412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537319477275) (lf 1135033563021803622) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 15369576617) (lf 9445372553860781031436) (lf 15369576617) (lf 15369576617)) (lf 3244303)) (node (node (lf 55528894341157) (lf 7084261378811794538524) (lf 55528894341157) (lf 55528894341157)) (node (lf 1827023) (lf 806222408020246540) (lf 1827023) (lf 1827023)) (node (lf 9372026984762366017710) (lf 1062927584633028622) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178845))) (node (node (node (lf 13221798021) (lf 1080971123422527516) (lf 13221798021) (lf 13221798021)) (node (lf 4362461229) (lf 8264916051025648255006) (lf 4362461229) (lf 4362461229)) (node (lf 12839492372788973043740) (lf 120959433859164) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 140746078781472) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957907) (lf 963877535526600768) (lf 12147957907) (lf 12147957907)) (node (lf 11585104751533025091634) (lf 9298167914032467279916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15772442787) (lf 74770817482760) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590849) (lf 999920076709412956) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1302559) (lf 8412417942723020161048) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 1144031966519083094) (lf 1630403) (lf 1630403)) (node (lf 1941739) (lf 1071933684510359564) (lf 1941739) (lf 1941739)) (lf 3227941)) (node (node (lf 8412526037914533249156) (lf 6641602571436743295004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1974497) (lf 1062947927746248716) (lf 1974497) (lf 1974497)) (node (lf 17248952559) (lf 1152999578522845198) (lf 17248952559) (lf 17248952559)) (lf 3539301))) (node (node (node (lf 13355901063) (lf 109964250382376) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 8264925063722461151272) (lf 1482931) (lf 1482931)) (node (lf 1135030266232471708) (lf 1062970470351863900) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329366077) (lf 1153043558988234784) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 136352865214584) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977645) (lf 8855446057362144362542) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 999873890375663624) (lf 16443547845) (lf 16443547845)) (node (lf 141304358904001) (lf 8781650099156684619868) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 122608365592731) (lf 9371702677753190219800) (lf 122608365592731) (lf 122608365592731)) (node (lf 7896134315035445444742) (lf 9372026971011221946454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639781) (lf 990899679557025804) (lf 139104127639781) (lf 139104127639781)) (lf 3359031)) (node (node (lf 2751766537) (lf 8486285986010308657180) (lf 2751766537) (lf 2751766537)) (node (lf 16443482325) (lf 1112518859862933518) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 9445732842930482954254) (lf 2023635) (lf 2023635)) (lf 3457393)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 128655344124066) (lf 8265006121918684200988) (lf 128655344124066) (lf 128655344124066)) (node (lf 8120967253) (lf 120958292295712) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 999906879751307290) (lf 16712114405) (lf 16712114405))) (node (node (lf 221195) (lf 1135014320024813612) (lf 221195) (lf 221195)) (node (lf 1564839) (lf 8265105207707556298792) (lf 1564839) (lf 1564839)) (node (lf 140202699612319) (lf 7305541231908302716936) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747998) (lf 9445732855025110859812) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85232590831888008332066826) (lf 1080987068958376032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341871) (lf 9298167921729048674362) (lf 8523341871) (lf 8523341871)) (node (lf 15504023721) (lf 8781713103371979554824) (lf 15504023721) (lf 15504023721)) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 1117002668952191000) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1925327) (lf 107761266745352) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567638062) (lf 693632410088325134) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3227975))) (node (node (node (lf 872488965) (lf 878288799225069596) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8855464061865049227292) (lf 1433647) (lf 1433647)) (node (lf 16846151899) (lf 120958292295740) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 891802890870751264) (lf 2023639) (lf 2023639))) (node (node (lf 11745353871) (lf 1116999922052169780) (lf 11745353871) (lf 11745353871)) (node (lf 8120639513) (lf 900825490133614636) (lf 8120639513) (lf 8120639513)) (node (lf 6510321697) (lf 9445372551661757775880) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841401) (lf 1071977664975962172) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 51131384569883) (lf 1144046255204073539) (lf 51131384569883) (lf 51131384569883)) (node (lf 70922862567457) (lf 9298194946625347829824) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711753897) (lf 7305604284502109274124) (lf 16711753897) (lf 16711753897)) (lf 3162395)) (node (node (lf 88255274414891845003001860) (lf 8412426952121298173980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040714439) (lf 98415686189068) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 882795696447848462) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342685))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 2617319431) (lf 2617319431)) (node (lf 7583834159) (lf 1117002669354844190) (lf 7583834159) (lf 7583834159)) (node (lf 123709890977949) (lf 135805525327980) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816731) (lf 129755526299680) (lf 17114816731) (lf 17114816731))) (node (node (lf 14295474329) (lf 1080971125838446656) (lf 14295474329) (lf 14295474329)) (node (lf 16845856923) (lf 9297969756748374245422) (lf 16845856923) (lf 16845856923)) (node (lf 13134604257418382426148) (lf 999873890375434248) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926621089889) (lf 1062971571004342366) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 52229017165851) (lf 7084261376612771282968) (lf 52229017165851) (lf 52229017165851)) (node (lf 954873085387358340) (lf 1144037464077221984) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925347) (lf 8117306059743079727116) (lf 1925347) (lf 1925347)) (lf 3522857)) (node (node (lf 6912598055) (lf 8264916049926136627228) (lf 6912598055) (lf 6912598055)) (node (lf 14698586323) (lf 98415820406798) (lf 14698586323) (lf 14698586323)) (node (lf 2105585) (lf 1062957273729302542) (lf 2105585) (lf 2105585)) (lf 3457383))) (node (node (node (lf 9740061028098481635332) (lf 1035935127954047016) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1153042462899437660) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 107763145867300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311917) (lf 7084387492795500675124) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497435301) (lf 891820487486259208) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751809) (lf 8781713150650979549278) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 999886538786652302) (lf 8264916047727113371672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490512069) (lf 9298276029010826690656) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091565) (lf 1153029266142658572) (lf 139104396091565) (lf 139104396091565)) (lf 3359035)) (node (node (lf 101716168319113) (lf 9371729701549977747484) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376054855) (lf 84665818152986) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 84666422132762) (lf 1859795) (lf 1859795)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 3309953) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 954873082634993692) (lf 7315234853) (lf 7315234853)) (node (lf 1549291054145634328) (lf 130853897093152) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549845) (lf 8117459189826991996954) (lf 16980549845) (lf 16980549845))) (node (node (lf 1206988891270258698) (lf 1035935128356700206) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 2023591) (lf 9371954888128416448552) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161194654) (lf 8781280757807751200776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 120959433146428) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 120409073901723) (lf 1144037463741677664) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 1035937878343729216) (lf 12953575583) (lf 12953575583)) (node (lf 16711999689) (lf 6051171644292049518604) (lf 16711999689) (lf 16711999689)) (lf 3178765)) (node (node (lf 1351843) (lf 9150539907251877609496) (lf 1351843) (lf 1351843)) (node (lf 128657491869890) (lf 990890333439754248) (lf 128657491869890) (lf 128657491869890)) (node (lf 132507192058031) (lf 8117261024846317568014) (lf 132507192058031) (lf 132507192058031)) (lf 3195211))) (node (node (node (lf 1122437) (lf 878300893853155356) (lf 1122437) (lf 1122437)) (node (lf 11745419407) (lf 9150666010240467468316) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029675162) (lf 135805524607036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114361) (lf 1071946878649925664) (lf 16712114361) (lf 16712114361))) (node (node (lf 1155209) (lf 109963645575226) (lf 1155209) (lf 1155209)) (node (lf 16711622837) (lf 8855301941074556616748) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490653) (lf 882790198486974472) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808625) (lf 1153043558988234812) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 51131384569869) (lf 1144052856904466556) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441922744) (lf 9372026958916594040896) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117019166727536808) (lf 9445426597056309575692) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3359007)) (node (node (lf 99517413499043) (lf 6420223628153316507676) (lf 99517413499043) (lf 99517413499043)) (node (lf 16040714383) (lf 107764153155596) (lf 16040714383) (lf 16040714383)) (node (lf 8657969263) (lf 8707601871202370748430) (lf 8657969263) (lf 8657969263)) (lf 3277151))) (node (node (node (lf 4764852231) (lf 1080971123556745246) (lf 4764852231) (lf 4764852231)) (node (lf 7583834153) (lf 9298122870339612098590) (lf 7583834153) (lf 7583834153)) (node (lf 139103322218709) (lf 140754065850496) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 999907975236206624) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295474309) (lf 116561655914580) (lf 14295474309) (lf 14295474309)) (node (lf 35738222026781) (lf 900825490267832366) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676963) (lf 738665109706276872) (lf 15906676963) (lf 15906676963)) (node (lf 116061638510497148122693696) (lf 1153051260133310572) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 52231030448159) (lf 9150296712871999160344) (lf 52231030448159) (lf 52231030448159)) (node (lf 12027736550504854511682) (lf 1135039060915486832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 107761535254540) (lf 68727060930661) (lf 68727060930661)) (lf 3244337)) (node (node (lf 15503532199) (lf 9150359765465805717532) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 98415820636174) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 8707754993589701623822) (lf 811059) (lf 811059)) (lf 3260781))) (node (node (node (lf 1188972293469052932) (lf 1144021519011135528) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12416622757) (lf 900825489865179176) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424664121374) (lf 1071978769118249054) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 1153011673150750756) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 8855301945472603127860) (lf 68723570810909) (lf 68723570810909)) (node (lf 13208400242012121219110) (lf 1071964472581406728) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141303956250817)) (node (node (lf 18144022470681) (lf 7822257240352062128152) (lf 18144022470681) (lf 18144022470681)) (node (lf 13490512009) (lf 9372063014101892137072) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399415980) (lf 8781541968785162420236) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3522875)) (node (node (lf 11745468579) (lf 8855247889082935050268) (lf 11745468579) (lf 11745468579)) (node (lf 122609976533143) (lf 98416625942554) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 1062934181702795290) (lf 2007157) (lf 2007157)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 954870333587488792) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 8412670146501176623132) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376104027) (lf 107764153352228) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 8781641055673546145818) (lf 16443416757) (lf 16443416757))) (node (node (lf 94568470126724) (lf 1144021519413788718) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 6051171642093026263048) (lf 1843297) (lf 1843297)) (node (lf 140204578824415) (lf 140750642741308) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 981886983818403986) (lf 1135032463510175844) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 1144024269400817728) (lf 17114325179) (lf 17114325179)) (node (lf 16175112393) (lf 8117206980551277395980) (lf 16175112393) (lf 16175112393)) (lf 3293453)) (node (node (lf 1351717) (lf 9298239960631389061144) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1112518859460280328) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 107761669242894) (lf 140203773485231) (lf 140203773485231)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 954870333855924252) (lf 11074117765) (lf 11074117765)) (node (lf 16040452239) (lf 9372080982320913285148) (lf 16040452239) (lf 16040452239)) (node (lf 68725718556701) (lf 140754065293372) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 120952453562400) (lf 8523849851) (lf 8523849851))) (node (node (lf 1728659) (lf 1116999922454822970) (lf 1728659) (lf 1728659)) (node (lf 12416524441) (lf 8265096202707324796972) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 8707556831907562078216) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743041) (lf 999907982081507398) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14832345243) (lf 6862891440528599253016) (lf 14832345243) (lf 14832345243)) (node (lf 17181450424) (lf 1080980472224153684) (lf 17181450424) (lf 17181450424)) (node (lf 7449976939) (lf 891789696731185164) (lf 7449976939) (lf 7449976939)) (lf 3277089)) (node (node (lf 125906229502117) (lf 8855193845887406506012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974479) (lf 990890333708189708) (lf 1974479) (lf 1974479)) (node (lf 141303419363565) (lf 990869989521588238) (lf 141303419363565) (lf 141303419363565)) (lf 3375461))) (node (node (node (lf 13355786375) (lf 878296496611885096) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667130408) (lf 9150359772062875484200) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1135030266232520916) (lf 1153030368271532102) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727731888189) (lf 1062970465587003424) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 954862087519273106) (lf 126457260564582) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723570860085) (lf 9371810776238875213870) (lf 68723570860085) (lf 68723570860085)) (node (lf 125909316706469) (lf 8707601867903835865096) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002305) (lf 8781641079862801956934) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 87421577519247) (lf 8264898033328603856920) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821735768159698950) (lf 8265105231896812109908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 1062926485121630220) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391797)) (node (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 14832804051) (lf 990890333842407438) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8781641049076476379150) (lf 2007267) (lf 2007267)) (lf 3211631))) (node (node (node (lf 11342520453) (lf 878307491996762156) (lf 11342520453) (lf 11342520453)) (node (lf 1515699) (lf 9371810772940340330536) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 1112519965682810988) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131228) (lf 1062957275205697572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1253401) (lf 1080981565829988363) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1144024268595511348) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 8707754990291166740488) (lf 16040911047) (lf 16040911047)) (lf 9482770506747171700928)) (node (node (lf 53328528793625) (lf 900825488791437336) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646729) (lf 806222407751811080) (lf 1646729) (lf 1646729)) (node (lf 69826572574827) (lf 8781641047976964751372) (lf 69826572574827) (lf 69826572574827)) (lf 3326269)) (node (node (lf 15772115117) (lf 7822257242551085383708) (lf 15772115117) (lf 15772115117)) (node (lf 1108007568553853078) (lf 98417296834592) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 891797393312808986) (lf 8121131061) (lf 8121131061)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 128654538801314) (lf 9297996768450533867548) (lf 128654538801314) (lf 128654538801314)) (node (lf 8120967255) (lf 16577495072) (lf 8120967255) (lf 8120967255)) (node (lf 7852564533) (lf 1153006175592611866) (lf 7852564533) (lf 7852564533))) (node (node (lf 7379454317793297612932) (lf 1035935128222482476) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564851) (lf 7896161319033439420456) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 630578716770140168) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609204256988) (lf 8707854084876131860516) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 101165338640520) (lf 1026943873429831776) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341807) (lf 9371810782835944980538) (lf 4228341807) (lf 4228341807)) (node (lf 16175128805) (lf 8707863076682223829000) (lf 16175128805) (lf 16175128805)) (lf 3547567)) (node (node (lf 53330676293657) (lf 963880281621315608) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175328519692063621130) (lf 135798813097992) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438291503) (lf 8781713105571002810380) (lf 69826438291503) (lf 69826438291503)) (lf 3547567))) (node (node (node (lf 1597603) (lf 1080971123154092056) (lf 1597603) (lf 1597603)) (node (lf 15906218125) (lf 9298167905236374257692) (lf 15906218125) (lf 15906218125)) (node (lf 16846135515) (lf 1153019921904435236) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 9445804907121590779930) (lf 2040055) (lf 2040055))) (node (node (lf 9961593105864873598986) (lf 1026927929504596020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362543129) (lf 7822257251347178405932) (lf 4362543129) (lf 4362543129)) (node (lf 6510338081) (lf 8190993954647226564616) (lf 6510338081) (lf 6510338081)) (node (lf 9445881518900173848766) (lf 1153030364848504892) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 51129505521691) (lf 1144040762276560998) (lf 51129505521691) (lf 51129505521691)) (node (lf 8657575999) (lf 9298167925027583557696) (lf 8657575999) (lf 8657575999)) (node (lf 16712081609) (lf 693631310576697356) (lf 16712081609) (lf 16712081609)) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 900806797361922076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1958095) (lf 1112467182681440268) (lf 1958095) (lf 1958095)) (node (lf 8855513644349823500462) (lf 1071934784021987342) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195229))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 7583686701) (lf 900825489194090526) (lf 7583686701) (lf 7583686701)) (node (lf 12839492374438441811996) (lf 122058945486942) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 108864805060640) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295441555) (lf 1008913531800387648) (lf 14295441555) (lf 14295441555)) (node (lf 94905178124558541550665754) (lf 6862999539014284247086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 107761266589704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525345) (lf 1062970471492714588) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 18144022454295) (lf 8855139800492854706200) (lf 18144022454295) (lf 18144022454295)) (node (lf 1728707) (lf 1080987069293920352) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 738667308729532428) (lf 16040943843) (lf 16040943843)) (lf 3260709)) (node (node (lf 8412526040113556504708) (lf 6862963500321660567580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 131956429406408) (lf 1071955127001006092) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952557) (lf 891820487888912398) (lf 17248952557) (lf 17248952557)) (lf 3359079))) (node (node (node (lf 13356032135) (lf 963877533915988008) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 9150368779262130241576) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 1112518865097424988) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 1071986461069115424) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838725143) (lf 138551888470140) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977629) (lf 9150620984139798331438) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 1062924286098374664) (lf 16443547813) (lf 16443547813)) (node (lf 141304358772929) (lf 9445732885811436437596) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 122606218043535) (lf 6862963498122637312024) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486430125394151096454) (lf 9150666047623862812768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639725) (lf 999906878811783180) (lf 139104127639725) (lf 139104127639725)) (lf 3408183)) (node (node (lf 10920724715757726105608) (lf 8855220867485170778140) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16443416773) (lf 1071955127135223822) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 8781713106670514438158) (lf 2056419) (lf 2056419)) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 8855301932278463594524) (lf 1417261) (lf 1417261)) (node (lf 6510256153) (lf 135804450734112) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 1062957274534608922) (lf 16712114389) (lf 16712114389))) (node (node (lf 1155085) (lf 1144021519279570988) (lf 1155085) (lf 1155085)) (node (lf 1564823) (lf 9150548923247225389096) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 8117197971152999383048) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 8781713118765142343716) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120407194837147) (lf 1117015865977405536) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 954873085050912832) (lf 8523341855) (lf 8523341855)) (node (lf 16712081639) (lf 9445795890026731372552) (lf 16712081639) (lf 16712081639)) (lf 3227913)) (node (node (lf 10625756967207516225560) (lf 1144024266716463128) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1794243) (lf 107764153122824) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332299202606) (lf 6051225688587089690638) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 878294296783290396) (lf 2483101701) (lf 2483101701)) (node (lf 3154436111) (lf 9150611967044938924060) (lf 3154436111) (lf 3154436111)) (node (lf 14967070875) (lf 122057803939900) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 990882084149297184) (lf 2039929) (lf 2039929))) (node (node (lf 927837191354310790) (lf 1135014320561684532) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12953526453) (lf 7822284272944942678060) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 693629111553441800) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841393) (lf 1153042459476590652) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 33537319477261) (lf 1144046259834699888) (lf 33537319477261) (lf 33537319477261)) (node (lf 8657575969) (lf 9371981922920320254016) (lf 8657575969) (lf 8657575969)) (node (lf 1117024664420122824) (lf 8117261023746805940236) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3195163)) (node (node (lf 88255274414894044227608580) (lf 8855148809891132719132) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13893165199) (lf 135799081533452) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 7305649321597894688782) (lf 1974385) (lf 1974385)) (lf 3162463))) (node (node (node (lf 4764803079) (lf 109964250300446) (lf 4764803079) (lf 4764803079)) (node (lf 4362444841) (lf 1144024267119116318) (lf 4362444841) (lf 4362444841)) (node (lf 139103053766869) (lf 130855038509166) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816699) (lf 130855037943840) (lf 17114816699) (lf 17114816699))) (node (node (lf 12147957893) (lf 1116999922857476160) (lf 12147957893) (lf 12147957893)) (node (lf 1126004372998078618) (lf 7084387489496965791790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1603340847750594596) (lf 1062924286098145288) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 70926621089857) (lf 1071978770259099742) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 18144022421519) (lf 7822131139562495524888) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026930679425286276) (lf 1144039663100477540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056427) (lf 8191093036038052151308) (lf 2056427) (lf 2056427)) (lf 3440943)) (node (node (lf 11342766243) (lf 8412490002516081475612) (lf 11342766243) (lf 11342766243)) (node (lf 14698602707) (lf 135799215751182) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 1071964472984059918) (lf 958563) (lf 958563)) (lf 3178861))) (node (node (node (lf 1188963496369373188) (lf 1080971124227833896) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93091568025198314593337380) (lf 9297969753449839362088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364418591) (lf 1153057309057876060) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768237) (lf 990882084149493796) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14429659287) (lf 1026937276360065108) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 900822192135553076) (lf 68723839311901) (lf 68723839311901)) (node (lf 134705543946405) (lf 990899679288590344) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224686305) (lf 9445795937305731367006) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999903581552459926) (lf 9150359763266782461976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 9372063005305799114848) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 8117459182130410602508) (lf 139104127590573) (lf 139104127590573)) (lf 3391803)) (node (node (lf 11342749833) (lf 6862999529118679597084) (lf 11342749833) (lf 11342749833)) (node (lf 103367511432038389123694614) (lf 98416625713178) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 107762474549274) (lf 1859763) (lf 1859763)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 878287699444989976) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 1026930676673052700) (lf 4094009357) (lf 4094009357)) (node (lf 1549304248285167640) (lf 135805658841120) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549813) (lf 8191246166121964421146) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887652997285959254020) (lf 1080971124630487086) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2023575) (lf 9298275998224501112872) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161129118) (lf 9445363544462503018504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887647) (lf 122058944790588) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 837756402579759250) (lf 1035953271707844708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114341567) (lf 1080973874617516096) (lf 17114341567) (lf 17114341567)) (node (lf 16711999657) (lf 639588116927201292) (lf 16711999657) (lf 16711999657)) (lf 3195149)) (node (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1112510063367127048) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 8781343811501069385742) (lf 140203907735759) (lf 140203907735759)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 878304192388087836) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 9298239962830412316700) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 130853897093180) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 1153011673150554144) (lf 17249018041) (lf 17249018041))) (node (node (lf 9530605704) (lf 109964250529850) (lf 9530605704) (lf 9530605704)) (node (lf 12953526441) (lf 9150449846254446313516) (lf 12953526441) (lf 12953526441)) (node (lf 17248821471) (lf 7305604282303086018568) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808609) (lf 1153051255569743932) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10478164998020239958042) (lf 5829873772398985314328) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 140750441922744) (lf 9298276011418640646208) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117024664419893416) (lf 738667307118886924) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3178785)) (node (node (lf 125906229436579) (lf 7084306414808068325404) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695945) (lf 135802840514572) (lf 1695945) (lf 1695945)) (node (lf 8657969261) (lf 8781388847497343172622) (lf 8657969261) (lf 8657969261)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 1116999920575774750) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474180087848) (lf 9371954882630858309662) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 123709890928797) (lf 990900781685899334) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 1062958370958917664) (lf 2072701) (lf 2072701))) (node (node (lf 14295670941) (lf 117661167542358) (lf 14295670941) (lf 14295670941)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789637) (lf 882795696045195272) (lf 15369789637) (lf 15369789637)) (node (lf 141304359002361) (lf 1153052359644938350) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 52228882915351) (lf 6346436649659320827928) (lf 52228882915351) (lf 52228882915351)) (node (lf 12027664488512300269574) (lf 1144046260170244208) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722662957) (lf 891789696731414540) (lf 62129722662957) (lf 62129722662957)) (lf 3309873)) (node (node (lf 11745419427) (lf 9297933718055750565916) (lf 11745419427) (lf 11745419427)) (node (lf 6241820755) (lf 107764153171982) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 8781541969884674048014) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3309933))) (node (node (node (lf 10268778631) (lf 878297596391964716) (lf 10268778631) (lf 10268778631)) (node (lf 16443154597) (lf 8265006128515753967656) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424395685918) (lf 1153043562411065438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719069) (lf 891820489365307428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429708439) (lf 1008923977362178134) (lf 14429708439) (lf 14429708439)) (node (lf 95507501207548606221221916) (lf 9150449850652492824628) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13208400238163494748198) (lf 1153029265874223112) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 141303956119745)) (node (node (lf 35736342749213) (lf 7896044216647034552344) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646789) (lf 9372081028500401651824) (lf 1646789) (lf 1646789)) (node (lf 1135037413930598572) (lf 9445624755439914237964) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195197)) (node (node (lf 12550791341) (lf 9297969746852769595420) (lf 12550791341) (lf 12550791341)) (node (lf 1108007568553951430) (lf 107764153270298) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 1071941381091754010) (lf 8389599349) (lf 8389599349)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 963877532842246168) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 9298113862040845713436) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869851) (lf 135802840711204) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8707863086577828479002) (lf 991351) (lf 991351))) (node (node (lf 1171471) (lf 878304193998700596) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 6862999537914772619308) (lf 3825639465) (lf 3825639465)) (node (lf 6510338141) (lf 639585917903945736) (lf 6510338141) (lf 6510338141)) (node (lf 140203773386943) (lf 990900775847247932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981886983952621714) (lf 1144039662764933220) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 8855392024062220468288) (lf 12819226783) (lf 12819226783)) (node (lf 16175112361) (lf 8190993956846249820172) (lf 16175112361) (lf 16175112361)) (lf 3326221)) (node (node (lf 29140078370853) (lf 6346391615862070296604) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989263) (lf 1071955126732570632) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 891790796242812942) (lf 140203773452463) (lf 140203773452463)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 7084324430306089467934) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839492374438441861204) (lf 108864805060659) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 122052099407904) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403111059) (lf 1135014320964337722) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 9150539918246993887276) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 8781343808202534502408) (lf 15504023779) (lf 15504023779)) (node (lf 70927023611969) (lf 1062958376864809030) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 121506572230797) (lf 7084252369413516525592) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1144030867007455316) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 990868890009731084) (lf 16040960235) (lf 16040960235)) (lf 3293473)) (node (node (lf 125906229436549) (lf 9297915703657241051164) (lf 125906229436549) (lf 125906229436549)) (node (lf 16175079625) (lf 1112510063635562508) (lf 16175079625) (lf 16175079625)) (node (lf 16175194349) (lf 999877188910546958) (lf 16175194349) (lf 16175194349)) (lf 3391845))) (node (node (node (lf 10134610055) (lf 878300894658461736) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667114024) (lf 6641611585233067819048) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1008927827197329564) (lf 1153057307581481030) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889492573) (lf 1071977664975962144) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 954862087250788484) (lf 131954818023435) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 33539064438813) (lf 1008916279371497518) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 107761266819080) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969585) (lf 8707863110767084290118) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 122606218076311) (lf 8855193843688383250456) (lf 122606218076311) (lf 122606218076311)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314407980) (lf 1071933684510588940) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473717)) (node (node (lf 15503515783) (lf 7822203199355556839452) (lf 15503515783) (lf 15503515783)) (node (lf 14295916741) (lf 990869991333789710) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 9445723835731228196878) (lf 2007251) (lf 2007251)) (lf 3285391))) (node (node (node (lf 11342651529) (lf 109962706051116) (lf 11342651529) (lf 11342651529)) (node (lf 1564857) (lf 963880282695057448) (lf 1564857) (lf 1564857)) (node (lf 123710025162959) (lf 1153051258992459884) (lf 123710025162959) (lf 123710025162959)) (node (lf 1153060609606975724) (lf 1153029267753271332) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214797321) (lf 1080981571400237142) (lf 2214797321) (lf 2214797321)) (node (lf 4362592315) (lf 9298167918430513791028) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 8191345235418162102280) (lf 15503777959) (lf 15503777959)) (lf 9482770506747171569856)) (node (node (lf 53330676293663) (lf 8265006119719660945432) (lf 53330676293663) (lf 53330676293663)) (node (lf 745551) (lf 1112467182413004808) (lf 745551) (lf 745551)) (node (lf 69826572574823) (lf 9445723834631716569100) (lf 69826572574823) (lf 69826572574823)) (lf 3350935)) (node (node (lf 15772016803) (lf 8264979100320919928860) (lf 15772016803) (lf 15772016803)) (node (lf 9076798001593970114710) (lf 12012978208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 990876586591354906) (lf 8389566565) (lf 8389566565)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 128655344124076) (lf 900825489059872796) (lf 128655344124076) (lf 128655344124076)) (node (lf 6510272537) (lf 108863664209952) (lf 6510272537) (lf 6510272537)) (node (lf 7852433461) (lf 891820488694218778) (lf 7852433461) (lf 7852433461))) (node (node (lf 106507) (lf 1080971124496269356) (lf 106507) (lf 106507)) (node (lf 1466535) (lf 8265096200508301541416) (lf 1466535) (lf 1466535)) (node (lf 140202699612375) (lf 630578718649188360) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 8781641061171104284708) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 1035951072684589152) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 1135017069743407162) (lf 4228341791) (lf 4228341791)) (node (lf 16711999717) (lf 8781650052977196253192) (lf 16711999717) (lf 16711999717)) (lf 3383707)) (node (node (lf 10625612834976808796184) (lf 1008916277895102488) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1695939) (lf 98415417982984) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332567834702) (lf 9445795892225754628108) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 1116999920173121560) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853147) (lf 13154803772) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 90163980304416) (lf 2089207) (lf 2089207))) (node (node (lf 10671480967) (lf 1035935128759353396) (lf 10671480967) (lf 10671480967)) (node (lf 8120705081) (lf 8264979109117012951084) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329633) (lf 8707502788712033533960) (lf 70925010329633) (lf 70925010329633)) (node (lf 9408965512754617893054) (lf 999920069864292412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 33537051025421) (lf 1117024662070427760) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362575905) (lf 9371954901322555981888) (lf 4362575905) (lf 4362575905)) (node (lf 16712081577) (lf 693631312455745548) (lf 16712081577) (lf 16712081577)) (lf 3293455)) (node (node (lf 88255274414894044227608610) (lf 7895918118056491204636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1695887) (lf 806229005090111500) (lf 1695887) (lf 1695887)) (node (lf 9372026984762365821102) (lf 1152999578522615822) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3277149))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 4362461225) (lf 8265006123018195828766) (lf 4362461225) (lf 4362461225)) (node (lf 123709890978005) (lf 135804585803870) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 120959433146400) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537345157) (lf 1026927930309902400) (lf 10537345157) (lf 10537345157)) (node (lf 11585104751532957909018) (lf 7084360467899201519662) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 891787497707929608) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 1071977670747471964) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 18144022454287) (lf 9150287705672744402968) (lf 18144022454287) (lf 18144022454287)) (node (lf 1859779) (lf 1117015866312949856) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 882795696313630732) (lf 16846282987) (lf 16846282987)) (lf 3309861)) (node (node (lf 3154452519) (lf 7084324429206577840156) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 1153019920293822476) (lf 5839167571) (lf 5839167571)) (node (lf 1974509) (lf 990899679691243534) (lf 1974509) (lf 1974509)) (lf 3408231))) (node (node (node (lf 7305658333200028598407) (lf 1008913530189774888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 9297942731852075089960) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 1071977669606621276) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419804) (lf 1153051255569743904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893331) (lf 139651400097918) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311925) (lf 9298194936729743179822) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 1071931485487333384) (lf 15369543845) (lf 15369543845)) (node (lf 141304224751857) (lf 8781713149551467921500) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 122608365592719) (lf 900814493674995736) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466157489704943750) (lf 9298240000213807661152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 1062957273595084812) (lf 139104396091621) (lf 139104396091621)) (lf 3424567)) (node (node (lf 11342766245) (lf 9150368772665060474908) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269653364932) (lf 1112519959374577678) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 9445795893325266255886) (lf 2056403) (lf 2056403)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 4094009381) (lf 9150449837458353291292) (lf 4094009381) (lf 4094009381)) (node (lf 8120868889) (lf 129754385448992) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 1071964473789366298) (lf 16712114357) (lf 16712114357))) (node (node (lf 1206980094170578948) (lf 878307492130979886) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023615) (lf 9150593959243499175976) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194702) (lf 8190984947447971807240) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634616894) (lf 9445804912619148918820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073885339) (lf 1135030264486920288) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 963880284305670208) (lf 12953575611) (lf 12953575611)) (node (lf 16175128777) (lf 9445804897225986129928) (lf 16175128777) (lf 16175128777)) (lf 3260681)) (node (node (lf 10625756967207516209176) (lf 7896161310237346398232) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925315) (lf 107761267302408) (lf 1925315) (lf 1925315)) (node (lf 140203907735787) (lf 693632411967373326) (lf 140203907735787) (lf 140203907735787)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 2483134469) (lf 2483134469)) (node (lf 7449468943) (lf 9298185919634883772444) (lf 7449468943) (lf 7449468943)) (node (lf 14698569883) (lf 135804584968252) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515448) (lf 999889283538255904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171597) (lf 1144021519816441908) (lf 1171597) (lf 1171597)) (node (lf 12416622761) (lf 7896071249239915102252) (lf 12416622761) (lf 12416622761)) (node (lf 8657838113) (lf 6051225685288554807304) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841377) (lf 1062971565098647612) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51129505521677) (lf 1135043458626453624) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268288241696) (lf 9150666030031676768320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664420122792) (lf 8191048000041778364428) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3277083)) (node (node (lf 95119098552483) (lf 9371657643955939688476) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040845519) (lf 806234502648332300) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202605) (lf 8117306060842591354894) (lf 70926084202605) (lf 70926084202605)) (lf 3211615))) (node (node (node (lf 1543626759) (lf 963877533244899358) (lf 1543626759) (lf 1543626759)) (node (lf 7583670313) (lf 8265105202209998159902) (lf 7583670313) (lf 7583670313)) (node (lf 121510733455517) (lf 135805659545710) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 140750642741280) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295441541) (lf 1135014321366990912) (lf 14295441541) (lf 14295441541)) (node (lf 35738222026805) (lf 9150422825756193669166) (lf 35738222026805) (lf 35738222026805)) (node (lf 1603345245797105700) (lf 1071931485487104008) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 70926620958785) (lf 1153043563551916126) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 34636831121423) (lf 7895918115857467949080) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026937276495052932) (lf 1144040762612105318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 8707601870102859120652) (lf 1941613) (lf 1941613)) (lf 3178801)) (node (node (lf 11745435815) (lf 8486276978811053899804) (lf 11745435815) (lf 11745435815)) (node (lf 14430134419) (lf 806234502782550030) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 1153029266276876302) (lf 1007715) (lf 1007715)) (lf 3195245))) (node (node (node (lf 1188972292462395396) (lf 1116999921246863400) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716799950966136882) (lf 7084387486198430908456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 105785658228184424664186958) (lf 1062971569863491678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768221) (lf 999889283538452516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10671546515) (lf 1080980471888609364) (lf 10671546515) (lf 10671546515)) (node (lf 33538661785629) (lf 8264979113515059462196) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074083391570215076) (lf 999906878543347720) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224686273) (lf 9445804944504986124382) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999903581552459918) (lf 8264952076524132401176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646791) (lf 9372081019704308629600) (lf 1646791) (lf 1646791)) (node (lf 1135039063399416036) (lf 8191246158425383026700) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440955)) (node (node (lf 12416524425) (lf 7084360458003596869660) (lf 12416524425) (lf 12416524425)) (node (lf 122609976631495) (lf 84670381555738) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 891797393312579610) (lf 1728691) (lf 1728691)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 878296495538143256) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 1135017067730141212) (lf 7315365933) (lf 7315365933)) (node (lf 1549304248956256280) (lf 140749501890592) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547861) (lf 8707755000186771390490) (lf 16443547861) (lf 16443547861))) (node (node (lf 11610988677) (lf 1116999921649516590) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361316282518) (lf 9372062974519473537064) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918370892693662) (lf 5682236760618164142088) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887615) (lf 129755526299708) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 981871590655615122) (lf 1080989267981631588) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 1117002671636545600) (lf 12819325103) (lf 12819325103)) (node (lf 15503794345) (lf 882783601685544972) (lf 15503794345) (lf 15503794345)) (lf 3244301)) (node (node (lf 1368227) (lf 9150548914451132366872) (lf 1368227) (lf 1368227)) (node (lf 7449731143) (lf 999897532694511624) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 738668406630514702) (lf 140203907735727) (lf 140203907735727)) (lf 3260747))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 9372026939125384740892) (lf 12819226767) (lf 12819226767)) (node (lf 68725987057749) (lf 135805658841148) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 13153828896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237139) (lf 1035935129162006586) (lf 1237139) (lf 1237139)) (node (lf 12953526425) (lf 9298023798844391161900) (lf 12953526425) (lf 12953526425)) (node (lf 17248821469) (lf 8117261021547782684680) (lf 17248821469) (lf 17248821469)) (node (lf 70927023808577) (lf 1153052355081388092) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10478164998020239958028) (lf 6198808653873847435288) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17181450430) (lf 9372062987713613070400) (lf 17181450430) (lf 17181450430)) (node (lf 1117024664285675688) (lf 76969840738316) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3211553)) (node (node (lf 99517413531813) (lf 900812294920142876) (lf 99517413531813) (lf 99517413531813)) (node (lf 16175079631) (lf 891811141905858572) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723052) (lf 9445471634152094990350) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342687))) (node (node (node (lf 10134560903) (lf 1135014319085289502) (lf 10134560903) (lf 10134560903)) (node (lf 1369155862459154472) (lf 7822194198753371848744) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 139103322218653) (lf 1112510067527876678) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 1071965570347876384) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 810733705035399300) (lf 123158725681248) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 33539064504365) (lf 8486367060699206123566) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789605) (lf 8117306057544056471560) (lf 15369789605) (lf 15369789605)) (node (lf 141304359002353) (lf 8191345269503022563398) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 52228882915343) (lf 6862945483724127797272) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027736546106338197510) (lf 1144050658216755320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 990868890009960460) (lf 68727060930605) (lf 68727060930605)) (lf 3326257)) (node (node (lf 15503515811) (lf 9371720694350722990108) (lf 15503515811) (lf 15503515811)) (node (lf 7852499029) (lf 135802840530958) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 8191345238716696985614) (lf 2023669) (lf 2023669)) (lf 3342701))) (node (node (node (lf 11342520455) (lf 878300894926897196) (lf 11342520455) (lf 11342520455)) (node (lf 1098979476296319140) (lf 9150449844055423057960) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658223678075989245982) (lf 1153057309192093790) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224653533) (lf 990899681167638564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 1026938375871692886) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899919622172) (lf 9371810779537410097204) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911075) (lf 8117459179931387346952) (lf 16040911075) (lf 16040911075)) (lf 141303419248833)) (node (node (lf 53328528793629) (lf 8264979098121896673304) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490495625) (lf 9372081032898448162936) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399366828) (lf 8191345237617185357836) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277117)) (node (node (lf 12550774947) (lf 7084387479601361141788) (lf 12550774947) (lf 12550774947)) (node (lf 1108007568553951382) (lf 1062947928685772826) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 882795697253154842) (lf 8121131109) (lf 8121131109)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 8265105201110486532124) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376087579) (lf 990890335318802468) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 8781650062872800903194) (lf 1040503) (lf 1040503))) (node (node (lf 9961448981879698046982) (lf 878307492533633076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329693) (lf 882783601417109512) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106334) (lf 999907975236206652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 1080990367493259366) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8855401031261475225664) (lf 17114325167) (lf 17114325167)) (node (lf 16711983305) (lf 8707502790911056789516) (lf 16711983305) (lf 16711983305)) (lf 3162383)) (node (node (lf 55528357437477) (lf 6420178592157042720796) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731087) (lf 1153019920025387016) (lf 7449731087) (lf 7449731087)) (node (lf 140203773255855) (lf 990869989521358862) (lf 140203773255855) (lf 140203773255855)) (lf 3227993))) (node (node (node (lf 1351813) (lf 1008913529384468508) (lf 1351813) (lf 1351813)) (node (lf 1071961176664227982) (lf 900814494077648926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839366271999406669852) (lf 108864805953606) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 129749620326432) (lf 8523833403) (lf 8523833403))) (node (node (lf 14161207443) (lf 109964250579008) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 8412724198492798189612) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 9445426594857286320136) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590897) (lf 1071965576119566406) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 14832345229) (lf 900805697581842456) (lf 14832345229) (lf 14832345229)) (node (lf 811075) (lf 1008923977697722454) (lf 811075) (lf 811075)) (node (lf 15906726115) (lf 999876089398689804) (lf 15906726115) (lf 15906726115)) (lf 3326241)) (node (node (lf 6641602578041397330052) (lf 9371702679952213475356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1843401) (lf 999897532962947084) (lf 1843401) (lf 1843401)) (node (lf 17248952559) (lf 1062927584633257998) (lf 17248952559) (lf 17248952559)) (lf 3424613))) (node (node (node (lf 11208351879) (lf 878304193193394216) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 7084333443002902364200) (lf 434227) (lf 434227)) (node (lf 1135030266232520860) (lf 999920075568562268) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492541) (lf 1062971565098647584) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 954862087519223940) (lf 131954818023491) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 68723570860077) (lf 1080973873409556526) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 891787497708158984) (lf 15906676933) (lf 15906676933)) (node (lf 141304358969569) (lf 9445732873716808532038) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 105014032031887) (lf 9150341748868272947224) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023044231) (lf 9150593983432754987092) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845590572) (lf 1152998479011217420) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506485)) (node (node (lf 8486285992611741450374) (lf 7895990175650529263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134705007206597) (lf 1112510063769780238) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007219) (lf 8707863079980758712334) (lf 2007219) (lf 2007219)) (lf 3309935))) (node (node (node (lf 13490135177) (lf 109964250415148) (lf 13490135177) (lf 13490135177)) (node (lf 1515687) (lf 1008916278968844328) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 1153052358504087662) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975708) (lf 8117459195324550135844) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3825475609) (lf 1117010368419266646) (lf 3825475609) (lf 3825475609)) (node (lf 4362592303) (lf 900825491073138746) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 8707854069482969071624) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506746634698944)) (node (node (lf 35736342732825) (lf 8855301930079440338968) (lf 35736342732825) (lf 35736342732825)) (node (lf 876623) (lf 74770213502984) (lf 876623) (lf 876623)) (node (lf 62129856897071) (lf 8707863078881247084556) (lf 62129856897071) (lf 62129856897071)) (lf 3375425)) (node (node (lf 15772115119) (lf 8412553052910864777244) (lf 15772115119) (lf 15772115119)) (node (lf 6510272597) (lf 13153755168) (lf 6510272597) (lf 6510272597)) (node (lf 8389566549) (lf 999883785980313626) (lf 8389566549) (lf 8389566549)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p27543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30e461d8296a0e30d141c9506f8682010c1a6506d9d26197474d4f0184ca3c02835c42108b941a62068442a0cf192c3514a958cca1572548ca9515221ad454c50659e720962831c237052d4186385806ca063117c22e86470c2640c282cc31320b205c2555c09915550b3613283190599417e026802b209d37c61e18b309a5b37c40968123026234b277fc23b1dfd37c66f88133025634926f8cd3d024e37c282ec4ad0881416e13282cca0b30a0419843f98c560fe282bc5f120020d1c1c950559f9a061a829c13b08bd41461938258a09f1c543fe870b209b03f4036504b8a9a17c2824c32905ed411e1109045832608223e4c7f50f911d5e3be8756a0870f242f850418a923e7a3f4c7e90ba940fe55b8a10a07b00e409c903b8172037a81cc0ad206f006c08e4ffd847615247fe50358dee2742819c40914110e061c08092a0630f6c817d0090be140b6263855aa0571f74387434f86820d3a814c4af0315409e1e183bf1629409607e8070a047052c252902181fa06227d8c1611f611c3607e825d0ea601ce3f6870d00e301cc0008070a03f0dd4802501d9dfa0adc80dc28d0661406612e870d0fda1d4a808c3e10682404280bc3210d4540560748efca0271c647e6818ea02301041a7500f8b820f12806c48f0c5603d41fc479d8fea1e72805c193038540261a3854b0725401e2a6854b0be140162e583c48e571cac3fd87349f8f08ec7e3473f8efa1cfa801d00107253dae3158f6aa003151c2a285f09fff0c9c0c54ffd841600740564ffb855a0cc27fcc259031608ac0a180ac9fef04fc7e94ff58856151c1c94119885a04627f9c19904153fc62e186950b4d3fbe30486829fdb184c2f84fd380763f4a7f5c3470be13fa62108fc49fcf064c1014fe5894a03f40c747cf8ffa1f3a538c193037d1dd63fe877494db29c41678a6c8f9f1f3c2ae4fe3856e0cc27f0c49f08813f7e1a083771f113f7601d81931f853f6e216811c9fb31f4c17b87778fba1dda7ebc217042a35c238ec77d0e393f5613580fb01ad3f4e110809a9fa316fc34885a69f9f03f40c34fcd8fba1cea7e5c5491f43082c7d082069f931ff43d24fc78a92169a7e2c54907253f0e11081be9f83108424a4fbd88421a547de4fbf88423ef625984949f7708ec2a4896c9f73184c33e4fb7826211027dac0b90d093ece2a4820a9f6302e47d7c42d022d2ade04c8ab69f5b00ac0484fab8c56189c24c4fa98c56189c2474fa782ce0c7c0564fa58326009a0f5c1eb01093e8e015806e8e5f1f743974fa1832608a27cfc19304153e767c980909f37199410f81330aba3c1c0494f998aba3e5e3ea87a89f2b09a413380269f273c1c2ae4f9189f60dac1b24f8f81f6061404281e104b93e3632a855c8eab1ed43aa4f8b83de040c0424f8980820f841a54f8783923bd23eac7b50fa9125e15d81048927125c1c484929f0b0e2c1c884908b1f16542c783929f0703c41fb4f4d8c4e0c6c7a646a38c4e1a8a7c0c63b0c3e1ab42c0868c8e3f1c7c3fd87088f371e6c1c24f7f8e2e01bc7bec7ed0e193dee3fe87ce9e3f189478f4f79857e3c7a162c26102120b127bbc26105893dd6140827d02d13dce3bf88079012201a7b8c41f02ae042a7b7c28d06713db63c387cc9ed70f241fc4f698f161fb4391476b90121daa7b3c4bb09913d9626985f09ec705bc1374f618c22159c33d4f5f86260ce23b0c31f0b491c16382876084df097c1374f5d8c4e190434f47498fca1d227adc56b0d011fce3fa87f29eb3184433f4f578c4e0c54350416f8eb61fc20b5c16b051a05ba7aac1891ea71c547a8c7fd0e6d3d3e30a867e8f071c143c147e7862a0ce23e5c7e50f951c1e38387e70ba91d6e401875a9e9b193435147638e0e1d8c13c47c590121f123f1c7e50fc53d2e13286270c9a17c213bc26304ed0c16182863d058709841614f498c821a827a3c54312db064c102496992da102c4b44685884e045a340c6850bb21a027a2c9b514d60b645374f438c5603b41e483f68677184c3414337867609f419b4f4194f629d435a8a769e7f2c9c5b486cd16d92a365978b710d622dca545c0b9022d2a2601e834c86cb0d0c1b2499393260a343524a878c56163c1c983cd090e192c1fb828d0d452a162ec85e707cd265e07681049327189c1fb85e70d3d26464c88993132e0ffc4cc4995932a2a3454783ff151126564ca8a8b08022a1a4cac40508162a124c8c98f132a10044c8498f880a102c4c74f3d805e08440488f3b84ae3ce638a87fd0ea13cde38c87a78fba1e9a79ac6110be13cce2a183929e6314f41c94f2f833217c2796c2250ae11d1e3da87469e5710a42f84f298b7a14f42b84f27845e028a792c42d07251d0e01787430121080610083928123021c0484f238b8e15c2790c1e3009a01ba78fc6090c6d028e04480a29e3b0af40f84f1b856e0ce278cc8030fd11e1e3fd87869e2f16c42ad4f1584f21d6440487629e27009400e84fb06c93c4602980a29e0b0c843208f049e1f1c4c786c7fb0e3d3c2e3fd872a9e131cb43fe87209e0f1f543da871a8e8706a438b866b8fda1d0a21bc4370bfe19aa782c627090a1b643514f038182031c0134f01863619341664eff876602b277ec2b702091676313859d1df7076c2814ef9813208a277bc0ed07ed3bd625d84f29de70e3c0d781b9004d) (q (ReplayFast.packedGroup 6 0x7a60f481eea2d71084799516987361da28b3c121083e052c23887af0f621cb43c5810b00120d528b2c3db223d44160c99104a0c708cc8315163880606228b0c16502ce0a5a1e7c3cf07f1438e25090e2a2bf091c52c515d8276456e05c811aa14b429478c51599e32013485bc395216d455e210845aa14b1c2c83a90a4a2ab0fc41e8515381760fbc1e8477388361dca0dac1b5004d1dce1cd84708bab1dcc2ea51518296107c085514f80ba017c14b508b859204720afc15f2115453629c83928e5710740a3810b0e560622827c047209d1cbe20e81470e5e042a8a5c01d03853c968008f24a0ef41dc78c51078686441a8a4c151094a45048a3c189228b3f34392514380ca0a5a8a0c39d02a2028289fc0530732051c0908f0f81423c3c047513d8cf20f8c230513b8a7a3c927f8c0fd1fe144e62a48f249deb0eac77a5137893e10f289ac4df151144ce27d8530a263089c01d809aa25f089404d471f8e3e01ba896c211012144ae0cc84c4a213183c884512989be428a893c39d02ae02920d8c0b901ae06c4013512581ae186c06c51238c8e0b32890c20d0405447e2a0853f0be1447606b80d92237186c13b51198cee15ca88bc357045613c42d251158e2e3df48485113a11217c42a08392a2230d041c9510f88620b2c08d510d80820d32885d0b50e3e01aa87bc39d21ed44261598636a20f14f485050f989d641ba7b4c21103c643e484840e186ae3da478840db834a09ac00ac0e1002a036a882c2230381440e212842720b53e8e10881e31f5a41dc7d151018ac60e4a87fc42f0be143f63e387b5099543ee2b790718cf219c484490710be143e683b8faca1ef055c05050f58a8615c2879cf0f1e2143c683a8094a1df19cc2f850ed8cee15ba875c72120ea024a243c3cd090e0fda7f6c34306d6137c1c9836506c60d242b784f9079219147f650e983c64242873c31b0c9a1a9a7b2c4dd1ec91f2e3e582789eff3dfc04a50e587920fda85ac39f2169438e20d843ea183106c86050e18e3a023a86fc0cb0695437618b905aa1b711c486cc7b30f193cbe087842f08623cbc10450d78c2619fa86ac695091d434e32882cca1a303bc0798026a19f3c34050472f8e5e1c9405050cd8cba16d42b050cb8bd613ba864c4fb06c1431e21583f6a18b192c2f84f25875e3c92861d05b1fe5430624e843ea17f016c01350bd8cba16d42ae50bb805a078c03750b981b218640dd82b104ed42de1f587090f0e0d5285ac0471e4d42ce1c885a089af065426b50b1875a018411580aca15f0f742f850ad8ee62042855c55d21530e0c22044ed89b613b42f8435b89e20d6a853cf0b083a429c085479388361e4a853c00f0ed14296015808ea063011c0504ffd84323eb226bc4d709ee13127f8c04700d93f461f483549f8f0eb403080ac9f87014c7dec3eb06a93e461178f109f17055c3f68f87801202827b8c53b045e162a77ac4fb06c92a1e03087b89327014c1aa498f80b60d0c7d2481387663ff2404c2652061200e01d8fc2900303a408245958b2a2a1a3fec5471fa11fee0198f8a8feb0ebc7f847ed81163dc23f5c6211f0d1fa631389928fcb10444c747dd8c423bd227ac62109e913ce31084f2858f098416343ed8c460fb2317c61d0c5d1a3e30f868e8d17187c345468d8c3e1a321adc33d06b50d4e19e835286b30cf41ac4357867a0d5a085c08b0215029604480a484db097c136427184be09c204fc089013d028604480a086ab0cf41aa408f810e023a049c0870125025604380948f7f0ecc7e347b987563e423c2c3af1f791dce3c287728e971e143a547678fea1d9a3bec7f50f7d1dee3be877a8e531df439447938ffa1e4a3a0c7fd0e811cc63dc87308f831f943e047d990061fa23dec80310011ed640187bc8edb200c3b6473390121cca3d6c7b510251de63da87788f431f743d0479f8fda1e7a3c5c7ed0f151da63fd87688f331fec3ec47978ff61eb22eac7eb0ba90e163cb83848f2b1e541c247938f260e123c8c79907091da63c8838484f31da413c47678ece09e2788c39901123c42851c03706993de63128f789f030c2c7c04f83879e3e0a7a4c6271e910d9e1a1836686c30d0c1b0469f8c4e1a7a353c6270d4d1a8631386a087a30d141e846a58c4e1a9231bc6250c6d3bee3148efa8a0718a4281436386860d8a262c34709890d261a08348869b0d041a64f1387563c4a77bc62b1ded0fd631583f487fb18ac1fe43f78c560fda1fdc62b07f53d1e1118f4695130d0454447b38fba1eca830c02103ee046a38ac7150ffa4182850c3ab0725422621290889f4b00d47d244c18982009a3c4c3eb070a0d543c987fd0f111f7e3da87dea13f135427185f0a13b1a242c5509b8c8e082284cc05700b20a5a84bc40300d93e261a08f888e231df438850958c2219f2849c665088142460268fa2a11f03f4255818e9e330134826476584f2175478c8764a11b1844341508b82b60a5a844c4230be107be0f782969fdf1bfc7f78700a05700fc805472d8ffa1cb239dd02b0e75421e15a83309fe7152c7f95085852e017c11980aca10711047a8c18f0f4b3d443d250818a6e14d425e8502a0ff0f6c2f8507d895211021a5c341069541ee1e088bea0f338ec69b8d27024a355a71dce3b024204bc6fe4e3b9c7604a46f550778e1641d63fe8714a0e7) (ReplayFast.packedGroup 6 0x10749228e0c80930124025528d8936491a945c061004d4a2612d8d6700561d4483a926b012149e60908e0c877712c424a425b9c960eec70680af1b96096c73d803b0b823b4485a822f0e4e1d5493c92858272026a12dc25b25071704768527b81fa01aa12dc02d03c6392c0578dcb008e16b485a822f0e4e1c8c39287551efa3f3412d806b065a06140bc8ed324f64a127f4d0b5045e4a1a1ddce97015e372c1dd8ec51fd242d476885c31da61a0433083291c960cdc25683c31649489e1ce92269fd30eec7628e97015e372c72587251f9a051c93684ad0b963b4a1ddc0391d2e02bc6e5813f1c960c9c09183c107763fa43938755250648c27f4c04722e242d48a08ebd1da23b2c1a18fe8a50f46ac12b528580724a0e0578dcb0b86026c768822f24f14a06193908ea08f3c04823437d86520df293fc2bb03e149f67be9024a4f7047c7ff8e96a4f316b410690511d2d07ae01a81ea8b17162c051527781f6063a93ac38f004d433e867806c8b171c9c3ef858aa4e70e5c1ab527187420dc402d8364a4df1edc39480a086fb198417b409f828e062c39b87350e5a3c34052809f06fa0024085526d82623ffa935c2151d2d49a60308ef4a4cf3cdc0495265854209c2931c1c9097613d2551c1511545264e1cc8992a08b088c822526189c2089c794511780a63c343c39117014546367e18053231a1e3a1aac04d07d6436c1aa525f883a0494085525d8262128420d9092a4b704b404a437986f2428a903c3690691462620d87971e1a12848a08151008a46224c9c7871e1a014c4c980a107d2481a1abc04d06ad496610c8090a4af45d42f85255865a48fa929c02b214b04bc8525251879203d41fb524f86d20d2a926c12f21c3110487087aaa49712d42e483c4a407480c04a51b1884212cc8d85249825e491e90180928d1718ec345498b931605c28a1c063228548ee194923aa48b058408e4b0d81d21242560cb17161a102c588434f807a0d3a025c04b0ec52aee560840f1575490e8058228a48312bc2518e5ea47f12bc0c7523d8e9209c291dc32d1c7d42861a190a08ecb12ec3b2523980c20eb41b150c98756432291bc0ed07f148d6146827d020948ce0598d5aa4630cdc503522f833e068417c514b8026452a916c7191f9a0c9c0c7522b87d248a61cc899280e701cc38b522782ae40c2912c21b0129488e22986130cf5469e24283210d492bae1fc91a707ed2a7606780c5004d0bbe1fb899085d313b4021834e85bb0ba417782dd15d5270e54e922113860b3c4e35221953a0b4c16c8a9e9547011c867806e953b271454e82e515452d1e90b8b46961f3c042d340eb96222c5c2028b0e81cf03ac0738026a43f08d411c8296a43b135427b912aa42f086490b4fa5871a3e927c5cf0b1e1a0e747c550f189a642223f6d1270fda1c8400190f0a43703c4013521984ce06648445217842a08447384b47a42a356c1078d4e9683011c04f498b863a0c647d94985930a2d044c3840513152d062048407168d261659f898508222d02583c2f305b22c1a90ac2190426085c6a245bb872216ec2b751818bf64602909c76b0ffd48461c88389241f18a431385a09e13018c1b24b61807e035a5afc38d0512019c7ca4b5d84b246ac78847eda24e3c243f6499193221f945adcb5b080e100c5af4b5b96ba10345b047e5881e1f942048b5aa33b00fc00a80d904c64672906c4f72111482e1d285c30789482610c85b10ab9481e0a18490a40b3e1c08552039e6e10fa900c05306ad47fe12c87510e9e41d478680910002027a8fec1210432024a8fdc2c905961a828fcc68908e53e4e7c98094a3ef150c104477b8ef61eaa8fac71b0e4e024400080a0a3e701341aa51f18d4a1a7c13e85d90c6d07560138f9503aa0a5a8f7c6430c8a0e4a8f6c0ab02e10c2e185868ca3d70dcc02d8ef4a3d30c3c82d51e78c761a328f2c2e704dd478e723865d1c95478636b831f0b2e3d228efc6b106060cba8eec5d90bba11fc1fb828d0d45476e2c886a4a3b30c0419751d78b1e1a828eac53d0ae5474e32086a2a3a3171c1e24fe188363f828cfc08902ae107c8cf80a0a39f10841d78392a39b00bc10e8090a397000404751c986421a9a8e3c38b1f0a123c19086a08e931d243ae517ba2f62a2a8e2c421235d470e1c8845ca38312cc86a51bf807204fc04d51bd87ca42ba8ddc139151546e601591b7825e023a86ac3af21a9433e8678708870b0e148dac7a7087946ce312852ea36319dc22d51af876212428d6c17504b146ae786874e83d7040c0f551878686461a8d4c4fd052d469e1d48364a34b3c348c851a3885a05c28d0c53d0b4d467e394879aa17300f485c518b8c32462a8cec0b7052d466e0d49199801601ba8cbc64720b546560169158a2eb10ac8ba51938faa1e428c8c053073202823cac78b0f29463e2528151073a014c1f584710f6e46363949140a17302e481e90b90135462e0dd8276a29303f48a4512986f244a28c4c47107d20d8a8c3c3ab2005461611780a49e4f0e7c79351838cba12b42225181854218ba8bfc45f08ba184c32185f0a2fb193418d86a0a2f70c6408d51798f7a19a2274c21303dd136626c84e90be145de87191410e521eaa8bac54d072545ce3ef8726a2e30e648b7c147206145260239148a2db139c0e14f1787d611c20f7c53b1e2d))) (q (q (ReplayFast.packedGroup 6 0x429e04590a686ab0e541aa518d87324632551c39d15450b7616e9220a17342e41a74f718b623dc27cdc0871f354aa615092a8a53f1afc94f4fc387323f0a92dc02b24b51f9607d87e496bf0a1c5af51ed863a47b2968c22325b14a6e150929aa5070c0c941520187324802932c5fb24c9492e1d1924aa43b152c90e4fa787623e9a822c54320894b0e01e834aa257152c89552ab81da3daa26bc54509ad3e0e3158f82a1a703a40b8508b8cee117a839c65508c13ed619682589d6f0c4411f4eb38b621622756c41b08e13a961a190d28ec31d842d04e9b874645d2721c5c90ae5381601e809a9b8704ec7da4d5f8dd23de2404c3a309622022674c4a507d60e542384011802233a46af80b11b85357e0088ce906f6357c7568f891d35357e72192d11abe0044674837b25561c4c78692c31d4a016c8f587fb1d6e0e7c11780a50286051c70280b920e60e848c48eb2a0e70044674805b06f60e8c1b1836507e613f4839842d21154b0e9688d5f25561c4c786839900a6028474d814706824b0c70252d9806a07b40c992d789c2070296ac5db0c16140c29852d3857e18da968c011016633a2967c3a106c54b0e793914125854b360128204a5970ea41c950af8186009a837c449072500460088e9aa01f011c8a05003883611027f5c3931d6b0d147f54e73874a403a61dd1bf027e00e405c8427207a036423086150562088413b4c3982723ec22a6cf570e110046965906f007a4af475a837509ce2a241a58e73098e138c26a821303c6400c75b8011074e3fa46e14011a57a3ad401681e300220d0461d8c3907261534857479180d6002c0d440118a76084c61d8c3908320f2c2f8842b086207bc7598e050fa21f541cd808b0cd61e4400881a8a00741bc01e837506960f4c54484d509c630ec61c83a50b820f140579002a59741bc01e92bd1d6a30ec61c85ad0b623adc1d28375078a2a241a580af09c613541e990039c86370c02390031d5a4b241e585f1085610c47598e05024a45da964c3411f89400e1a083d9088e400a837cd5f00564af475a92590e2e3df472180fd00e2078c73984e786ea139c83752c7867a106c1ca8768a58b121435152c39d6644e475b52c1807a4aea95fc04d1f794af602092bb86ea137c1a652b98a86081295bc39d2311493e020924ea1a70e8479941138226434a937c151073a128420d926ea56b02e408e52b386ea3e22958c3c907e945a620d9168a55f1c5c7be9198a55b0f4c020834aa21b0dd488652aba3724a3c74d8ce9043208441bb90a31d6a13ac73950ad842202522d4c3090c7e0b0c856868c8b4716a41c585a2a5534a6c0b79180a54f02e408a4fbd872a3ef22cfc59b0b3e0e4a83cc5fd0c7a154c3344d2d9a5a41e2952c1cb0afe1f72951c5f725430aa4317529f8bea18ba94ec60104dd4a6e2fd826ca533185413b52978dd60ae478f4f778c7a3dda948c31f0d494a0e358868f8c761a3a935c125013d162e1cf858aa29b0dbc77a5117809e01443b3460f8566183c13b4f578732445a4b6cf7d00d51b861a18345246d0e0636a8f1e83b70ae437087e68097012c678929103b6392c765914d1ace172c76984a707020f0c72585cb1da60cb474b8337042a2ac21c0c1db1c963b2c0a8914d1ace172c769832d0b5a08348ff822f2505076e72585cb1da60cb40258cf10b5a076c1c08ed1073e08bc949926b0166359a1c0cf571c1a392c2e58ed3065a15248a68d6702420e0410682111cf625b411584af013d45360258489816633c21c0cf571c1a076c72581210702122475e805321d60282244ce4b1eae3834090808d03b60e8c2e58ed3009633c41a1805b06e245341b1842108f21224257814113510e0672585cb1da60cb41c087191f9a40a28a6c3a31f893d5e0ed8e4b0b963b4c196804b19e216b405983c11ace3d5c89c8343003e006475e839900a6028439387250eaa3f34935825d03c2021407d8e97025a061a7abc04b19e202cc6b381db1c96172c769832d0b5a3b441cf822f24d64a4a0edc1db1d7a014c1cc8e4b028e383421681430746172c769832d078612547ab9139066e12bc4624f578d0e172c2d68ed123f608bc08e858b004645320edce4b028e38342168143074602742e58ed3065a012c6788343095e076c89c8ed1045e0f0c8ba84951eae2b520edc3a306e2016c1b2842d0b26076c18f83c309294a5612e8f390125076e0ed823ea4df49bc23847b78e521eda949c0a523560962948c0b11b953c5e20d8f16a51f04bc049528984ae0a8c12c512d841e414238fc02f2259096e38f90b48097172c769928f0b823b440258dcb045e4a242d6825b04b10eee21083a30775096e12d8fcfa4d6359a025ce9700960e9c2e58ed32512096c6b385ad042a0ca47d682590e3208ac7e680ad0286392c0968fce8097012c74b528f865a392a7e8c1e304220972025c5cb1da60ca40258ecb07860f047258337094e2c42025c25b1ace08547d687130f0e029c00f83a7009610841c984b10b823b440308ebd072e01147e88f8480974a2412d8d67010e16b46248c4b1d8a3a5c10a81331f5a1c6c38987190ef23c343d385c11da242d46e585cb1da60ca4330837d04ba096417c8fe1058207840f1822b04d63b2c7f98e7b032600fc0e1820b09ca14e41c783910a9a17c405d802700c23af419e83970ed2) (ReplayFast.packedGroup 6 0x1bd431b53238d864c8a3a4c26d0e9207929e7c29f04e11f1e31084bb0f8d4f3610a82111cd54f2e1e08572938717bc2ef83e685bb270c16e93cb13da0b444f753cb85c60b5c4fb53c9a7924f2c59186bb16d94f2e35c86d1166d4f2636686cb0d662c9a9e3c63f0585120e241847b0725433e02381470e5e000c86753c58c1a18da1d6c061075a0d929e1c5df0bde098c13483e701bd4f061338263007e070a945c26704d20d0c9454c2b845608bc61553bf89be3ece1b5834c9857099c1328fb318f12fce132812f024230ac8ae8bf2821b04340a053bd841a47de133826523ed4ee613d828904c609a49dc52e7864e21ea8d5c22123470a1c142826704ca080c1048549047d05ce8d1817b02e6282a8d1c97d02ee24f2611cb9d03c6308a85fd1ab20a13f6e096809297ef09941348bf71fb631ba018c031217d0456142828904ca09a408a91a325cd46968d28712a2db099c131916ca17f099c1348343217d4ede09e93b6a44b107c1aa405580aa48929ddca1105b627da9dcc10501ad4ede21392e69617099413193b727722c2c1678afca773099413182d505ce2bba9dbc26504c62bc458082db16494ed606c82b101bd444e26e9112801f048400751518e6a0622007cf0b25d2003c8a8530982624c229d9c7030dfe18d434c8296a763087c9b553af83123ab49d6c7970e694eae16092f4a1e3137487853a9817205029d3c1211c1108060128200a35f10b40b091aea74b052c1aa516b876245aa9d1c2c102394e862168161022d4e7e0b092b48f2b1e5495f53098cca1112912c341006e3e5223ac3eb08e9429e0179224967f429c3d14abf90ee06844414a598bce19f23f4caa114b2068455f47b181da0fea0eccb4b0fd22cfa085c3eb02964c2420f81230f5e1ec4396878b03b2042a5d4cba9174e0a5a9cec1211c353fae074911c8ce319c433c85651fd54e6e63c8c7b052d4e666078c11052d38ee0978e3aa72f12041fb538fa71e367c0968dbaa4bf0f6c05d80d89f0f051c7c3925ea72b4e5409681331cb54e5671f812f1d514b3e02d8371259d07660048fbc83ab07540ec8296a727426c97053918c1219fa9c7c12f026636629c6c2c125694e2e3308fe0a7130e44230506b896241aa1b1c37306c54e1e33685f0a3f30e7c20f815723f14e1688486370c16070a29ac6290c4a14d29c1c26304ce06fa9c0c14323214dfe096812f19c14df678f86370c1a11829bdc36f07424d829a5c26326954de62138808a6ef0dbc1e25375a3e64dce3c38712a6e33d4c047536f8d564aa2993c5d70bc2189c993536d84ca099c105536b8cbe4ca29b4c6890b15433e02390cea2670dbc89953298b5e4ca29b3c6250c4e1c02850c7230f163f0a80bc3432142169c8e78425202d4d9625b920aa0bb04bc82e530b8242052c985505d8cba41724c3c9890786261a9b1c61f0c42161a9b0c4b720094d7e1b38c56a097082c7f9904aa2af12c48ab40db8016036a9aecf01102501ce0f180730e3d425e8f9804d212d4d6e1cd9308a6b31294531516387fe458a9abc12f2007128480153558036004c06e535383de1f5c38e925882bf057c7e34195868e06540135351894e0cb40c64fb58b6a3ed22bdc57b08dd4d3e30884ee9e773cec92c534d8a9216929a5c2ad052d4ba61cd92e8a69302ec1f353479f2e15829a2c27300294d0e332812b08814d067808fca9e931b6c7a4533f86220cca98ac66526293d46250925d02623d42369c5b50cbe1b4a99ec72d22a14cee30b83e6a67314ec1cb8768a66f1bdc19b477b8ef60be299ac14b083e11ca999c13f08b9265e7c180df01b20ac44cb5199a3320692998c19509894cbe091818e9fb30ca47ec532da2564222995c32d0d121b4a994c53b0ab942ae10b8665026242aa8adc13f08c143f609c915a8fb312ec87e84f28f8f1f643e387eaa64f1a0c37d5325883633a25b0c10316c14c8e17392a8817b02f4013532184c6099c0e1531f8006497a0b7c16f24c9418e0198101016e03621a9c3eb06a5298e1f59308848709341218a6296c309cc5b05051842e4142088c027016e418a07cc101016e03e2077c0ef02214c760a5931a8ff70dcc3fd91a906c942c612c814321614c6e0918ffe86cf0eb41b353198d2a1efa54ac21715294c3620e930ca62f16d4196930721994c560c787a508893f6610b85b50cbe3f642ae53138e8e4c467be8790a61f4c1c2b0530d824a10fa342c0e9017a1a12985c32d094e062a984c14b083e11c2983d30704b93e6692e86651f314c1e7bd8750a60b1a2459952e981164ba295ac42d25694c0e8bf8392931f3e0c4c7431986260cc2088c319022205b2980c139254d4bfe196825ca5fb04c4250925d0f4a3ffa97dc12d03154576213915c837b12b4195818a836b06f40da52f984c6099c0e252f786de3bea97ad2b502814bce79b8094a5e31074094844086cf18a4315806106cd38ee08f812d1c763ec475352ef9c8204cc72e52ed87920f9a975c41d083632e2871c12f21c547ce1cb91f2a5d3107c3b452e784d2099408d52e58a8615ba971c19325c143fe21890fea5c3082486e8204a5bf05846e152dd807e071296dc019004a06fa96cc61904ed488631580f5052d46ce31491b2a13b0e6c84e519f873a467a397c1250e5d3cbe1c88f2e836300fc0d8472b824a1caa8b3c39522cd)) (q (ReplayFast.packedGroup 6 0xb7c4e64a27861e28861588330935f087c33290a8934f269c4d78a1f08da289a4d7c46b08d228824d3c9a9134e119c4d7529f86ba0fe27e7cfcf042e08646a95213842a085c6bf50af836a4b620e8c0cd215d07360e881cc861318fc109866924260c22948c1cf01564fea8a8c1471f164542753c02b1d4d48ae0a884a10836436a2cdc39109323e142cd831f096a1a828adc3f319c61fea84ac4b5203d41a620e906925e140462108341027e40441f0922b08ba456c25991ef21294a361f0933281c3014c1cc80e0a02746e40979012a4af2b4c56e86bd15c149460a89184a17306dc85c41cd839a009a919c5f70c5d4666324869ea2f316f41e241a78b8a069a88fc1cf047d3cc61d98f30a1b317ec8c091790fe115de01687510ea61d047be9198835b150c10341a7834e447c33984dd0aed069e2b8857309ba134c9c34005835a00140d34a638ca24b82085c39502150026252841f02960e5453190d90f5e002499e52178bd61794219455f9f923dec2af4b1f81d212140b64b1d96422c741ff8b1ea42b0d0c1d0839286bf3e0c013835f01ee0fea8f6c28b04fa07c28e5c225237d1cae3e881ee8313049439581470006062439d8ff0a1f30da487c4563884240441f083410746455c888861123de158c33e5023824a408a74ac39d025e3a5226cc04109b20d328c9d00f0e461e2c95f5189805645628bfc76b061145ee258917187460f128b6c54325c5454e218842f213d44ce09c8fd2a227068499150b9855e4a62852c263055e0a5a827c1b70c1d413635d8b6e9ee30e9c1e24f638bf63d8c8c04a8d9d422a349fa8b329e4309fc14881049d63485425e4ea9805a3c821b6c03706da016c0424ea18d0e4fda74dc6b727e52d6e2e091328fcb1f945ad4e97827242e2738c39f1ee138fe1d292c89c0302e48bd4bf3825a2fca021c04322d936fe30393ce86130c249e34d5b8852454a07cc05701f1339630692ec98730aa494f4c3381d247b2240c0f509010f3e07883ce901310844044c31872245fa571c64907252a8e571929116d11d0e39090750e3d12f674d8ce51c7e3a5c3a184bd00d6139c73881e3005a2a8c75844bd9d2e36fc71f8e97209e3e2475484ab0e8600f41a583dd18723a841d08e9b19ca2a2430b83d31ab60d046198c3103c601c438787a108260fa425e836098733a6c6728e97187200b46dfc4e71ce130e674d8ce5009a38fc3a1904d22b21c240358f0d187238048b88eb098731d0c61c842d23764e046df504f86ea3a5a3a1ce9709ce1d0a6adce9b19ca03f471f4743a14a131c6ad904f1d3633940158e7103c61c7c957874292db078c015871f0e861c5c005896ca14b443474b504f9d2e139c90b4e9b9d3648ca7f6c4ab248d3a6e74b8c33186202c46df803706ee0d2c1e98379068238fc7c483dd1d52427c8bb8e9b00d53ac60578dbe9d5f3f0c0354ea7a09e46e274fc3dd213d3a568c4926f0e26472a737c6910b4112f625e92569c7b014c34a83af01c3169c2d0822b09e203826ffc4b500d51fee02d87fa9b7b14ec1cd8eb29ab30cf499c4ce382c60b2495a4c2f844e46fa616c4d3222513a629d919303dd01ae0359250887f16843b0906680d73fb46ac80b319c600b40f180af1b7a011c71e84e91d6239bca078ea7185e30b425580fd00d61c2c7e48e9506820dd49618a891f8a0f4c20c83cb087e427c09284311bfd13a67f68d591d2a13a43e68f0d015e02cc6de90b519c539be7f68d59074a3ac41d08e9f074e36f47c887211ef63a54274c37509ce00f45448e6f2576131c2748eae9fdb3fb474f928d19c600aca078ea7214a38f27f6d28d19c63fb40f192519cde139c74a4fed9d2a0dbc1d08fed1d623bd427d8013281a0d2a7f6ce951fda3abc2738e6f0e3e1c4c786871b0eaa1f54108836f251a338c2d881ef216a095c2638dbd04560d2491c92511f8d3fb61d08c2f185a171c9df80130a863fb2a0cc32d0021482629d9208a51b503c7538e9506820ddc8518037098e0d2c1e984e7225239bc90b8eaf0e3e1c6c3ea81ef1c7a3ac409783a51ce63f1420c928ca1e708bc8795417a04e2c42a0ac3751ce5504e1f0924ea8230dbc7395185873e461291fc32d01fa48fa82ad0550e49503e9598e94a81b0d84872cf0921c9120624090e4a817442406b5409805e0242a03c597280b0c7c35054038422086474254018bde0fe29ffc40f13114ff69fa8a8d27f34fd49fc53f7a7fa2a349fa93f6a7fb1acc35d86ad16694fee18e823ea7f31b1c5bb53f58d9a1adc9fa53f78d661aac59853f58d862dd29f9c6ab0d6a2c929f8c2890bde0fda9f7c6b30d762ad29f6cd6100a6345a943d287014530ee1f08c3aa7d701a405a53e9884e04ec22e5177a1c604bc8bb87ab00021c748db50d99f7a4364674434f898e0d3a9f3c32b031d48ae1a78e050ada11828eac22523a9162e2c587230d0e1e2c915848ea7cb0dc41e24119a5ea0462965c42d06864b2a9f1c039225d19c68df813f0ce14f867868f26952b14ec2d88a94a7bf16c482853dd82c2125282ec219251e1c6c38c87d50f4e42f41c1905ca41712d49055077805641dc92c53db8e323f349ecc4a5263919c6338845ea7af00ac04a53d5828e4642854c0930e361c643ea87a70abf42a42af41118326044286dc39d07d6436c91453d383ae009a9e8c2b90c16) (ReplayFast.packedGroup 6 0x29e23eccb9d00563e7432f8c348e930cb4609407b850e0a142e0823f0b8e01dc03d825797322e7c2f485df050a09ec5c383330cfa26e203dc5c7050a17a42e086a10b5a0dfc12c82570646078c3a490b50e4241d47bd83c324ae31f461281ef0ffe01ea3a4c5ad04b20c8c14285e90b821a8463f83c324ad0dfe02382850bd21a84143827b05121d443a78f7b1e1a42d45a080a3273631fc0a1837f073a42f463983bb18cd025e142827b0672025c1d08365002617042e38b7b17d20a142f486a100ee0f0c8d18749179e078c132826304522f4c04c83291e891d2699085191361025e2e08285050e08fc144806726da099c13492752346025c05a4195832a171c3a491a28e971f640f74749816608a20cac06900ee170401a899f270615a40cd8287050a08fc2f485df04f6099413185cb0a320ccc33e81950e92297c5638acd15ae2b6414e860113791d2613282630fc60a8c3a48acb15a22ba457382cf0bf61d2a3a4c2a304ca098c4df8ae5159e2b240e482d50c021d224dfc26504c61b0c991801105aa2b123f1ca5d14ca4c8c5334195832a091c3f18c35045e2f4a0cac2850bd21a841328263032a2cdc57b8b39160a2cb453d82a90bea26f616d874b83921d220cac9bd032a2cac59a83c30b0a3a6c63f4195838e0994131819515ea2c0c14e860105b61d220cac5f5032a1aac3a587f9254126f6132826314d629bc53b8a7905b64dba03bc5c10bd2177c143828504f60a2429385cb0b8e1a8403b939b18fe0ccc33e8c350652197c1e18b391d362cd24dcc3290cbe2b6203bc5ad0b82144429385290b96171c03b83a106ca011414285e90d42078413d89ad07860ccc4d8cbe917c217a42ef867d17a60ca432f8b0b16721ad459a49ad845e0e7c94340778b8201dc0f68287050a08fc144806704ce099413491a31de6082a03dcbc71f5a2e7a03bc285050e08fc13d826704d207c403d807724ea4db24d5c56b0d56233a4cfc035264120be02993e0901f30640f18b868fff131c1e847f385423d8a2bbc2f30aed1f8e132826314da099413182d505ce29a23ecc4c706f11a36a048c1a8c7f30ac19691ff0286051c0a88bf68b53197c1948a7887a300ec990435d8f72004c1b590c90a8e0d2c1a683c9213d0b163298eb4840f0d042b984ee83a306cc6b141b5a80635e41098d4a83674e9c7234079856201e4145833082ab0c1c16240c388d60c3434740839072009a03cc2b10106185403c86eb0c6d01e604180cd05624f3c06480c300f2288418992c9066e1bbc0aa89a7020a01fc03a807d0dc242bc29b415585624a6408282b100fe01d403e917100d614dc971918b036a484c41740cd8de20cda041c155144e4b249c38a21279e081c04180c31dfa033411483370b921be2066c0d1051e06cc066805b04ea06cc068828f04c60744105904b07220f420e8c313246e1ec41e6849507163e7a0aac2b1040e288414792c9144e034430781b3020a01d406640838562081c8c580c900f2288418982fb270e4b2451380d1266e0cdc35486f50b52020c4ee899f13d6279c4f089e50c061a344d992a10fde201c34791e708ca11b42be89df13c61ec41ae853681070ac406882fb231616a431f89ff135628c450d8a2d03a205544dc81b723da020c50a463f8562034417d918b0b5217f431f8a33140226b451b81550d1a26ea0aac63d04c2055231fc2b101a20bec8c585a90c7e1a3412489be8def01a4082468d836e01f48f6463f8aa616047c085b7901e1f8c2db45a9940a28ec4f48a1d145e28d451c863f0c061604346880d0fe64a844de81050106285a103ca27270e01e49e780c9259216a437b82070fb209143ff85cb066d1ffe51a82df14011f662d480d1144e01e49e780c925924e1c37b89fb040e0ac43ec89d90816272c99b89d1049226c403e81048def03444e689c113aa27244eb89c513a618f4355801122fe1ffc21b90790ded27060d68fe71d611f66307819b01a227544e489d7138217fc51489b10a2a149c4e789d10afa072c2a987d8945309244e886f3066d16a60648079270e4b2451390350b5227367f3860e8b530ac496c89ff13c228c451789cd145a091412086ab0b5228ac4dc85850a2228a281ac0c900f24e1c51382b125b242a24ecca0314720b7c4e946f7a06a272a103c9d913d20b7c4e041d18bf217fc51c41958552071c0f24155838e187c15492a10fde1dac4038763058e0554347407994420c4c513811f254e065419b86f10dee047c9c38a2701a20ac49708207071e01e404d8013002e074203cc195040e0e3c1588a2123164efc03c81f903a101e619b86f50dee01e403a91ed0a6d081e1588a27270e065419b86f70dea2884103918b246a4abc03e8536a77f0ac48c580d1144e4b240ca83370dee1bc437a8a21051e06cc0db853700f20332970c11f1a5a4e247d090ed08c7462c2b94195823e28841899387144e034415892a7279e34b423191c3277d033613a80c3019a098c0e88195071a0e3c37092e0a79f0ac40598104a77f3e7c94c538785624e061888330a5b33f9c96c533d825a049c6f65339832e080a999c1251b1d27ee4e489fb05be2872976c6250c4e1be2971c4e10a6d41b6971906d09794b8e330865f1d8901e603c8104a5c30f4432985f0a593189c18a934aa55f01fc77e4a938d562a4a854ca2f13fe)))) (q (q (q (ReplayFast.packedGroup 6 0x28b67ba8318843700bc10d8090945345d48174a2787b60f8c82b4a218b9215c250ec5c50cda15ba2e6c327025a4a52268c3a307423aea266c4cd0b9a134250dc037069528564eb8f3093d30e344f449ff809204b4658477f8efe4e224cbcef52192004c4cb49fb96ca2d9c3618b2093d7164437e400d9e1a14ec3b4800d1e4d27a64eb856e93cf422498149e38c5618a41b049e18b8e277e1d0937692db08444b649dd96da2dbc3618b2689ff13fc99849d9a1120f6480091108c870a0413e8170876f191432183b70725275e21183891859274e1108d9693a30e3c1a38345070e13942848e6f0be1273e33686731d69273620d865d226d27260cb82332571096e0f1802d04b527168f78fb88fbb072c2c287dc93830ca41078258870b106c1cd8384937f08640f787cd0fae3c3438e8f27000249624dec13b084e370c700817086e7016c1b9808480c7084c0f1806293734e4c2b949b182724f8a0aac63d02a9267e15a81cf03e1266625e820f1c6214062738e4a80870864280804292df023405a495b874610a41c945018a02138410882151c4d203e20e84a921c1140610685008eff0e4489e91648a03150c791404980921dfc2808de89007150c8228f4709c20c5c8cb85748a03083c6f54365873a08bc344858c80cb019428083648f7316f42d34049809237a43bfc4e71bd9127e2e2911884b7011c12d4049809237cc95e8dec86bb13eca0641a58836433432e849f236a1f4a031c5b11fd101266f680631bde069465680491a4a01340f1802d015e01bc6c5870907323c343c383571e2242d4278822b1bea0e942e0934c834b01240598d2480c701246928063016632b2031c0491a4a0dac54492c303c6018c6fa85b1015e3fa46c5406386d60d045f88bed1dea0d7486483ab00c60e4c1e490c7213d01260178803195a3eb40f187171efa01246fa806f212237b402287b91bdd01264018cad03c616c479e822b1f5a1c6c3aa8fd105fe1f540f784c71bda1c4c78690b51b16482438b8f7d0e8e00bc5f58bef00e601bc84882a5001601140248def06d20e9c0d280ad0efe481c91c83ad05ce120419783c50d92144453f48039006203c6fa4803a3d637bc01780b1074a17046c5809110061c4a407c02f1bda00dc3f184c726a5087610e8fac900715247ab47ff809a153403747e386ea0d32088c03f02211f6612f83011e2a09b219ac30f0de20cd23e7c17523b109b630082e704d91d2630692d286671b6c199468d86461bec9fe801081ef03dc90d41e58c0a068491e81e4869f0f4c1a7463f828203622f6c3a127c916a622a83e68a1b114c1f3437f9eae1c4a0cac26504d210b492241058d2a3fba01dcea127fa2ce2018c031041a47dc1bf803b006208340ca8213020a2eba0cac37f006208340ca437f807600c410c8211277a308201dc031041a47dc018803b04af0864021c215097900ee018820d04ce098c01d851d25b900ee018820d04ce098c0df804300762eca0cacbc3020b02bc8d1405580563e72018c5c7020a06545e1828505120a1c13d93990062172c63e832d009601541ba8f891732318c25680fd202504162e583c304ae170401885ad020a0dfc609850d0e363eb40588b808a1b1f549d88bfc86ff098c196837f0e361f543aa8fb504ba08ac0f080b126da14e43ec855b2762131c815880e86ff2fcc0494105806204140588b9e820b0dfc60b85c118fe14ec13d80310b5a0a24131806900563ff47ce871b0caa1f540f7905f18b60eb491c928b0a1a144408293f101fa16a463584ab202625bc4ad9113133116a6210845f01a6116a1e8c4a11d590dfe1ba8c5084af170414285e90d4206545e38257045617045e2853b00620e9c2d683c301562eac7da837f0ea21d3c7bd8799217a42745dd8421177d095e0ca8bc70b822f1414285e90d4200c41d3827b01624db45bc838f0722095c1e183c106722eac196837f014e3e541e88bb7075a14342888f4103c600fc5d743d1978a0a142f486a10bda0a1c1a8850307a2161458943d197562f1c2578b2686ff0a1c142827b05120994134811d092a2ea45df814b0d12129c52a42578b822f1429d8bc7050a17a435085ad04f60f0c19c8bab065a3ed456d8ad50ea21abc3e74195815e00c204bc6ab11a101ee1b483ac806300c403d40779f5a3c1c0f7403180ee0a142e085ad0bd2143428285cb0b8e1a840188be917c2025c5bd819517ca14ec5d1802b1f5a3e7438d875507a2078c7e886b10d862a5a04bc37917a900c62e082870bda140c2e385cb0a0a13c403b82850b5a09ec14480970062267c1bc825718fa2f0c31f939884af17042d68c4d045e0e7c29d85890fb641d43468bb2812f17042e385cb050e0a1411f8097173a08bc12b4097850a17042e585c700ee0a1c2d6827b0512025c9cd8c7f06fe2f141438285047e099c132820b0a721f621bfc5050a1e2a24626407b8b960f0403d4097808e08bc4d6837f04b2078c04b43d1a7822f3a0cacbe117d217a42ef828504f646ac5e783330cfa2f4c0f185a8812f42d4390872720ea3dec3ef8fad012e30941968bfa812f025c29d8e71032a2f1c81683d0832b1ac49944097a47631f203dc195050a17a42e08077050e08fc2d685df04f6099c13282630b8e025c105853900f608bc6158c7f0e921f645e2880318460ccc33e8c350cbe) (ReplayFast.packedGroup 6 0x21c456786c710da14944314897866e225c43086ed071e00949b6820504162b6c2b58ae110da1b344374adb8dda21c456d86c71e0221b457ac5b923f52b86312838f068e0e1c32390712721225e1c78347004a0e1c9b6820b112e18942938521160643ec3239390912f0e3c012820b040a0cdc3768347068a225c46689ab1e023d347a591fb0b722bd446586130d962304462847f15c126ae4668ab911a226ac4654897866e225c1c78025040a1bb45858ab9162624c449386b10ad624ba589c6c30d6e24cc2b5892c96170e3c012820b070e3c048fd85b90b4a145c12588e0912f0e3c012820b0dda0e1c4478b0b11363c048fd85b9112a16943668515112d2c2e35d86b7112a149c44b4b098dda2b9c36186b1234e24c2582c6ed119e233435586c111a2469c4624b03871e149c290856e95f70ca457bc32d1c6d2bd61c783870b721694285856e95d30e3c29385210ae12b9e36186c912192b9626487c30e0a09ba570c40111852b6e43886b110e52b6623f83f495af189c3208eb484db0a6c1364ad1a79a354c1078d4685870b0c4474acf959e21c2566cacd12452b3e43086c310dd2b3649086c311912b2e45f88e30d862392564c6ed1e9e183c3208ab8958f21b40d088a8952f2a5c49489270d86232a562cab9125a1adc4934ab995721aec3668930957b2af435d86c712652af649686b112512ae646886b311992a5e54b88cf0d7e233254bc6cd0d8e24ba541c6cd121929ee979844094d704a46fc46ed868229ac6b586ed1c9d1c560a88f0e8ddb1bb438a8011066e4b9a53cc8e314ef101446a4a6f903210444714a6d883e436a41cc83f077e20e2534c41d1ab129967b2856e8e2b1c541a08a6b1ad51c56532833714de00441068a77064e1c545368a65002208345378a770e2a02c409683410492373c8758f108e2b0cdc0088a77064e29ac05a88bf14ee0d0438a81e119ea445492d471594ee0c9c1df834110c2092444780ab109629a467a802b009a1c5492d4a778682393a532c34114ee29947274a77866e00441a08e4f064e41ea537c34306823b020e9c1d30a0529b64308081117d28e6128824d11c2148c43642d9916220dc51c82d92172227a535c0b3068229ac0578dce94d70d0467a8e4f013a0d0c760804d071e0e341c38a6b1c224f540a387230e4a3df43c58fcd217648a473e83e900220cdc193931b1096126c0b59047091d29ae1a083431d820e64026838d027246ec0a190310e463df485d8fd31cf90b5e535887b05ae227a535c2d1059e21da534c17b02f22312533c139272529960088337064e232a52fd09b1d692976127887a94b323ac4788a4d868a0d0c2088405103648dc4744a3b87d6127447a4a39906e22c417088ce946b0ec47fa405780b6015c1fc4a1985023dba1b1c05b06c528168c68d6c935b4eec16782e714092636210834107be0f6451449698bba29623dcc53d074a1ee244cd1451ffd042e252810a8f03116c06a845e8ebf00549a480d68e630fdc96583f88ddb085400844c1868e1302346c60f01b9110e9618a8907a6131c9a384428d1716c410c89ad045e000479d4683847215a62a48229040913661b590c8892f01f424b447d8c82182436a867c876f09f413f80ab0c8608fc23285790d150cbe1888fe2864b191c34142fb92d210342088abc858722643618896817b015c05e41b9885a0ec49ee41af87960f9a09bc0f5272d04d617d8b5716360a9c26c8135026e2bec0d78b5908ae28e47b141af826e2bec26c8b5716360a9c3618f62826f04d41978b56826b136417d8b1b026a0f0c346413589b22d5c58d82a7026a2d5436681371ec62bea09bd0b904a62a0a09ac2fb11ce1bb42b58135167a0edc911413594322d5c58d82fb09b21e0457d85fb054e09bc3af87310eb21dac2b586ed0b5a0834473801114be15a421a8a3508022a0c5a1832d064a04d409b808d045206e40d780f7058619f42ee8a3b161207ec837847d081e3bdc4c64a3b82124e5c52642c38c72191c1618b088f0315ac37688e70c2a28ea26ccb1b16ae136450c878116b20b4c58481f515c20b9457d90b9048e2a0a26ccb5716360bec3c08b59054e115c51c84d901922bec1678b0903ea191c5708a55169a28d45418a5f16aa48cc3f787c5254a2d3c0e98a5c94bf1bb47ad4a5d85760a9c91987f10eb6499403e819b03e129562b6908c89b32d5c58d82fb131a136458482cf14ba2bea26cc78116b2115c132864709b128e635486cd0d0215ac5aa44d98f022d642078b3d08120cec3098b430c560f2426c83e68f030bb41738a1915f60cbe0648a5d13190bee5ab82fb15f62d2c52a8b4b0816034459e42fb96ae2d2c17d840b16790bee5ab8b1b169610444c68a5f0bf60a9c137875b0f020bec0c180cb14310bee58d8411131a297c36782a7065e0bec17f82fd15c22c241328a3905762a0c0fa824d1571297e1728a190822102c4c680cb1679297606a840f16792956208898c8ad32d343088ab916aa15a447386ed14770edc33e4a3991ce102c2088405167a26345a192ab0c5603b41e480cf018a450c14b93d315d528de0ce92a8946b2bec0d08b57146a4aa43668b550d9e0f0c5a54a35859e0b8c5848ab903ea091c5704a338842117a3b8cf77026a1cc43b84a3195c6475a517d14f01590a7e14f929c908320b441981a11081)) (q (ReplayFast.packedGroup 6 0x3c04105431b863619342e086a08ab309c408f86ed04ee246413c84531e0209c408f86ed04ee246413c8453066e2a5c2ac85c1234d15661a085590d8622ec3cd88548ab30d0445e879b10ad114e1c6802302360c1c08b427995b61b0c35b893284ef1c1413c80970ab209c419b86ed0d02098c30a8ad70046047c1c6811b00322b3c46886b5118a114c06c82b1023e09dc7e983410f764cf469c81231a511eee1a08df91aa6048471b427984e2047c19b86ed0032008c1a180df01ae184c95587bb08a6205436786cd04f2242c313864100623ad240ac8c3080a23123ddc271023e006401180df0c260d041a283e68f370b4c57347058dda0cdc56788cc8ab31854323867c8a1f143c541890a8a1f1b44367892684e31bb4567827084f309e448986b7121909e636786bd126109c619b80970dda0d1c1a0850f04e213bc3088ae084e309c43828337118e156413c88cf08ae116446288c10f36218429388408f370cdc46383370e0a09c413c88cf08b2230422b88c510820d04287833704f2233c382827108ae23143cd889f034239ac04b86090cfa191c4588ef905ad1e6e19b80970dda1854307867d119a190435a88d084f3156419b86ed04f20cdc04b83410ab2012c376865f0a1e1e6c29388608f370d043dd8e6a8ab3143c1388705066e025c3768341119615644678a970aa639ec3cd88610f770684307889e8f370cdc41f455988ae211c462450f866e1e6c46380970dda0d0442288cf0bfa2054025865f0ab221ec42488cd0d8223143dd81b7112e232428788be912f13c41de85328f77231c0cd80250032227c0e1929b0a221d7446487c10f75212642288150f36009400c91090a4e070a40ac3370dda2a5c8848814908b09c43828337012e1bb422b8459118a230442288cb108f1ae436588d108fa2332422c3371056210620588cc9057149445f479b84e21c1419b80970dda1e6c22b86110cfa231432088d10d721ad4465851911991e6e19b8ac884e309c419b882b0f36233a41fc52b117d20f613c8a9690571bb404b834120d92056376802500322b8445f852b038509c613886ed012e0d0419691e28f870d141a18ad884e31e6c13887c28fd7186427747c38dda24bc48783370b5f0f0c54b42718f3620ac307882b115a0a6c40a88ad012e1f0c48d86050dda0d0443881a11cf6239413885250a261d6449489230f8a16bc3f5483b8c1a0f9a3e1c34706821f0a415cae5004a006488481c3102b14ac47247c38c1613ba3ddc4bb099d1e6e04b86808e0b0cdc04b86ed106e1c143cd88450f761b2435e884710921824320867a8f771eec419879b221221123ddc83f0032008c13580d70f3621143828337106e025c3768341004a00646af92d3108e182c36388430096149c32e81c3108239da3cdc337106e1bb436786cd107e0f0c4214705866e20dc376838d0682007c1c380230d4a1c1442286cf0d6e1b3441f88491086189c8f08f050c8200c4056811710563ad47808615106a20cc1678df91b72051c71b4705866e20dc35280970dda1c1441f86bd08fa2122382c337106e1a946af881508a620ec1c6834506864df414083f9080620f2352c6ed071a0064011884708c21b0c42287492815187620188fc8aeb154c441456b8e7e1e6a294c38f25990c7e2cb820a860f12147a642a9922e15644944097866e025a13cc8cd0d820f0c462409784f20d0444b887b0a5207841548ad1049e232c376838f004a082404b857513624e4a04bc347068a14642b384dd119a233c7a580968553009400c92d684f3225c376838f004a1c142b582230c1e2a5c4d5827904162bd47804279912e1bb446788cd0d8223142fa85290552187457488c713562a5c2a781f50b260c7c2cb88b111921a945828261039212ec23f884b0992230c18387c101ca09e22c9c3470686164c77d456b8e0a225c294854f0dda0d1c1a1856d0ad6231c46582490b662ae4447819b099a1eec3e287eb1192167455f4705912e14a42a7889f053a2bdc2b688c70342181426687c30e0a09c257bc38f15d2171c2b74ae9912e2b2657086ec95731bb41c78347070e098c3078a97157215b4564862721f52b9e0848df8957f44244d5419f957e06740cf88a495c322fc570851f152d2b9628f88e495c3146c28c8aca959f0d0457d4ac5958a24cc35e890e958b1b243588912925f1b24367892e92332b9c49786cf121d225e376834115ee0ca4376486f880223d2294cacf0a521824312838f068e0d0400c8345070e008c78f91091ef209ec83883e701b914a65708acf112e153c376838f068e0d041a28343158a14a48f0859d063e15c429791d303ea42e443786cf0d9a242c23f88fd08021434477486f9232248445d88ab09760a6c167860515c914a63768ae1158a0cdc55c8ae9160621bc29488e296071adc439852911cd2ba61c785711626249a562cae1159e0cdc3768567158a2b3c2b684dd071e0d1c01283451e960822570cacf112e0cdc376838f068a21845708ae91606189c8f086410ae247dc7b24b039572232c29488be95c30cdc4308acf0dda15ac4658ae116062ae2570c337159e21842b588cb112e1bb418f91d315c22334581c2bd1e3d2b861a083450d96231423f88c308022304286c6130a192b3e19b86ed159e2c0c54b852915952b6e49886b1125d2b3e19b86ed10c2) (ReplayFast.packedGroup 6 0x1b9445f862d081e13840f881cf0bf1103e1e188e1066a0edc47185b70db2239437288bf0bea0a9c354862f0fe21d6c316840f0cd3094443f440f837647944504333876e238c1e188e1066a16dc37288bf081e234c31683b711c60f0c47083350b6e1b6447285f50dca22fc15386a90c5e1fc43de8347068a185c7a588b50c7a0b543348a390a9e21fc0dd8332881f206420788e28c5b23841a383430a5a16742fcc24b112116de37686cd117e0ad43f343b7876e239c36f81090d4a23921dbc335057a0edc47286e91e3d0ede1e183350a2a238446d857d02121ab429086f511b222fc2a983030b6e479a19ac3c311c2218c1db88e3066a239408486f50bf10cd61db88e3078623841c780250dd21bb435288e70d7622fc15c933f066a082a1dbc3c30c5a0edc29b45f984a622fa1dbc3b70786238437681090d9a1acc47288bf11ce184418a8ad704f60ce21dbc3c311c2218c1a283430d5217e445f86f10dca23944738c390fde201c7c08891062212d41fa88d50d5621341db83308d570c34236868e8bf3218c1e1825311c1143631785f90a1a234a2d4c341068a185c2d446a58c122b5c13d83808caf098c30a85f08c9b0b8c43c460d8c1a2962192c3250411188e0fa88b88c3b1554452450f8a1e231446686cb1195186e10b89988c0f0c0452c86e10c0d183648683ff11fd181e205886e8b5f184c30483008b2f0a0c14783308b0b182456b450d86820d1428645818c262b5a2b3c1e1004a00640df83470682056430884ef0ace22a40ce8886863f160418f892c8b0316042c2891e880b241c20288f88b270d041a2861b07cd1646479855311dd06ee0dd855888c70e3c231856e8aff15d40d088a90aa622b22bac8710aa621b22acc34706821faa265c87b05ce21da206c3470686074a180ca590602103c206890c8603207c18088268877132c40e843b1035132e265843b080e23aa265c8f5081a23a2242c48508a623d420888fe890b207c4138405103911a61c68345070e0d0c1fa845587f203d424a43fd868a0d0c07a83fc88a71024203890c8877100c1ff881e878f0c5c822430b8b0a0c2a071c0e30212233a1dec2a9111615d444342a98552155c2aa891a8667042435488e3116a228416d87f2853b11a448141e5853a079218fc57f12490c6e2be8892860f34f43328d36860b0e448e340e5862a0392180c40b14990bfe2a08a1c84df181c13742fd868a256a162c22110050b0e18a8332837b1aec0de42a5872a4d6214dc3a32129030e35780c284f30e948bc427786ee286a032c3ab00c909c618a8f4882131954084426da6ce4eca130c3ab202d097e1cc8e3c845b12849d741cb8a6a42020dec5ad27f1068e3129326833f04c40de4109866e04220acc19f10d221740d1885a8213038c0ac810901c60efc45f41598dda038c41e415582ae0122084c8c50dda1b1441588ca81cb0e3c1c6828f061e0b12071c6ed0646038c343827107862af2071c6ed0646038c56580e30dda246419183bd152d038e07186ed01ca0c6c1df88e481cb038c29288e481c71bb4364815503960394084815502b208b412f83bd0b26239c3e194070bb218e432692d30a4e218c46988d91032235445a88db054607242ff80e30c460f1c13082fd0ec9097e11686ed0d8e0d1c1a18abd11de245c3e1859d0bfe238447e891f0a56188c1e384bb10da4424454825f034209b43ac875d0e0e1f0432b84ca845b1bb4363860b25a6146455e88ef104a1f0c30e40e58212055437686c701ca08b40ac827904ee2af41de88e684ef1bb4363838f070e1f0c18391a704ee18e41df829b0a0e14642d2429b8af2238443188d311b2235445a85910bfe0f1c13087c711b509e6295852711c108b637686c9045903960aa86ed0d920394116c6ed03970c6c29288d682b30d041a2860d02b21a941f340e58786055437686c7157a225442987c311fa188c07281cb122e1484123886c83971bb436388e10a5621b488482a3038e22a40d087d882b30d041a28455107505563768919064616ba084c6ed0d860c8c00c8023023e0bb41528a97123209e42298155104e449406c8f0102fe22ec17e810910aa0c8424291db039504261a0834502121dc421a83e682ab047c37682a5123209e42298323152e0bb43618343063e21540ba82ff0602034495588ab02aa23fc12f829b253a22ec31180e50eb219347a687630e66501c2328159045a0b0a17fc17505da23c4780843b11760bf40848770854b047c00c8023054a1d2488480de854b047c00c80232815072e56682ff0c42047c376891904f2114c1918a9705da1b0c1a38345086a0f8c7a588bb04c20bf40aa80d1104e0a940bf87710212215458484810b2e23fc16180e303961d9c3b7830482ab0bb408f8019004622ac06b829b253a1d643b5815510aa0c7e1908b1e85ff1884376827912320c8c54b86c306820d141f38a850c364774a0388ab11fe0b0c12f829b253a0bfc0e587590ec6039442a827786424b12138cac511a2233c35788c4812f09dc04b8271023e006401180df0e92035a18dc31b12521b44487431b8d8e1b244854277a212025e19b86ed04ee2a5c2ac88cd119e1aac468831b04e2047c19b85590dda09dc46788cd0d82231435588d108a6025c1a08a970096197c1c780250f36212c18f8b048f3722c41a08ae68e0b))) (q (q (ReplayFast.packedGroup 6 0x30fc2d883f9189a1a5462283eb0dc109c603c83bf04df0a8c23483111fc612120e7c09700f20efc37c8703062a0d0c7f1862d0cd218ea0dbc4f1039e09bc2d6852f0b5a01e404b8081036e47b41df90870e0506de2d683bd036e0ef42a78079012e006401183bf0df21c0c18a86570d5509be0e78079012e1aa42fc83bd124e245c2fb84bb04de133c3da87f125464604317857511520a641558081036e07c4790882484df17e4278852f0bf2073c1de854f033608a404c88431252067403c8097071a0d040f080810b0a1c0c485845f064610e47498ced0aee09720e7c097068209bc0e78c271d3216fc30641cf84de0b642a784f100f2025c1c78341070e0f041df8917039e1b6c2d08c4d0c19073e25d89270bee0aa40ce8887012e1aa446582a3054e190491981cf0fee22a43e082e5099e210c0cd8ef884df01e41e082d90a9e06742788927122e221c25d852f0bee15e404b86a9071e42e445482a123021fdc3f887f90f821d6c3c184cf03363be442182d306364db41388581119609bc47742d380f2020404b86a9133e07d494882d311961f3c42942d98b6213c416c85ad0c1b01e415483bf0acf0c04206c09706820d14309870707cd0b662d68079012e0e3c1a08019068a0e1c1a1826304ca0a2413d8287189a309c29783bf06f616840f883f90db64be4306840d05b10c964e1830085530e3c1a08387241e313a0cec4f100f208340ce8207064a0b441e082a88ab30d0410982171cd50b461068341009614bc16880790102025c1c78025040a267c36142d18682012c1068097071e0d1c0128019068a07141028209062e0b4413a8f4a864b06741068207071e0d040128019064a312c2abc4bd041e39ec0e2851ba136073a192c20d071e0d040128019042e084c28d81c50c2a3f3c8df83248a370d047354207812e0e3c510419d841a025c1c785571c86155c10384e1012e19b403c851b041a0e3c1a08345070e4ef47b280830506483c6278c1d253206742b3857d115d155e106820703c2155c96d85f9048228e4127889511960c447fd45578bf2081c1a085590aae083c10b8e7a8aaf093c04b86a9124e28dc4544207841a01e41c7834700321bb430885f90aae177c10385232705155e03c85230dda21b430888710aae12f41a0886d0c2221c42ab8c4b00f2025c1a3834505e20b7c42e885f0c3215647a589d10e6621ca308c20d09e201e41c78341004a00641c3851b086e1844291938310da020c2d088730afa313c52f46ed80f21b74291838f041a15cc9de886d09e2025c1c78341070e020c4e785a10dda21ca3a4c0970682309c61489ce8dbb172404b42af855e1b7446542d7871a0b5c04c92f48e2b04bc38a431b863e225418f831b11351cce2be8ed08e0f19bc75a46f583860ff473a4693812e0d141c3834307ea0fe407a86931f7d191e32388288de73af41f58eca8ddb15f462746e58d260fe41448eb48dc3230c12988648dbb091c44a46c3877e1c0a0dfc617071e0d1c0128019040e148c0df46ab9fc6035a352c62d0cd33dac24246578032026484392428c9b0e342c9c0d508be164a323c8250aa6208231dc01900463fec06e462d8502406a30ec51f0add181e03f901c86030d141a1860714b20c0448683ff246e23fa306c4850196181c30645f9878201e22dbc90b118a094c43342d391960b4c45c45af8a3e01e22c2c3bf00f1143e132864708ad1436454861d10ed11b6421882d049220c2235c27b0661115e31286091d690b5e16b88b10c9a227221bc34706824d3a207c0190132490a206c40d10660b4c44e440d85ca0b3c41a43fd958e245a1dbc38d070e1a4c247426f85ca09ba19ac32f04090cce1298a5c860720b441b825310850b4684386fa81cb0a1407242af8492094c44742a38a1e1c04376429d8546244c14e885885470a8c4288467109d0a8e235846d11e90a7e1c6838708d2123a128c1e90a6d073e1a383450cad042603e927e81c70d041a2933a8187167410240838c222b5a03cc1cf0062042403c808301861b742c280e2818701e406188d6810722fc46b88e70106030e4718a6f11ae0d0c20588d3255629da041c6bd0dda1b9c472808305d60b9c16a887f114222d48278863048e07d444840838d7a1bb437388e5018620443c1880b0f7a18ec0128019003e008c21b88d304a2477c0c181850106032c40c42518546149c43140c3a506030c2328467109a0ff446a410980f20e1c0848251062a1b6c78d83c5006216bc56b4251821201e446b88e7039e1bbc37686b5252e238a0e7c079070e0f12084c8e5021201e40e783870dc60f120e7c8e5021201e446b846914f20e1c37983c480f30f0c19a83b711c6073c12882a705560a8445f88191142034403c88d301da100446a425191c6238447386b30dda094445f86f1056a23942fa862f0fde201c7c093811121094647188e111ce1acc37683230df614343f787c50ed6094414f82af11410a7e14f88b50c8e239c1c780250032007c1c3802305ca0b8c041887f08ae07d452a85a71122236420687dd11b50abe47090b90cd10a7e16782d1114242e443f42518606092c128889110fe07d49e388b4839f0f0c4708335076e238c2db86a90db21b9447288bf0bea0a9c31787f10eb6073c15782bb11422064173829e839f0cd4199807d076e238c1e188e10b6e) (ReplayFast.packedGroup 6 0x3ad41db80231cf639d473c83eb01cb23f4480855311ed008e04b801f0c4a18c475a83b7003201e428f838f018615bc1a08345004605640d0819d07ce039406b813f2485068645188f7034221920cec38f018615bc1a08343023a15fc379411d920a0ffc47640e581860e341a0834507ce032c22f40e38186007c03c838f0682009400c8263006214ac28f81c30ade306c62485b107f9030e00f8079012e0e3c1a083870daa1b9c374829f08d2144c2d080c3050a0a1c6268c4506360a74055823e8187007c03c85130a56025c37486d508d20a7c28786e70dd618941c683410046115c206866f0876030c18d8c33053a04747618e0b00d604ac18180c905ad030e04b801f0dce0e3c36a838700f2144c2d086e908d20a7c1a083431d8e3afc51d8ecc810716bc00f40819216243c2a98904803f0204041801f012e16142e487028103020c00f80810e92030c46480e304c6099445382cf116d038e04080c30b0a241c00f80970ce60e341a08387139e2b5c3158fa9124a23e42338c468187007c04b867700f218a44e783bf01c9020e04b8083003e19dc378859701ca273a041c01f012e0e3c04186e30ade030c00f854f010201e404b86a9068e0d1426e85091e96248449188a7116e18f416d90d881870ab4231408380f2025c1e08270803f17e40408079071e0d040128019003e020c2918517123e221448a85551896155c1684083803e020403c80830a12247c435824f1109020e00f838f068e0d041c383430a5e020c1de8ebd018614a477d80e10476372a061c38f068e00941a180c28107007c00c8025038246cc1c78341010639ec28d81588107007c8d98025071e146c00f91b3003200940e0838f0682056460d8a5f003e006401281c102b2143430980970d521564444888710b622048c0824906661fc443a832f0eb636fc40b401f80f20dec040801f124201e41df8907068a0d0c2028411246e208a00fc081033a01e41df8341004a006431485170a12007c0418301038633146008e29081a06da00fc079077e0d1c1a1801f0b3a09ba00fc0790a12025c1c3862901c602040ce83bf071e0d1c1a1801f037e06ec14585030d2e169a0dfc099015e025c1c7838d068e00941c38023068609fc28187f50b4e190c08b8704837701e41df8517037611b419885b7055e060c430401f812e0d0400f83871766322405a80ad060203f42068647202a1c0a0ddc0790a12145c31483bf0106103a0dbc1e30afe21a2071c081033a01e41df8097071e0d041a28387068606dc67580e3037624842d0869507ea10120ddc08d00f2145c1a1834118820efc00c85090106490a071c20d1f5a1c6c3ea8079077e020404b834706820d0c75f85b12412247c32a85030e06038c1458ffa836f02040ce8079077e08341a38341068a0d0c0db81bb19e616c448f851725ee140c4368291055e4abc1fc84848377083404081b7068206fc67781bb198a081c04987130f0e0d4a103c341039f04b466e41bf80f20efc04b838f071a0d041c3825f0d2a12543fa80ab193d06ee03c83bf012e0e3c1c68341070e0e5c1cc839519e6327c6778695092a02ac3fa41b780f20efc040804d1f5a00ac38987170f0e3df41ac845300d9067603c83bf041a025c1c6834106863af4678804d036e359c0ce835724e60d641ca8ed107d2435476541b786820d0c75e804d015e372c900878f0e2242ec0e7419da6e63eb2071c0790682009400c8343123e145c28486f48107098c1c68301081a164a040c083010201e41df864d0601020e040826309e2025c04189cf05064a642e284e1036e081a041c08104c6185456b8083033a13c41c78341070e012c2d08ed101c606ec0dbd0b90a5d038e443857d111902061c78025036e038c0df80810132299a0dfc0e30b0a025c33b86dd01ca273c2cb936681cb0d0419240e380f20f040db81bf013202041c7856f00f2025c00c802309ba038c06e83bf0e0603947f140e3871e15bc06585a9012e0d0c3528702810306dc08f8083033a13c403c83410032008c0258c491896359c040852f053233c403f80dd0c2e16a40718eb50d26121214cc4f101060d04025819d036e047c040852f06863af46258c4900f2025c1a380190046013401593d70e261c5c3c38f7d00da03ec06e861709de274476891f3077e114a040c34106863af403c81e1010233c4026802b1efd06fe041819d012e1aa41a0888910ee222c2fd8299009646043f987f709961f040df8f67110506fe03c838f004a006401181bf066a037214cc079071e4f2a0dbc08300f2025c1c683410032008c06f80d7077e01fc1e081b71892312c206845f0e063b1480a8e4b022e12ac7068125107106de04b838d06820d140db908b07cd073e1108e7a836f0e3c30986170add020e03c83c1036e153c0ce80970d52020c4938887037622a40e784370fe624a445482f31df2210a0e7c54f036e020c493819d110e06ec0e7886d039222a404b86a923021fbc40387c5098e066c27292a9053219542b087d70eae0a8c46582af059e188a151c4f1012e1aa419186db04b224b418f830b0b9e13ca14cc8a900f2025c1a3834512520b6c45c8f4b04e30efc37c41cf8a4601e2041c1b700f2148c0db84f100f20e3c1a08387039e020c2d0827106360efc1548c4d0acd020e04b8341068a0d0c04186db0512)) (q (ReplayFast.packedGroup 6 0x2cec9ff8b508483090c1208a748cdb2aec4b546698cce372472481471c15199e0aa8d9b02963642331c3f31619191e36286468caf2da45b386b116410b3e5068a01059e27ca326c93d2066283a16dc2db160e2bb41708af88c8f1b2c3688b348c83190450689bb048e2792320c641049609244da46419366094c4ed463d93f618f45b586cd164918f636386c50d7e2c8a31dc6d10d722ce231cc6ad0d8a2c9a16dca1713f20b6c4f842d5935a27b44fa82d513dd18c65488a93151d18be19080e28b4f169c311c9dd1d362dac3588b228b4f0b8c008411b817243fc08d45578aae43bc37d42f185e20b9c16d8b0085e32bbc16a8af0838b064c11181c485d70c8418e85a6837b4f2479f8b650d6e2c8201dcea100762a340de86bf166d0b8e31182eb15fa0b8c59242eb85e20bac578462395422b0c1738ab0865700e4942419f8cc2067c195814327460bda30ec12b1f151866023871487a31c643d38fcd0e261e5c0978151073a0f4487146158e6e1cd43968f0d240918461ef89d88c1b00cc2bf45558aaa0952302c3371479180e19392fa8c03458c75643d1a2c60f422ffcf8b1dad06b611581ac8bfb084410a8e6c8bf304cc8538f372181118695883f5084611822fbc41d0252480a2f9c78f0e2242ea235c28508d505560a881548b5f014c2d745cf825241a22dcc32d095a062a2dbc42f08623d922d7d0a121ed16a61968ff88b3f04bc7f642f984d60be22cec69b0d2212e205dc0bb017210ca2cac73b211d13ce01f80dd275213ca2c9c695096a12522c8c0e50a05163e32f90488b0b050c0a38dc31c191606097812d1d5515fe05c80268afb46c41f191648aef10749a14541844643d2277c54109dd15d621282a8866b0cd40b84567a6ba1efa2acc0b901b9155e33686fa8aab078412992770109151e099938a8a5310a484f83788a4b42dc754451b8d3a169a082c0bd020906b616081ac8a1f084c10784bc8a1b106415444f3a68a4672277c42b0551133e33280108483090456a434f869e4c22265c1391b2913266bf9129191d131602e8110897704c494041bf876614f42dc920f037d121621382d08907109c181446d875e10847d482d90a8e04fc51391c288d3189429385150ec207a2233c4210605118e2a482d888af0f6c229c3e3200d10ee19b838f162110e607e8988886f44a46e641d584fe0752208c42107620aa2207c5650efd103608b8e04880b15241c6c3af05ae0e321fec6651f6d0f9e24a9221091d0ef67c8822f217d0ede193932e8727150c796438f864e50621c6c3af241e3cac154438782621dec801436d82624cca1afc131024a32c205ec3af05ad006600c80bc86b3006451a4357803244021a9c01914510d1e00c89e6868b00645184343803227121a0c01920dd0cd600c90d083ab00640ea40f7803203da0e6c0190399039e00c80e686670064798432f80320d7a192c01922750c7e00c916a86370064241411180320442188c0190b3d0c2e00c8a9c860700647e24301803244e2179c0191f290b9600c91ee85b300648e742d7803245d2169c0191e4906c600c81b085a3006479942af8032163a155c0190b290aa600c8392854f006478140278032009a151c129009106fe00c85b90a7a3cc40df89d70bb613dc90c84c4853f14e42ad429d842e199422142999e1a43da138c4291ec90826531820884df1714876425f8a8626e2103c1331c6d07768b08a2e83af10848e041c3805634e20e0c133212506fe00c853d0766285487d41798cda43ba0bac543041505ce0b9817d02f205d44a041bb8862461a0dbc61720850686967927106f209dc2858f4306d9067609f91bf084e045e00c80b90072045c700817120c24342001c05307321cbc001913e82b3190c7f58170823b00648be91391e99039600c81d703ba009a071c01920ce2b8c35140d187622632061c33d08361e2203cc12100f1025e20c8e3e810700641d1842d1451020600c83a309620e4c8048fa9186101e687593d480b301640ef402593d61c0a011c48b20cd007e83583a31319006603c83c1018600642f98079003e147c1c68341068a02041f38023004a0efc3c04023803201e400f80230a3e020c1c78341070e17f43318917123a144c2d089150afa3a62041c0190be601e400f851f012e0e341a083450dbe1b5404083e70f0200942fe86011149020600c80811236180c4794081803217fc04140258032246c30288ac8047025c00f80810dbe008c0618079071e0d0401280190be6038a040c079077e0202041c5fd11d9020601180c3003e01e41c78341053e009630e8eca8047030c041838f0ade0d041a18ebd08ca00641a283f507d624042fe88f6803301e41df80250186007c03c8097071e0d0428f85250c6215bc0ac80e30032008c0ce8ecb01ca030c040840707fe191c0688591023906761c7801f00f21494061851f0ade0d041a1819d07d63af404084a51c89067604b801f0c62189403c851f02b2038c00c8eb50c72144c29280c30d5223f448088f511ee23e424e85530976199c264877d10090066012834100320d0c1318c3f2642311460d83eb0341038e0ac801f0c4a025c1c6834121aa0edc75a80e31899056600f8625012e0d141a183f50dca11a2012c01f0a5601e2011c0c3003e189403c8097071e0d0401280190686147c318856f0386) (ReplayFast.packedGroup 6 0x45ec1f78505006216b4117839f075214e42c487e10e5246140a18fc10c9217c413a900a871705441c5436586ca02d21c5c1471a5d0d9633183652566345a1b2c37b06ca171c8bd838b074211d6967927113c64fc43c7438b86ca0dec89485c722f60e2c9b084750b661fc223ac691093e35bc92887270eaa1f1a1c5c5c722f60e241c584750b661fc42e3917b096e19dc137845f023e35940a89251094a1c947e6818b0646094c381852114fd11d6348822f0b8e0e7c2bc8475093e35bc6ba84a50d120ee4551449f845e3c4439387230eaa1e2c8968eae88eb0e2c2e384b70cee127c10684751ade054494983271aa911d67888b5d0e4a0c8c3d986ff0d0e35940a884a508e91e3e27c874b8a860b4487890fa86cb1b84117839f06f60e8493887f726c213c43a5878f1b0e16cc3f78d7f24a245cc1b247ef873e08bc1d485390b121f843ab912d09791e3e29d82130b6216243f087571f6a35aa3a5c22f073e353c29d85b10b121f843ab90511a891b86117837b0af24acc3a583a309624d843708d87065a12bc58887d915b91d2e3708d710fde35fa370cd61077a354a348cd490fde3532338c4270dc119b62588a328cc7103c3318d9f1c8e0dd489a84e71cb638b403180b31991198e2078d3c8b17358c7bd874a881f1fe42c580b3007204fc95993b9081e198c6cd440f86de0e844f185c7081e474434892148cc746fc11083a101660dbc117813f26c21e3c0ce80490cc619c472f8e67248219b2338c22f0a7616c403186708cc733443318cca8f1f0dbc1d093610e2312c48358343146519c66608e2f1c6a011c9b4458b8ff2162c6ce80b31932013438883a30ce11c466d092bf0f1e46fc38890bb13a519c65e58bcd084204fc3da906a8b1719c4059858b027e4acc4018cc704b63f4c71548038fde39222c5d17b006212c41d180b32566162a338c3b5077e0dd40598039050e162c72487ef1c89162e2108fa90ce2391421080531326162c3848ccd21763fdc71847f9a56634e23fbc37506f2068493884b10a0a45c23f8cd831aea1fbe8508f908b1716c429d822f00a6162c7c841d987d6128c0ec43299ad60ca46a946638946198a3f5d00724291f9e83583db01010ea61d484210551188621083a305a1090612086208fbb050c9c647d9a67e09fc75b47cf8286051c6e18df68f970d8c70647c79aaa08bc89647c58ee206da3e1c61706a51ef60b382371f8d1eee02090de8c43188454d424d841a0934702811f211d1ede21682a88c43457c55845bfa46a3c6a1d5c4fb0756432478483f6875f0ebc2df461f824227fa18bd0b1030d036e0f190bb01b601c20e2c223208a3d1c88281c513920c5c852458d8c3e18842c6457b8f2e106c2bd916886bf0d7c6708cc9024632da1afc78306be330a3dac3db07c60d4a207c13f081e46fa2dfc6950b7e1682088c03f1e8e0714139811084e313bc1c9827105a11e6e0c98223208a0b4410482c922051e560a3914722dd13fe17484ed07ca13fc8de4783826204ac024472d85ae46f2373d0750e5a4c7c8db464f82aa1b9a16ec64f0f050b5616e856505a91e262f290c2899f197426741c1843e070226cc36b1512135496184d90d4a02f40db47838ca20aa23bfc5b1152a08bc3eb875720a10d8e1d4915b06c51dee09884a10ef50ef62d883bc8efb0c3c18992b4823310b408c477b82a22264928477187520b5a3b7cf9b070607023b5c3c908b51d9610c804f01211d8e7eb84bd043235523b0d125035e0362331c663224d013e38d804f0e251d6e10a906501251d6679c871e8e93197432f8dba8e7743bc2b74373806a0dca176c22f0b62085439087271ef61d5490482ed04b11cce2a48b0f1f951cbe01790ac836706cc0998a6a878f0f1c8824715a34a024a370c13b0dc11c1e1b586a52585013e3aa87df1e1a013a382c23b26821efa37ac121267a37e2379cd39267a38da376c2130432351a19ac3351b851b9e64c814b192d02860aa80a08dcb12943714335884e00fc09d8e0106691b8e1ce841f02461b8a1b9c1ed06e51b8e30a931a8dc32a2c700906302e11b7e1ca8794850f0a24143806705e51b7616093008c330e740158618881b04e487f840c838304cc93381c08dab054497e46d1864e3d4221ec41b093a199421e46cd8596046a365c41b0b3d1b0e32a92f081b703ec06d41d38a5a074c29b46bf8056493235cc7b71d591ade2528b4489ff400427f46ab828e4c6a1a3c3e307b60d1a352c36b09f60eac87284d88d3b142c1b9430da00e4442027c2190b6214ec117839f137e1a2c7938e711f22461494485890392498c027830d0f9516560268131064e165485d442988524134592469ba3321a7c32582a88d2f0cdc1c78b208d27050c6e186688d230d044f4421b84363ce44e0466da44e198e3db91f885f70bec33641bda79206f433186cf0d7a2dca331c1bd27922ccc35a8b2e8c772c545a886b716a9146e2a182230ae50f1e7a383c7223d08f61d9823d0a35057e1b3815e887f0e2421f458f842e163a294c42b0a51020621080808b03160497746398752198a315c6c50c7510a63638638836f18ac0db420987220822161c2ad058502fe21480be801b0224006463f807e18fa2e6c2150b990c26107830886cb16cc1b2459b8716166a337c5dd07f102fe05f91548bb7176c2f2867e8487))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c644425b82ee020c1f6839f099231246b38c4b1cf61c7c389825b1e1a3c2c7658f911f0e1f2c75e44c98dda1dfc6a9840f8b6208bc1cf928f0e361c4c3ef8f0d0b1a17447c8804f09e249c461e43ed9912335401783ec8107139c04e8083006a01041ba87e325660d2c26381b507ba26fc6318e8518ca427c9ca802f012a1c4c2f08f0d24a23b82041c4e70dfa12ac0bb840f045e02745a38229097a0c9c3bd926b09920de426a827707ba0f941bb91a30106385c70e8bf906d513261178f9116ba1c842d99075251e132414d8d86881f0de426a827707ba0f941e984c706ee0e7c29d877f0bae26fc5a38d27176207bc34787cd105e355219ac3a30f6d096e38c8fcd0e261e5c09784ab02a218048bb41599b86457405c813b05921f9c0ac424d87461f0a113c19322ba04ec9bc833482ef09342bc809d078e05dc113840e849b05dc11390b50e423dec349809d0cc6392c54a8e36844f1c4401e92bb09ce42d43908f7b013a1a4c0bb866304b638c454a8e2682ef0e7c07e824d0eea42d43928fcd0e9e05dc89882270e5203f486784bb0ec905de85a87251f9a03f40bb824d0d261b3473b84bb1cd51d3e85a87270eaa1dd412687950e9e1e5485a87270eaa08bc3ba824d01fa0e7c86791330e851e5607e8177049a1a4c73d86cd1cee1dfc7354775849a1a4c04e8035216a1c943b8cfcd0edb12ec6a94729865604fc74987291c111d961958df88e9f08bc7fb86de8e8737e49ef8e0c8dbf3b149ef8e92849b093485a87231efa3fc401492ba849b139c388803d01fa1a4c366822f216a05dc39087270e461c947bd87551efa3f343f18071098e1b7c25d824d03de12f2396c3a306a51c4603486fd813a02d236fce850b62414473646cd813a10d40a6469380d202744b7469181fa12ac80940838d1e3b7462c80828d1f0e844f190ff0fd51a168c68cde843f04b410f865f1f25019e033857e8cf704943ca46599bfe0042290c3a30a4117861d182d68baf04940a38b3f26190f1e01f84e1078d0bb62d98b5c814708641cf8b8f171633741f6804f045e000404982ed01451756117853b0b6239c42ae928904b2477c7b992828ba7171c2a0c4e10a81088e2a182d70f6e088a2e8c53b1d65173e67885a78a7616c47cd8cdc81b700b406d458987461c4221fc5e10d99104e19e86de822f04e408b40a1873a02821dec3951e2d0a8625382a08377179c0dd4223844645b21c2c391087d039e2ef80e6860f0e948d0419f8262067a174c6fd0b4d030e1ca80c2854316cc99541bb8bc206ea0eec3b103b900361cf800c84370b9433d40e78bae17742ec83e505d1019e073806682e326441e780dc80c70e7c0b8821b00c60a847238e29060e39241c280b513c212e493884f9259e3e0c9f883e906f60e844f1849d0836171c38f854300661c4c90a8e370f2e0f342fc846f07ee3bdc1e986870c5a1a342ab438588263912183c063077a0a8695e81710436018c15081a101690a86150802f060e096c2e7430786f20c1c2098e54860f131c4df42a19c5a0a8495e8e30854338bc24e841b0382389a031cd3900c64af46a0406382e2086c01a8d350542018c64242a19a7e12740449129034209dc6a08d3b07a614ec19e83070709086e1508589016a0ef4714837b2496393c11785b3043638da1dece29005e0ef22c4cd390543162415080b48b9f2e0c5bf876519990a861d1837904ee44a426384d5054200bc1178043137e0244607871305ae3c340db8f11259e39522c4c6911a6a162464280631a8116265d58bad07460de413b84d50e5913d61e28b4905ca3d8433d861306910dae1b5804106960d343b88e9e882b19942e7806c858f17541634171a7d605c2207c25b1c5105c620792b31c523314017803306f608441de85c722f605c43908693230905c6714802f20ea025408f86f3084e02e46e18e010c8605c4342911c88271d0c7c843ed97162e3c3b28cf0877b300c5ff87651c950a864df8e30829f25141e0893e829b198c01a92b3029a04f4213819d21fa0e8c2588fa9101105360598039027e4ee40a6814f01fa05da0a7c0b3045e46fc106839f196633740a383272526472c2d88cf0829b053407e814f1cd5053609f8039195e051c8c287251f9a334c0a6931b01f6129492f808119b105de016804703c6442a0a7c7291bed05366698729195d0146193822f073e14ec2d88217077a096494987510e9e1d4c0a88147029e05347bd87751e1a1e643cf8561014639c49b185890cbe19643478051101620343b687c90f3a0b1c27a85d10ba60fb488b80ff082a104c150817705e91ca61938147024641548c246e1894a45422c5c42109624a3201ac58b006a139c6b1458b806a346c1cf86631a96162c3708d7702a2494425287230e4a1e2c3d9854304b63f0c6468d6d259e48541f4841908e11b8668d822f1a9615e42e3825b191a0dec9258d7d065a16cc56f87d916291a4689480b48b17352c6bc81b500c632343488d7724a2162c39046919a9635e40318c8d036a358c2d8822f17760a6c13b83791afa13541968b5d1ada1f149674521885a0b421b2ca051aed00d63318365006a02d224fc69b16a908062138335040245721d4cd7522b2360a01ac4e71a2e4b4401a427595be29841298ad2806b1b849388035259e07b41bd898f09f213c41d089e30962) (ReplayFast.packedGroup 6 0xe9405c807489af4a3c1e8806a81f303e408f86e104a2135c30083650126064c389860d1e1a01148a08ec289af0e940f6c17708960c0a07cc03f013a03e49f8811527864b3c12885d517e616340918bb081f300fc04e86e101f2180405c8b6106f617040f685350326183400c898b21320b249534075807e0c0c3b080751f49094610b8763231a01aa07cc09d045e05ac01f85d101f20e941bd85c109ae0c0c211842524221ccc2f88239243e18cc27282508dc3263c96740cd864e199409889c713aa03344e546df9bee382c8ca8e068d9b3a9c67746b98e6e16e2001ce1d00063b7204bc0970b3d1a4e255838b0d26049498687a31e1a3e2c8c88d6e8d2734ac9158d2e8c3704bc10c905d01260f442c2861b0006482c7604585825e16140018eba8d1735949158d608c37482c708461599fa463467b45ff8432175c09091fd00f217fc38945d78bae3862307ce1d231a385a300c3650432382403c8eb88baf463470945d5874a02740b5837b0b82028c2e7809d02d616340498303134a1c4c1c281510f0e13c49008e148ba30fd43d8925e8b9f051c4d2458d9a5e46346954585813a19a438a8e068abf03f40c4434f9f9219941a7855e8aff0e6430a4579938e28b44ce45558aee1e94355453183ee4c02280c0df276a4a620bfc951148e05fc4d444ff87a24a3a276c4b1084240341dd44c982a20fac52044c19d761b847034489977e2f042764483976e2ee427644719f9a495221fc3272629103e258817687db12c423643c7a31a35ca1cfc36f132e0d761d2836f06b90d8e4a9894d0802253a0d1c03d0fc6135427185c1081a165c0d141bb8b8206ea12dc04106ea096a176c6650cba19620ddc3750fc60d2c30b81ba84e30dd402080bd04b71f8c74f834a845f0e9424141bb89aa10120bbc37b1ce5022687f8e3e80c73d540494051825e0d2c1e283d322ee460c9848658809f039c1d28369249e06ec4f183dd09fd003679b928e800f014404e80070cc602340318579078e014404e80070cc6023403184e71c8e010c046809d1c9630145ff8c03009e024c11386f2800f001c0288177001a02cc95e8cc4801b001c0288177016608bc1cf808917022e146668cc50b62330c30d8a950cca1f3478687990ba213c400680490f0610742218d5906d2331a006c039027202e474b910f1e4e46f402284c12255001e028809d00c615e41e38051013a018c003804904b61074021812901261c4c0068500800f014404e8063032600fc2bf8045000e096e2738d38800f10d41cf808900863c9c390872720ea3dec3aa87df012602440999395000e175429d8792829b0534967423f885a0e8c12d90fc83ab02e4671823f0522075212dc1fb0551079620c9072839312d4802415986f64742051c37b26c1020e8d291cc80a3028c046805102ee027496081590166020c676415980a2171c05192c102ee05641d180b3171a2e441384159816633743bd8cee814702740288579078e014495e85c7013a028c01a822f0dfa00cc1bd81c902b207948bd924b1cee3ae47648211065a0bb20acc09d014600d492887210e4a41d43d9871f1cee306c73a8159054a37da0f2c09d1d763b0c73c8c451f2200bc108872120ea025409081591c1507261bd92bd0b8e08bc1d09271259e278427c89e307d2126c0f281c90962492c6218ec906c60cb470481d1013d07269f881c883cb0e7c0a892510e4a1ecc23884191d4907264f1874b1d85028e0288579013a0f1c37e8051257a12ac117809d06f6028c0e493ed1ac23c9c39287b30a86096c6b283a324960aa46b5842d03c9096e0a893248393014425592bd0dfa028c09781c904b60e8c2a182a9085a0fb43898ad1251d0fb61cf8f0d1e163e447c38e06839304bc255815124a245dc0e487251f9a458a12dce791d7643cc39740a386f608bc1d092cf13c60fa40518bb30392359492583631ad60796694832d24d507261cf81510d724942051d2cf07d2278402d83a106f600cc1178e95014601ac0a6c4791d49028e0978327042a1d6c947871b0e321d547e68554810730bc0a6405182ee020c028848900a2020c0bb80a3039202cc7fb8cec8393028c0288083011a05dc36680b319d9028e028808302ee1dfc0598cdc80a3139c041808d02ee1b340518051016633fa028c0830166020c051808d0d9a00e40bb83750fc64b0c26383d300a23382051c0b302ee12ac0518b9b173200e41ba87e309aa4b0c8de85e1097a1dec68240a381661dfc29d839f00720dd43f192c309c613541e983dd0bae2e1c5c48cb10be204e421f408382ee0274041825b006a07240518ec519e216148c287270eaa312c025837b22f63b2c117809d044e3f3c3a186f50fd9028e0e4803f013a00d4117839f0b6208644df868b03ca131c0f085d109e2028c1bd85310a66172c884900a8393027401a83ed006607246248ec51cf616140178211230a1c8483a815924f202520e4c09d039200d20f2c7db0fc21f7c83a875723ea46b404941c987da0dec34581e1137e131c376822f073e08a420785d109e20724298853303ca172c307838f066e2a7a207c22f073e1f6c3f087df20ea1d5c8fa91cd0f9e1b7a12dc08304b6359c3bf8d5284b705dc041825b099200fc255840f032608bc7e784bd251e0c9c389926b1e1a383479380450afd103e10c840e8993)) (q (ReplayFast.packedGroup 6 0x96a05bc0d5013e0274001806900ea019c18081eb017a1a041c780fd037602dc257843a816f01a405b80108377035404f809d000601a403a8067060207ac05e8681071e03f41e08239095e1a5c11081ba8473027c04e800300d201d4033830103d602f406a8681071e03f4008822109563b22110cb2512fa48d482d8b0105e20b840648a0a81ab027c04e800300d201d4033830103d602f41df8681071e03f406a9027016e06ee2da84bc81ab027c04e800300d201d4033830103d602f41df8681071e03f42328659016f2c644bd923520b62bfc16f82e1155648c203ac0750169027e00183a5013a019c1808105013e404416d838f0d0202cc1af80e7016e282c04c837515124b0c8b887bb0a3203544c282ab05d102de1d2901105b61a0401c8465077e0f0c96183e507ba02dc0dd803b0c4e0c6c1108287200106ee9e2827b037502de3408d0d0cb202dc10b903e820b0e9419b862d145a170c34a84b52416124c24a83cd253e42ca04fc0670166000c1808075071e07ac1af80e7020a282c04c8ab10b821a5c04f8cf4820b1a041c783bf020a33d204fc2450b6a027c65d4105a04e041458c4221863611fc2cc836083d704fc2c441058b6a12f43308cfe816f34341768d0280eb00e42e184b5020a04fc9dc846c80cf000c04e8075016a3f7c1bb8066810705046968a0680eb000c04e8083013a02d400183a5013a00cc11c8075066e1a5425a920b00fe0c040a08a2d092a124c1e7876080eb08e400182db071e01d45a38229044101d616d8033074a0c040a08d2d2786152403a819306ca006c05b846906f607ac9c24365941e01d40c9801b079e2824326840100fe0c2c50942db8b8612d4082423988c6000a11ac337145a1e12110c301028234b44e340e7895e12ac681408388c602d41b88067a4160e3c18081411a5a48c200cc3c31419000e04e800301fa006404180672566039c11082351dba3b841b28e1c846b000c00c8067010601ac07e821706ea08d404c87bb12cd08d6033801906ea4b0c1ee800325660e942e083c5097200e43f1809d0106039c110806b1c7e152421992110ffa0b943258651046a08e42d085070df618b49a582da86cb0e64867422180d200e414381a382723a5c04d83dd022e10c4044c5c10fc6484484f4067810601ac1938019000603f403483a5013a0224073806704a20c0c36f8419028e048c0c3857f1d75019e01c83a5017204e404d83030ec248d479090d30a62019a073c003003201a41d280e706060e7c1b78f1301320822073c06901cd0226041806b064e006400180fd00d2027409f91bf033a05ac04482210dbe051c04bc1231346407449a4089803204fc0018069073d020e00c8039000603f4034809d094a05441ce900f22921c8c392811f0f163f349dc92bf031a0c9c1c780892566020c74e81a30cf637ea044c39f1d21006638880038032000c0598083011201ac6828cf9064e085c71f8419256633f425581310cca0ff41a787a90e421de48c893d505ee050c36e8cb881130064001808301664acc30a922b19be1b5467d40838d4a493a001c09d016a000c1148b4700323f7c1bc827723d6185c1e983dd010602246bf80971dc1022603584c7074a02242558131135e1a4c0668bbf1782400479782a8811335dc6308c5f1dae01e470c91531c7d020e00c91eb04ee4ac47ef800304522d1c04184bd0ba20c9c0448ed881070544252801923d609dc95883d31fbe000c1148b4701060c9c36a86e30112384c0018b47045200648f5827725623f7c1e98083064e022436a83dd18ae0de430b8c5520020e940bb825b22a60b2c172859d0ca5022604e84c907d64164557408382a2020c91591771aa9020e6ab8e9d010639b200cc019016633bc00c80b319e2054425280190166027404486850daa1b8c676819d196502260a884a5003202cc0448cdd0daa1b8c65b80e782720e7a044c13f073d006600186fd04522d1c00c91eb1d9602742e88ec5045e05ac044401984522d1c8f580e7003201ac1938d65025a024c38d87190ef23f3476184ab0cca03340e0926d05ee10640a193aa803312940a8836509fe0064244d18d1d390d961b286d5009d039e1148b47074a0274117816b011201ac19380e7025a024c38c8fcd0b82028c0bb833709362acc35585b51c41039e1c5837b147d02262528151148612dc1c78604809f46346aa4019825a024c7a986028007006425e8489000602cc6828b99094a0544371918d1976013c67d40038912006404e80b501ce3f7c1bc84db23d617542e88d7f18de31c404480028bab3b648c68ee089130e94128801919e21b842448ec51d961746915876309fe35c2244c6e1097a08bc30780f91d95120e0a892b70e6a49b200cc3a504a2006404e80b501ce3f7c1bc827707a60f7471f8193083247ac2e8848304ae167a241c6930862122491584828ba3136c2ea85d10432085c6ab45d598c2317c6bb90ff0bfd174625281510ba2175c2ff86e31aad17460a884190862183402291410e421c9483a87b319d2120c7ed8e9c80330e9400c82518442064c7e983030272082207cc1470dc9006637e803f013a03e421a84ab0dc209442ea85d1023e064c00c898b0d164a3c38d871907a21de43d3806b07fa0c9c332841927560bda2e8c0f90dc2175421a85d08bab1a2c1bd861a8ba3) (ReplayFast.packedGroup 6 0x16e00380d51af602dc02d8d8080c701440038e9880b33b8c8c68eda80af02742138057017204ec6e180331c020e8c11c864321a60a54113911c80af109c168800280a301444d8800280a3014400191290df9014602b80030a7a0e941548419064a014402c80630d9a3592031c003064a14f41d282a90832015c0288059026212ac21785bd00c602e40198327042a491c04983d30e261c643c38fcd0f4e063c22080fb0806195406e92290ae615bc8c58ebb05021cc496740638006359402cc131229201640318c8880b30544255917707a201648db87350002458c937406389560e94345805b86e2120a028c057000614f41d282a9084e0c940288ec31ac604b48a48cec80a3000c192853d074a0aa420c842f084e015c7618003094a0544028812d00b21cd47ff4059873a16f47868797014a11cc1158687060d014600185bd00a24b3c1b885ed07ee04dc193862d1489015e00189b100064af437e8003064a01ac02b922b1d220e94967837107d23a546a940578dfa000c192806b000614f41d282a9084e47ac24440519aee463c6b64003800e000c0288063012e03cc02d805700b212ac0428e230abe342a042c1310956001c10b8555197a12ec0728e0e80b30e8c0038c6718d20b5c12d8ec680af0c9c003805701aa021406b855500b2387a079c0071d56380c25580b30abe339a04bc051007204e404d823f00a200e409c809b00b6025c19380630006001c04e80d501ae045c20c80f31a16016477540f3800e1b541fe8d070f561cfc25d40e5869e1cda06bc0071a020164771409780a2000c003805b19ce3a6404b806b085a0cd409c90fd03f6381204bc0071d3230d461b9149023e02e4887825a80c7014402d8063007204fc9dc87e680f304fc3f3406380c6016c0288003000e02740b5806700f20c9c09f808501fa016404b8e1e810b001c65e80f91a0d01e6003800300c6019c02d8ce71c0601ac252841f06aa3a64a098ea280c70144031813d276e1f9a031c051013a067202dc0b300a3027402880b480b303f42528151201e45140c640518006001c028805900b6095c03180791dce388c25581470dce1cdc3554079800e000c028805900b6095c0318327028234b404e80930e323f3404284ab1c3601e40a38579030e08a407d8372810b001c3558e1b135e131c1bc8e0e80c73aac701841d0b3e088474c405b800e36146bd8d311aba12ac2aa405980a2000c0038059074600cc7ef806304ae0214768812d064e0e8c00380930e361d5406b80e502f61c541bd8ebf22f6016c2d68f8e81cb04b404987191f9a1c6c3d683270746001c355818b0286028c1dd8e250d0e1b4a06bc0930e323f34003818724aa051c0518e24810b001c70184bd028e04848fe87191f9a028c1c790290021018e01984b10746001c6c28d311aba0c9c10b8063010a12bc0518d88810b1aac39a8f0d27aa35cc1b8927100b617b4288808480c7048c0a38bc5096210841d180fb030e1cdc39a8f7b1e1a4f543f38d730552032c2f6853922ae16b47c6405980a2000c00380671fbe016412b8e99025a024c38c8fcd1ffe12947664059800e34c46ae80f91b01015e00384bd1c4603e477540518006001c02c8063074610b406b80330172039412b858100a23b9c63d8c79097a12ac94783270e361c643bc8fcd033e3ffc7788143096a4ad424882c119c60b2c17b82f50caa09ac06e83c900ae18340c981f703323a3417181b70fd218b40f44051800e039412b8033085a0e8c049871b0e321f543bc8fcd0f4e014419380f30286058c0ae818b0e2a126c2558edb1f52319c3fd40f3817200cc21683a3000e4ad47d582650582163c17b82f50cca09ac77480dd059612d424883c900ae18340cc91bd1d8d01461d180071d5612ac74c837906ee014419a84c70b5a0a7a072cd851af635742558665042e04c407281030889039609883270f521eac3bc873f05ee1f7493640d780c6027409d823480c7000c003806301ae095c2c080e501e63b9c27f8eea81e7001c06a80930e323f343d38fff02a23b8c98483d304ee3b32072c00709ae3aaa06bcd8501ca35ea031c059013a00cc05c813b1b8626f433880d70c8603cc88d81b104020ed404240598006001c07d8059086a12ac08080631b0a12f49ca8257245a4a3a031c0b9095610d407d818504ae160494780630e32050c7e68faf031e032c19382771d3106162558d5d026210fc081c3d304ee35a2080c003000e04040728d84820312ac21a8003000e095c94784ff0e3201ac7e683270b02063a072cd5d0daa360202cc0fb0006001c04e803301720404081823918ce35ec63481851d56160419380930e323f340c7818701aa050c0ea92b505920a5c0cb81cd01ca016211cc13b137a08d608a87e684430f4c13b40799af6061470d80791db507ae0f58125025e34c20f5d39d1af506ee0038ecd24563afa0c2cee7043235ea06ac4a509563b8a05bc007078e360203ac0fb030a05fa033c14702a2387a001c09d0006019c03a8105066e12d434a85c30b2e1df47f1833104fe0ab415c86f9016e02f419d40b7a07a13cc04fcb4704520bea03ac22f0469019e04f80fd00d2000c04e8075071e019c18081eb017a1a0406a80b7037612bc592897d044212f432e8dfd028e291c7ba880083770e3c07e8069002208842558c6b18da))) (q (q (ReplayFast.packedGroup 6 0xc9c06a87d303c21ddc17c8fdc81ab16c454a8327260d02ee27580b7807e044402e81c4814b16f402540a3825e0a8a050c1e3000902763408337071e004432e85b51be22c9204cc3370d02284204bc3270cca0bda032c41b248d018e30981ae80b304d431d86bb0d662c5a029c0510a8a1842027c3a508ce33b2023c5dd2195001e1b7806509f617045ad8f1d0a59000e00192bd008d000e003800300a63932023c0070006014c6098c15009e397404e8e4d06ea016466780971a864b0c544861709aa096c02385e11cae3984206849d083605541aa404780a6000c00380971a8639347328059199e0dd40278e4125860f4c0238c13182a39741b580631cc21c847e4843c812f000c029800700b2333c0238e4d09ce38cc732821d0e263c3404b80631cad025e003800300a6304c7268c1504b6016466784e71c66399410e87130f0e4afc2f08e6080c7304c60a825b0bca17642f3837506d61a3c0508e6080b3001c001805300b2000c00380531cca39342738e33009e084c13b83d306f2131c72e802f24b21c6c3ea90cd1cd20a6c73085f91c8101660598d4280a7016402992c100c5014e02c83a50006025c2a484e70132011c0298e551c6217042a690ba80a7018c02c8e3f0a92025c04e8053007a0a1c1d280a306ea170490e87e32586483c07084e307964312051c06300b238fc2a48097013a014c01e8287009e000c7288c0906ea170490e87e32586138c8a983d3071a01247298e390c3a1e8c21e409980b238fc2a48097013a014c031803d050e0e94027800319922e146668cc706ea170490e87e32586138c8a983cb071a01240b5909f07ea332c1728cc307d6055c3328a52812f0164042c54900ce38fa031c6fd00a7016401b92bb0166013c02c827706f238fc8f584190a920f4c1d28003013a018c0428053008617040bb920f0936491c08f8129009204548a94053800601641bc8e3f04ee0f2c8f58037074a02745d68bab1a8234ec19e80530b8214a40449153256205ac69f82e500920fac0ab919f14a615445284085981a302c69e8e5b1c5a39448e6852922a6014c3898e5905320122031c4e700b3000c02c8cc50a920e942e080630606094471481e3005a019c3ff8e4480cf17041d284fb06de0d842d08f09090d018e37e8059800647ac722806900b234e402185c1009e391c2a483a506fe081c0494057874a0942027c04f00c6162c03180070006015c027809d1cc20674a0980490b5e395a031c0070006015c726405b827e00e41f680b32771015e23192b300b601a40278003013a392409f819d073e015c024405b809e000c04e813f033a02cc0248ccb0b5e0e7c663405981663312027c6fd000e000c0278fdf1c99013e02786fc80af16bc722404f9fbe013a028c4270551013e001809d045e01241d2805102b2103c8f5849b009d014611783a5000602742e0840f23d6028c0bb816b1c9639243348e451c9e152418183eb0b6a0d04225846114a1013e724866914da3912001c003257a013c028805700b602140038cf31d8e03f4255818880af02cc02b804f00a2000c00385c706f6492c8bd81eb00b2383c7638ed5028e1b9c35c405b8006188402bc04f00a2001c0338e0f1d9a1b9474c404f800616f4027839300b5013e001806304f2015c027853d074a16f4907809d00b600e415480bd05fa0dbc5af8f6480c7015c001804f074a16f429e809d00c6016c01c82a9017a0bf45af83930a7a0e942de920f1ec901fe1d2830280c7015c00183a50b7a14f418d84fb0b41015e001805b2582000c1d2853d00b60aa401c804f0b7a014404e807f24c2015c03180971e51018e04e8003009e016c01c807f00c609e402b83a50a7a0aa42de80510a46142428f85a10c9610cc1e583cd132a1f944c8901d044a44bc08f809900d60c9c58e824f155e2ab41ff8ab0813312948a49151231a32d202bc287074a14f415485bd241e43c42b7826f00ad025e2b780990c8a10cc05d83cb0a0101fea0880638006016c2de83930006016c01c809d00a2013c0318097014a15b404d811f074a14f415484b90de216f490782870dd2485c36c8557079a0f2c1df80e100fe03ec26040a58b7a475204bc003074a14f4154836f07560f34864407f813a01440b5866914960d8c2048a4880c70e9429e82a9007216f4907813f0682108c21293b914c9016e04e80b5009f02cc02d804f0006014404e806306f634b40a08105071e281a02dc0032252000c027809d00a205ac696814100fe00cc2de853d02ee0dec8f5805b1e5215bc37486730a6e42e403e875e80b701440a08d2d013a05ac00184e10b9e01442c68e09279a016a03fc4b904f201fc19b8074809f000c29e82d9074a07b404e805102d60e9404b80a306f60cdc1c780a5028e013c4d140a580a21634503812d00d646346fd404f82460484027806a812f02740b5837126ca0cdc1c78a07148a05441c5812d00d502160038e0e80eb05cc49a80751345018e1d284b502b202d202dc0510d1613fc2c240578cf2483c1548287241a0e12028c0031362014495e800280a30144001805700b6148400380591d8e3b3430c8cf280b7000c310800700a2015c001848507423afc766919319e501660038d6880af014402b805b07420e8c0dd800700b1016e001852100ae0144003806300b63b1c766821509fd) (ReplayFast.packedGroup 6 0x78c10781a90e8a19ac3bb875305ee06b412a403d800600f406b819b04260674070802d03c6035409581ef0fa23df433581a9001649ea095c4c715120b2a070c0b3038a0dcc01e80d7042616c4001853b06fe3e6413785e104b60a1a06bc0e1007a000c1b882cb042e04c406b40e181c2139c1b140e1800600f42d884350a76153c0988665064e085c7cc80d7039a0a6c3408146807b00f41a782a3036206340018a950fa61e9c74b83d307ba0f9421e9007066a09e2037c21301c100f62d88003007a01bc10982a30cca012420e812b069e0dd4221406f87320dc41b1812b083a0dd414e403d89ce0d3a001c003016600f40378ff706c101be0468663007a000c0598ff70b6203f40ce92b300de07b41d0936103ee12bc1968987246a3c6ca0b403d800607ac27381d4800702cc0468663000600f49598286807b16c40f18213033600f49598299065a1c3201ec5b1096e172c959819d00de2d149b084a509a1000e0468663033600dc0ea803d06ea1f8c2d8821303c6131c00182f10b9606845404003865a000c98741a180d21f8c28e80f308710386070872a833b06741b78375048601be1b8808d03c601ba0cec37b06ea0a1a037c035069e0b2c10985b100de02cc143406f805a0134193901900dd00d601a84e705d9033698687a5204500d6176819d060e44a417483752146131c0d0848904ee4ac41e982e3019a0cec01a841b071a0fac1ca833d046a084c2d884e9034a23ec2e582f8833b122417180cd067606841c683eb046a01342f991f2819b122417181a1071a08d40668307009a1492066c2ed09220fec71f92bd05d2505424d8375046a067417a90a308be454c1098393045205040664491a5660bb2244c2ed0746067417a82d785ae096a243c40f0169120e1099316834302d4176819d05ea0dac0d043af89ee0eba23fc65501f111ce25785b50b51000e0018748886f000c21b446d8006132a1b6c00306d911a6001938e88cf000c5f0446380062f8a230c00317ad117e0018d1088b7000c6534455800632a221dc0031bb1108e0018d928463000c11844098006374a200c0031b950ff60018da287f7000c68d43ed80062f721e8c00317a90f1e0018dd4877b000c6e043b58006363a1d9c0031b210eae0018d94873b000c64b4399800636321c9c0031a290e360018d188717000c6504389800637421c2c00319450dfe0018c9c86e7000c5be4371800636aa1b2c003179d0d8e0018da886c3000c64d435f80062f421adc00319310d4e0018da6869f000c6cd433b80063482183c00319010be60018d2285eb000c5d242f180063772176c0031a2d0ba60018d1e85c7000c68e42e18006378216fc0031b490b6e0018dda8597000c6dc42a38006366214fc0031b3d0a660018dce852f000c6e642878006327a13cc0031b4109be0018ca484d7000c6e442518006375a127c0031bbd09160018de28487000c6e2423f8006367211cc0031bc908d60018d128443000c6da421d800636ca100c0031b2d07de0018db683db000c6d641eb800636ba0f4c003195507560018dc6839b000c6d841c580062dea0ddc00317bd06de0018be68363000c5e641af80062f620cfc00317b506760018ba2832f000c5f2418d80062f2a0c2d3db0e5d02fe14a83b1017e0d4a0b1c2170262025c3bc87770f521f4c8554103a3721c647e68102816f138405b4045847615241ca83eb093a0ecc20d87870f2e0ef423781430d0e02b42d5804506b505661fd87b107ea4ac414085dd0c6e090a0abc69b16c5045e08b843500d202ec35b4117800645ec7ef8dc881f3086408b40bb800600dc2d685b122f6055c1e285ed01660e240ac845f08ba02ec6d18ddf1ba6347c25e812d2562129407c40bb800616cc33b80ba82b300dc00185ad02ae0f141c485ed22f616c42d98159030a06240b192b104ee116c33b8dce8313000c8948d9a830b000c8948dc882c716b42f6816b07d6058a0b5c003225237120b1c4a51fbe04ec0b58667149d05660018fdf1b95055e00185b10b6612dc6f38003096e02ee8948dce806f02ec01b81590162000c0ab84e71b8d055e05980b1000636bc68d871f0e361f540f784c706f2371a01bc003017600dc6e380b1017500de001803701624aec6ec40bb99da02ec2d892bd19fd02ee00180bb02ae323205dc0bb19fe05640b18cd7239a1c6c3ea81ef098e4434676416389ce33b20aec297098a28ba087c5cb0c6a14da05dc15902ba000c65183a717262e542a182a90176335c0578c8d1992058c38d87190eaa1de47e682590456043c2e38ce126fe05ec65b93d919fa0a6c676417b885e10c47b292e50caa19cc17b90ff05823fca0b1ccc926fe1cba087c0031992328c0578c8d074e150c154833726fe171c5068141021a043c056801d02e902ee0018b93172a328c05d8cec82bb33841938cc882b3000c0ac80b10166346c10a8dba82b30564646821519c105660018157815e328a0a8c151055105563648b4a813b10d400884ad013905461828135091d051e04c8337156d04f62f3842b026a115424741358856192415441298b664c1208bc0931e0e482208ad1b91ea616e2088ca951f2e0ff2084d3091f2e2a52081c4ab204104062788dbc81f7085492d40f987d6287a079cf210211039607e807281c3078c0168f7d0cd6466a06bca950cca)) (q (ReplayFast.packedGroup 6 0x25a43b5418580621c0a0bdd3751ff902761228185013a3b7c0bd8eed0332360c0158ffd0e2e3df478c8e62833302bc12241858162342204ec09d1dca504c767417b848a02bc6c18e6318ea31dc0588d0901fa01cc05b8e8a813b0914030914d048a02c468480af1b06398c8dc871b1dde05ec745809d21f23b3a0bdc17b1d9e01047d9417b848a398c0578d8301623424263815981fa25b204ec7d51dda2a5404e4107820e00f422a415385520bf4215909e824f0e9c1c8859b026a1262083c09b08b5003e0078000809f0cb42da84af066e2c82007c375073a02bc641800f197e013c7c48cb7097241747b885c71975013e007804f0ac632da027c39d015e320c0078cbf20ba4af465d400f89ce0e741d38caf001e32dc1ba901f053602bc24d92eb190608449569248801f0e741d381ac80030004679800f19da08bc14380af020e013c000870519e5041e0078ced050e00046798b8d037d003e143802119ba02bc644812d042a003c677800119e62e445c6841b094204ac94781c10caa198438c8cf119ea3f3419985bb263a16dc659404f80021704679400f800233cc0278287001e33c40578c8900420004679905d19ea03be2e1931881d31efc216848b0acd003e0008cf3050e16f419283330ace122c3df4001850e03bc66e800f006e02340998215020e33c409385ad00424a3c38c8fcd01d233bc09593d90caa000465940e9820e33c409385b319ea008466e8215001e00dc94787190f4e12ac2d684b50a4203a43618cb2824f041c6788cdd042a003c01b8133011a0a1c1d38b91171a008419385cd0eb64a3c115871b1e8e1de42a18cd50b8e049c67784ef01860cd417e865502823d949178a2a824f041c6788021001e00dc66e832702661d6c11585c7050e0e9c2a182a9042a4a3c38c87a71f9a1c6c3bc8b91171a151c2508cf5263a05ec6594107801e169c01b400f850e003c077c0af1911003e00780ef1965003e66e810719e20a1c1d38b91171a049c0078cef084203e432a87b522ad003e0838cf10a7600848fe800f0e25041e14383a705a2109c65981070041043619b8128820f048414383a7063e33bc66e879b030a3352077c287074e109c077821905a233c2077c02101de1c6c0e7809281df03bc67887d5241219540838cf527623372083c427096e414a000cc89004203bc01b812f19de03a407780371912041c010808707362e3c5c58287093612e466e810d064e085494786cb02561c4c38c83d707aa196c7e6818f24da100c0a18153000215ec675833f06de3f1c16388b303ea21f2086cc89050e0e9c5c88b8d19ba0c9c10a875b251e08ac38d85430ef205ec15440ef850e0e9c24240e9804227840688375050e33ac1d380af191203a401b80ef19de12941f59167090a32ca077c0e9006e03441ba831f050d03a601080d106ea0a1c0578c89074e2784675839717222e340008cef09de150c061c2fd14c900062558287074e2e445c683eb22ce32cc0008539055216dc2b740018836021c19e876901861c4c00091b681a33dc4048c09b01690086010837519890086068801f1996008466780e919a21a2404881d9198d034607483c301a103a603d8021199e0d6c1d385c9015e0f1464284b7033a3322068c021199e33442d9801f19961a241ad83a7093d024603d801f19960084667835b13c2171c0578c85033a332425b8cd10d12056203dc021199e007c03d8ccc803f33140108ccf06b602bc642819d199210841d3801f05a2333200fc021199e0d6c0578c85033a33245c28b8101a2007c8ab811f08fd00961d3842d02c2164a010c35b0a9208ec0108ccb0fea00942de83330f720c9411e80230acd00962a4835b0042332c16c8cc9015e321402181a101261c643d3871b0faa08ec3fa8cd1199a197485e838320f900861ad8549074e03bc00e8eff00421704175402186b602bc64280ef03263304017801d1dfe050c0cc8017004211945c28b81012201240b6841f004a333492c87130f2e17048a687bf198e1a1c1ca83eb08ed00960748281047615241d385bd06661ee431785a50c5a4474086844f089641c43468024812308bc664835b015e321402180ef0326330401780910e2600748a68045198d03be1ad84650476152410581a51dfe03bc0138041198906962a4835b0476082c05381a5059217042b341a586b6018466380af190a010c0d2822f1992330c0998093008a1c4a0d2c35b074e0c0c1ad85490476082c328905a833b33140ce807b0349067614d8cd1033a069695e8ccc80f70d6c0578c85034a01ec66441a5998a0d6c1d381a519a206b625b901e834b33141ad80af190a332c1cd8689008616c429d835b074e2e145c084e706ea33048e6871b0faa1f7c2ad8587098e13c41a4912b07be0f64844830c80f7331466585b10086106c1cd808700f613a4263910c80f70cf4663836906b601ec020834d0a0a237a0d0c11f1f62028a0cec53b06b606747d8939f023e0b047ec8cc2833b197405180f882b30d6c1d383c5199e16cc3548b851702119425c8157198e1e3c1d6415788ca0d441f5815902ad051e1d3869a82574a3c79b900281c30e9c1d1849d095609e206bc0371a010356057809b8166026c960828681374b042a182250072026c08f832b069e0b2c19385c7058a3c8c2b9825f06e2131c32a8191005a) (ReplayFast.packedGroup 6 0x87c1654057854e0c2c22e403d800e075201cc7191f9a1c4c3cb84a526164d6c14c9365052d001e04980350166001c20084e7043a118c233825b012600d41fe8001009e136405e8409232a093a003c057069e015c01e8093006a084c04b819b007202cc066800106de4324789800703c603dc263804707ee4c5c0a840cd8166000412185950595015e01e8093006a025c01083e507ba00e43f18375033610d41d280b30b825054000801f00ae06340f1825b09b240040a9859d047e09e495885a107d6142c53e40578166000407e9415093617040cd8375003e0e9401c87e309aa131c01083e507ba0f4c21a821303c64c5c02b80cd2772096c80081530b3a10342d0850b06da26da066c49b0272196406683b480af04c421f403d812600d401e8039086a015c273802106ea1f8c100835f04420d941ee83e51ce6135425583a50166136412d9001039e00040f6859d017a0b7432984310a1a07349d2839880af025c02b8370812f02cc027409381260d3c04983fd12de024c21a827706f20f4c26380970cba12a402190cd0fa61e9c2348444812f024c0708279093a09e420d804304ee0f4c21a8469248d024e04680b5012e04bc049840106e2417439787190f4e0dec0a8826b24ba0b2a049c27706f2055c25e84c707ba0f4c255812f04324a3c2cf871b08321f5471f81050126065c0db824c812f12ac273809682af131c1ee83d3095604bc10a89af0d96167c2338463049e10641264097825e023421a840104324a3c38d87190ef23f343d382cb24ba025c936857704d60b040a18119076501d603a817302fe06040c1894a82a30e8c0e4829882170fa41f592cf0485042604d803d0801041610c81ee8007026c16d80030875040e1bd84b70b96045a07cc7670e9a08c2049c093248e1c6c20d87d5049e07bc17040f5848e2a02073c06900f245ec121829704d60a6405d810480f300dc16d4045808a024403c803d016901e6027843b016a119c03c40e186a60a6c1a740d7825e040a04cc6cb07a60082044c21106e101ee24d80e123a1013e02780b480a70b74825404f8136011401e8001097a0ff401c840101fa12ec39b87390e823df427387e3043a131c01681e30a1e1e42022c96f006a026c00482db00020b7c25580fd008a0b7c07e82db04720ef4332832702621b4404c829705360b82022c2df013608e408f846d083a0ef43328327210500261de896f006a0a5c16f813f1876504c1f083ab078e41ac08582e080030004004802180820dd41a5400f8cbe03e2004c00107c200241e9800f020e013c06b80451922323c649802109420424643404580a601142d882190012035c29d8021001e0f4c3658f9b00d5011601083d3020e095c02240538012035c1e9800f020e342c68382190d9601ea004c00107c2002200fc283052607c429a4009800200240078107009e505425c801f172e005a00fc00f00020084a0a84b9003e0f4c0448009020e013c3658b93002d00260008021074a0f4c00f8089001e09bc3658385038a0dcc02980088113041c106821908b63eec1088cda808b003c0838d050d9633fa012c5b525fd007e0278107000200d45bc801f192a005e27383a71c7e08ec1e587fd0ad2005c044401f809e041c64881f5191a003c647803507a627343d1804506ba322a007c04f001e007c0f48c8c803f013c00781f7003e1994643401f809e003c00f8025064e321a012c01f02a212d4255800f01ea013c01a81f7004a282c51286ef01de055c511402582a2007c2558435009e003c01a81f70282009407381578b62324a0a8c01f0956003c07a8435009e07dc0838c95065a16d432e80990282039e027800f006a07dc00f939f190e0b040b1405f8326017c0f3823303bd003e0fb821902ae0e8c0e4804f016a0694007801f0b8200c42d681f70746417406b84b1084210440a8820f0a72039c38d87190faa1d547e6855d0caa455c5198f6b023e018423940e7820e024c08f8588801f06940fb801f01ce085c3eb871d23fa4b7c0074217874606940188421096217040a884111742343c0fb92090caa455c1e4845281cf007c2e085ad03ee039c06b876f002106960fb801f22f6069406b928f0e361f541128d0f03de131c8868000834b0e8c1e28217003e07dc2da832d034908960fb905d003d085e1ac8ba1173e096c000420f85020a34148834507cd07de000810717362e641d182d683eb0f840004009873a09bc02780350042187c0049413071507a6959800083af198410a81d683b30cdc0a08a0a81eb013c01a80f5003d075e256800d825e003422041cf85ca3cd20d8c36f075a13e491c85c7242a0f341fb81ad0a0e18b42ab41ad85fe1cea0b4c3a70551055e1ba8000820f4af400041058d12055a07ac04f023e04947d88c82809f00040578107038a0dcc138804f015e0e1407a809b08b60084137864f25fa0dfa07ac0af009e0e1404d845b0042041c1bf8217064e199401c8139060202e41378f511faa0e1a027c0af020e06b41df83c1009e08bc0d881d70f0a1a5408280f502d20c7438085130b4506c60578107035a0efc117826f073a0084a08838b02160dfa027c0af035a0f041df80210136116c02781e8835b02bc01081070136116c9b281e90b6a0cb473981a5866e409a0d0c5210091067621083a31f5241ac1e48c308333)))) (q (q (q (ReplayFast.packedGroup 6 0x14c2558007000201940f1802d001a0dd425c83a91ee2505428c851d0d3618c2002c003004a014c003800100ca003488684df06ea131c354829b002e0eb401083d3095603f40f1802d204a49f438587090e1e1ce43a087870f4212ec20b87f3000a06ac109800b1afe3ef46b84017800e00040f180a3000644342858375000e014c00080fd001a137c26a80410042256479087bb0a064ee400b40a380064434285850706ea139c00385cb003e0a6c1d3901f0d52014c00080fd03c6138c26a923927e2010401083dd04b60cbc2408f43039e401c16e8fc712be25840b4895703e617d432589550612258a032c025001a443426f84e700a6001c0008d4f01fa01946a8829b1a9a1b446a240658006009402984e7001a12ac003800101fa443426f8d4f086a138c1ba83a70d520cb42da865d043601941e184f480cb001c4cd85bf1661009600684e706ea01940128f891a9500960018065001a0dd402980070002443426381e30146084c01092b301fa03bc0128d7d0b960a6c6bb91951ada2a1c1d692391af6142c7a180e681df00b43a887530e824c42051c065001a443426f83751f1235e2032c00d221a137c2738053000e0004263802b00ca4acc0da8e8503c603f405180af81f612f2051c71b26261c5a032c00306ea139c003806524d200047fe87171efa00ac8868053098e4acc0ac8f191cfd01960038001221a131c01c84e700a64acc0ac8e8680a70dd40018065000e000402980af1756443427384d509c617049348d351a76013485d87090f0e4afc2028d3e80cb000c05780070002014c6a1910d098e139c26f8d3500de3502029c053221a137c2738e3100ca3da472a406580a6010c0018375074e44341d68505078a126c91c84df1822303c27184d500424acc1b583d30792396c72f868f01460192029c003008600ac88684c71ffa00e438d87170e8e3df4273837500a6304c60a8e3303c606a484881911cae01041d6923906d60cba029c00306ea139c7fe87130f0e01a493485c1003e014c5fd8e2b257e03bc717405380060dd427380690b82007c934910d09aa3ff438b8f7d0e361d1c021802b098e0e9c0f181a921220644603823b00a60082077c35904b5039e2d8895c81c3000c1d380e080a70f741f280532379038609e91bc819b0a54147816c817b250c4a28553129102ee9eb802f805e1c6205ac623016a1b0435a86cf167102d605a86bd0d922dda05acb350d5e2cda059c0431a7102c63c0900a813712bc9f3409787361a242539334812b1a9c3248574812718f432380930d921b0459740938c8e2cc43678b70812310a432b408fa1ce4a9c08d85d9239102260018281051a056c5174079805602548dc8206809f127420d804e80ef392c7658ebd2312359a02dc133009f00ac53d404581de000a01ec3f9132100d600183c308f61efa017c0fd08e1003e001842d02d205841d891af0932049c25a917d207100360578002801317043828002800f02c4001c003000e06240048003001a4af4007832504d5003e00780090006003495e809b03aa121c135400f8012000c003837b257a026c01a826b0766054420e81d7059500262328003257a002404d8035005e0d3c00783b30cd20a9437387ae801f000c95e802f013600d4003800d08ca0d3c1e8812f02ee003c25c83a50a7a171c90782a9085e10c40d38f65041a16ec32a812a805f003c00192bd03a9003e0018007001a0dec95e8009013600d49b2822f069e0a641d982a5275a4c2a006c00706f6000c2e392bd013600d423083d1001e09ac1a783a322f645c40ea849b0a8615042f082a90112030c20c800c801f000c95e8007086e0dec03485c700120d441a7800f00f2040c08b83b901cd003e00192bd069e129404d8035000e042c0048437072e0cf4043841b025e003c1b8872f0e361c4c3aa8797258e15ec2378583225a0b2a007c5d30005003632a800c80130024001800f0a7a019c883400f8006003c017838902d6013a017c0030136278401780b524e213e4001836f24964b3c9f880330742278c2e385431d4a0f3477b869d035900be007800309720534022400f80120e84001809b0b8e27841b784b108ea02d2004c243257a000a003c0910007002495980030012001c0dd819f0876003c128802f00f20e9401e838909ce096c14f81eb239a1c4c3cb82a5060610c4211403d800e00bc00091eb00f100e610c8076805f01a44b78002801f00241ba8003001e00040158007053e03f4022819f03760024020834b24160f741f282f105a6108c090808f08e21c62007c007053e000c21d819f037606bc1f6800900d20ddc13b8079006e482c1ee83e505e20b4c25785b5065a108c10c91fd02421c6c38c87551f9a097412c818b24aa071c0a2814901fe03e2001c007001e00d40dd819f0012000c1388035000e003c001819f001201040d18007006a003c14f8009000602cc0008251094a108c0a5841f06aa1c1c1c4400fa566002601e800f006a042409f80b3069e0024000805b045e0e7c13583b30cd2090c2529224801f100401e8007011a02d4230834f005e00e414b81030532089c16586f5001d00e61a7837b045e103c1d9826b23fa042c01c402f869e0dec1b891cd0e323f340178297045e103c9b283b304d64c2c14c402f86e200bc1a7837b00d2040c05d853b0532) (ReplayFast.packedGroup 6 0xdc95580c5019e002c01381270986066a01bc165084212c40c4906b07c60f6c0408035006e018a040c265200d018e258800512ee24ec4b881831a71011683583db07c612c451984210312059400f80ef03160464891834321aa1b5c36d8117200d00d601a8421096205940c4804500c601741408289051a0a441f983f101e2055c0ce813d062250140fe872d0102009c33a80d322ad011601a8421096206240b280ef008a03048ab866d01a6115c01682f281831084258818b023211f2022c035084212c40c580c1008a0b0400f899101a2116408c834321aa1b5c08b87e68233059421084b10316192403f86770609045e1318bab17622e9c5e18bc5024616c416740d1896226440b28421031619240c4854908ae0614182406380c600d416080d100bf017c9e28f1f22ad017e3108421096206240ca836f0a2600947b59157070206340b6811700be08a2068c03500c6011406884210962062400f85cb032a1c041b7848d0d3200940a840d18c421084258818903320fe4005816106de45ec57580312351018e0608035084212c40c48165008a09ec31085e108ae455c04f819900c619f41fc860906de2b0204fc165084212c40c4827b08ae455c31086350cea1cb41f7809f007e09cc0b840c1806a12c404c80c30dee125c06040c3808203b407740c1806a05942a486210962030c04c8005008a0b0413d82b1057e1f9c06080cb018e455c32a80d1004e03a601680a901de080c1f4820d2486131c6b48d671ac216c42b08f6d23e503460b28621096200140fe819303f209045a380d103c6351a068ca5b0816295a061c035013212c421086390dee0afc005805704ce06240b280450c42064c3f381f9168e032c8ab8d5b200e19d40318ab1156a102c5564063800a0ca2022c099006a11ac0618063008a0ad41988319062a0eea031c337096610843c082ad0586018a061c3370572076c031c3190319011601a8165066e165c2be80350c5a068c0b283370966165c022803f201612fc0ca84e506de04f483f8170808b0cdc2598597168e08a422b82fa806f0cdc259906b14660f6c37786db22f60dbc06840359a5a050401b80350c5a0cdc04c81a3096a018c07e8941095601146bd4063808a350a01ec0fd128e24dc49c85fb03c605bc950403581320504696803d006a355c69e832701fa24f201ec03d006b00dc00281411a5a34e40318d69006a01fa03ec0e900fd018e2558a0b064e354a01ec037028234b41608d571a7a35ec1938a07014606041e0807d0c8100de0a08d2d0582046401b8d571a7a03f4193803d127a281c1e08a0d0b6235e48228d4b00fa078c4da403d9a7a00dc07e8005177a2eec3168337096a068c0a7893f0b6235e42f0854301860dbc17e816700c61bac01e41a3856e1bda08cc0190223001469c40199a5a050408880050956026407e8d671aa60c9c08c8d6b03460cdc2d98018823312d44a0924b0c0e282a088c0051a7200146a984ab02221074694406980ca0462019c06903e100060198000834b17140d641a39a5a0762061c5c70185067e96a81ca811f189c047419d803e0f9a0cdc4b1033903ce13080fe817f0a2405f40d1802e13b203ec07d01e5001e00380d0827b007c09e40678722019a0cbc01f04450226144808880c711340314195802e4d820c8c01723a1063600f8fbe8317007c2474107800e041a09ac01f0269062600f8fa88303028c820417f803e3eaa082c10518b905de0028105188104966948d39024a07420b9c28d00c23dac7c2416d80424ce408b40f786de03da0b5c36f13c2042c25c83e908de1a1c2a18168828f150c0b3407380e602660038000810b15141d74053828200fc2ac402585125002002d10d09be014c0038001004a001401591b70e323f3425d84bd000e000488684c7000a009402980fd12da00ac8db87191f9a04bc91f84e7007202640a380851d1e0a6c7444147800e000488684c7000a009402980fd12da00ac8db87191f9a04bc91f925309ce3a0c14d8e808133001410c80250132014a001c1470005017e02f800282d306c4001416782d2000a074c0e9000505962088002817f02fc00140b7816e000a0aec15d0005058e9d0800282c31ef4001415f862e000a0adc15f000505660df800282af077400141538372000a0a8d0850005053677f8002829328bc0014145832a000a09fcf71000504e68d7800282570eb40014127a516000a08dd39f0005045e8b08002821748e40014109a6be000a082c3670005040e71d800281ff3f1c00140f99f4e000a07bd269000503be8e2800281cf3ec400140e18f7e000a056c813000502ae0568002815302a4001405d80ba000a053c2330005028e11d800280df08dc001406582c2000a030c167000501060b28002805b029c00140218156000a00fc3b10005005e1d380028017018400140058006009421a910d09aa0dd41d3800500160eb491c8505078a12e4020802125161f12005c003000a0194006910d09be138c0038001098e0e9c005802107ba005c6c38bc9178e054c03790011b11005e0018025086a001c005802107ba443427183a709be001410d8053000201940f1800d09ce0dd42638017003e120c5e1900702a5005e1e1910d0a3a146401880250042014c25584d501c2189c318400b8006443427183a7004a10d426f80050436)) (q (ReplayFast.packedGroup 6 0x354c9f48327096e0f0c0868d6a8043003400180990222129400280091ad203f40a5841f06aa35849bd8d6b26a24eb404b4009813200340018111000a152403f822f02ca10646948d65029612941aa80671ac1000e001822f001a001c004400380021f9c0018021013200ac002800700523b2c76685b50a76087c03540298006008404c802b000e00a40168ffd015d00b60018021000a0264003871b0e321d547e680fd23124d440a18dc31c1a381c10c8fb5045603fa014c12126e24c2a001c0210d52003400280170132001c0598e4b1f5a1c6c38987d500520124001802d1c9a14ec99486550cda392434d84a30d122444974402d801a001405980991f5a1c4c3c3854900fe059472492bf00ce3912001c787000e001472586a9013212c41e18e49257e391400180a30a9203ca001c0051c9216d43548e4d000614ec344892b25d100a60068005016602640038e4b1f5a1c6c3ea8021045e3934012d36b1c6d00860068005004202cc00080250fce3922012c099000a3eb438987871c9e4afc9bd8e448043003400080050132001c3f3802100963b4c03b84b713bd008604c802b04323eb438b8f7d004a1c647e6802d0e361d540108029043202647d687191f9a1c6c3ea80010fce001400b8057029a02ac018804503ca482202bc01b002601749da86f701b1011610c80991f5a1c647e6871b0eaa1c4c04380050456028c01885b11ab20964828838f26f63a42018ce991c1e4f64766402980021f9c0068017000e0f8c22b82a9089a111c90c9089041208a4014822b00de028c05480a7012a0574185807506460cdc15c82590b5a1be2014c017055210940068099000e02ac7d0878900ba47a413e86f700e9008600087e7001a005c0038143004200a4066803108ae470a018c2a902263e82016c0010fce001400b8099084e370c804814300524fa41a38045231205da014c49b096e180c00840259e3205da003c5c7000e4b94012862509a600a2003c057000e000433c802d006215b401286250a264cb2018c02d0722015c00385710a3e0092016c1670aca005c1ab90f4804b00940c8800d032a45ec19b8543000205640018107000a005c1a08167007615bc04e90f11c9e2f248c48104804b009400b8001005a12dc33b92ed00621d2a016c3bf0059015e2248146805b0cdc0008005002e0094018802d0126314c3a5402d804a00040188017005a0a0c3a5403189a644aa016c1070002005c2a1816520e20aa414a85e3089a1bdc17740258c520094014c01700021d2a012c5090a2e17ac2f2853f09f213dc0b2856f21da1a7c0b28017000a059c0288341066e0fd4228800d037a02740088e4f004a04b40918d32804b269c0108640802b10b40328017055e172c1a2917d206e03e2000c0051802015c0a280010062005404c813f001a00141b7802501de008401682f30052099c1328bb3187e2fd478c81210e1641d489093d680af00c400a8099027e0034002836f180231145d99189187d005604c8005000212dc14284b10bd21a8c13d82890dee0a1419c85df0c6e00c46008c5101fa0cb44c1897f0d662602000c099001a001400a836f000200c409f4001800a003404c8015000217bc13283bf02164fc409b847925e9005613d82890dee09a44e1826301ba00fc00a8bb31802494c61f40159776307c0728c0a800300144e1827b0512098c134801501be1bdc0004045988e0d1a020c0ed007b0afc37b40359c9616c4726402784ea009c07a8b14804f09241258a72803f0f041df81bc803300dc00280190262354a00cc0051aca358c04c80fd004e03dc6b480190736007a013cd651ac6358495f87710f19007e1b780ff0216050c1f4822c803308ac0028d651ad20e6c6b1841b1766006404c8bb5003e1cf439a87df0f0e1e5c95f8d6106de05ac09581011acd007e002876d0131006625584a51aed002e005811b001600640ff83348033002c0a2842d00ca05fc00f82c90292051c00c82bb057e039c06480ab002609fc07f80050602059c804800f03f6140c91b8a71008e14cc1e0852e8033002c164801903f60cd200cc00b00ca007c055801d00260514216817f029209fc04480ff0172001418082050a96003c28183f91ed6037485282b304e62d1c02382fb078614ba005c099000a002c0138f01022203f401a8037003235a46a98d29076e1cdc7e48577014a038201bc0051ac500d6005802702220504696801f093612ac2578d571afa0c9c01a830f06620ad41568045057200f201acf01140e0f0416e870121ba14ac3204027800a002c0a08d2d006a009c01b893a804f002c00281411a5a00d402289f700ae1bdc02089a11a72009c0be84b513f9015e00281411a5a0afc1588a0313da34e401386a9064e1fca022c62d0345009e19b838f13ed002e01a8421013212c40b28189004e044407e800b01960f8c1ed808108ae2ec4235832712e1002e0b28543006a026408880fd003e455c1728063004e05942588421008a002c4bb897300be102c14080bf12f219d478f400b82ca152432a84b1000a108406180c9092e031c02b800b01d101160c981f9168e011202fc01f22ae0b94258897712e60ffc205897512f2182402f809f0cf9018e1668f01077501164b28aa7154a030c37b840b057e2aa2013c099000a009c01bc0fd1a71009e8358165008a) (ReplayFast.packedGroup 6 0x1a447624017801a00146b3400f8006003404c801900020014007832300260c9c7498c290956494c8dc80d7025e3a4438d871302861f7c3cb80ff045603dc1b78e99025613c400b806b083636f41cd816b0979005e1b7812b09fa042c92580168027000c0094017897a11fc00b4019871e003a00bc5cb000212d41f9826c801f00340038003000a391c0078e4f096a392420d849b0132002408880b30382016c03c8e4b0caa0b9c38d85c90e8e4b9428d84c7014238a2007c00f002b001c0028e4e801f000c04c8005001a04440e18043002a003c72380791c9a1c4c38b87871efa2784722804d23e6425c95f806d080e39242fb81a0801f000c1918099002a14f42e5800d0222010c0078001000a391c03c87130f0e03dc72292bf1c921a5417e808502f21bfa00ac00d0222010c00280091f5a1c6c38b87190faa3df43d3801b1c962a5472680051c96199400681110266070c07b8e45009a013c20a8e4906020122007c005180900260028e36800f00d40018015011a001c3548681002e026419b82e51e9e002400c801d0e361de4007806b026608541be82c1004200f40eb81430832059c97a82d480430024007801f800a3922007c0030032007438c87a70e2e3df438d8747002a026400386a9002e0b9486b8f4f011a19549ab85471fc2010c08f800f01b6389a00cc0030012026400a801900d63964096802f01f500660018009000e1aa400b868105ca19fc3048f59066e176c2e3801900423d7400f81d28043000c00386a90d02171c00480170041006600180150012001c35480170d020b9433f86091eb20cdc2e380f706de3d7429b8b1b0252078472e8eab0b9a085402c93ee8013002400c801b800600147234019800600242328099002a040c00c85fd0175002600180070d521a0404c80150caa006c2d685b3004612b4004402380fa00b200ec015013200ac002808d1f5a46dc059401b802a026400d87591fa1006e00180070d52005c34082e50cfe18247a78f59066e153c2e38b2915e62cbc932875d0f82133200cc003000e1aa40cb8680802b000c00681110027002c00c400f8006047c696803f2075002635f8419028d001e3548337001e000c004800d1a5a050400380351416284436086c5141e149c506400f806a000c1df8009001a020a004c003001e002435484b8801f000c00480070d52001404c800d077e01a4180917d001e00ec15e851519ca01048848637025617741e783f902c60a4402980328013000c00481530d52003408e80688013009400386a9002e002404985c10d3500262958527027d001e04c8003002a008c01d86a9000e12e41df83c308f604d403f9405004d001e0018015004600ec3548093002e001400683c100121784a038031009645f4146827d02c203e47f986f70036004c00e859102ea082c0b98305000e14cc1fc863f008d00c6354801700120f0400685bd05560c04018832d01d500ee05a83c3007500f6097811480471aa419b40158d52005c04c91090046005450c82b9267e068c9e29355015500563548015004600f40288024807b3d3405691f08047005402880170d52008c317802480470ae47af401580a21aa402280150046009602b802480470184354802300fe005c354804a802b1aa404c8017007a005402583011e0202b200ac6a900a2011401283c1002900f600b827d00de4f14055801b002600f2022ca190572076c0228f5f0c6e124c0b0866e802b014400a405787820052004c0090d35009602e802480a3000c1e183bf001a005c354805725ca12e4032804500c6017c02886c70d762d62032d109051609f4037806102c218dc055819f003a452c341405780061aa430583c3002e18dc9e884b904fa018c02f805700a1018e02585490635017e01283bf00a22d4c3588b54807b0a34884803d01b901762d6862b0121005602e8b19002a2c6a02ec05d16921af45ac405d8d62055202bc6c704a61aec54c4051877e409c58c86ad1635012e07181350d41011615c8338806b001457d40318006001408881c30092391c8f181b3101d00b60028e4c804b009404886c90d7a2dd2012c09116661abc59840158d5e2c42003c01502a5000e0128099005a000c08f8005000e00c40068d6701fa00140058d531ad6359404d865f0e7a1cd43d6878705424afc6b480f71ac100c60128099005a000c08f8005001a002c6a98d65064e3f9439a878726f64afc6b0402d804a0264001811f000a001c046802b005a3f3c9eb87170e323df47e68f19247e3af49bd8ed2805b02647fe87191f9a1c5c7be821900560094001811f000a00d4018832701fa3c6491f8fe500e6063c0c38ec11d7639d424d81430f0a3afc03885b103c202640158165084214e4016403581323ff438c8fcd0e361d5410c8003023e009404c923f01fa001407b937b071e3b542d8815e80633c647484025800604ec002800d0166026408880071c963eb438b8f7d0e261e1c0e180251c8a013495f90911f4639240f08e2902ca1084258813d0a72018c0168181006900b601f80991f5a1c6c3ea855b1f3a131c32a80b0804b001400680b3013204440038e4b1f5a1c6c3ea80f726f639340128e4e805313e4095402181c200263178f4d0159000e00087e7002e000c002800d1aca00846948427201201440048d69176a04440008457011e))) (q (q (ReplayFast.packedGroup 4 0x1c6c26386550eaa00bc01881e10456043c07f804706420c4c00286fe8003003400b80290076003c01b8ffd04321c6c1b780f70b961f543aa812b021600fc00d84fd0b62482401c802f0062195426381e10456043c29b80010082013c00880fd0179005e007800d003641dc01b400f802e006406a801301aa0442002c00f204d000e0018005024901460078690809f001400181b2800300040ad404b800a070a023c00124410116007908e8087003c17b401180060502003c007002100de0018036807f000c0028ec6807b001c0028ec08077001400180071d9100d600280071da900ce0028d288063003c12c402f801e0972015c0051c8900a600180051d71009e00280071cf900960028d64804700146b04021800a35a200ec005000e35aa00cc003000a005c00c801d02123ae400380050002000c764836f0052492c08581470a8600841e681690c9610ca010c001028e150c87f842f09ba069200ec0170032001c00780050d22010c7228e4f1f5a172438d8755003a050c07f822b04aa078c2a08e28803b001c00780050d22010c7d687130f2e393c1b780f7249601ec0858e4d1c920fa43b940198032494c0008005009a005c7d18c05016e38a200cc0050006391c002800300563c64385907501f63a4a00bc0051c96000c002800f002e) (ReplayFast.packedGroup 3 0xc0068005000204440258ffd0e261c5c38c87871efa1e9c01592bf009a007c1808049082a0022001c5cb000600340058005001e000401280230042106c24e85b10a76104c48483bf11b9002e002800100a200ac0008051001e3ff43898787257e007a001c00d096a002c09c8003000a003c7fe8713010e0004028802d009229a40154003800a003c00081110066008c00180210116107419e8397008a14ec2b5400b87d20054008800a802b0014007802d022205ec0154005801e004c07b800d0222086401680050029004e0008051001a004a008c05100010016007853b0b620dbc09584fd0216172c7fe803900aa)) (q (ReplayFast.packedGroup 1 0x247fe87171efa00f487480268003003c0048ffd0e361de43ea8219000600042678007241204cc02182c1030200d2004c003001a0072001c013001e) (ReplayFast.packedGroup 0 0x132003c00280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27543 : (runProg 6 (evenMask 217) (s27543,get4 s27543 0) p27543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h36 h38 h44 h72 h74 h80 h85 h94 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1086 85),Z5134,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u44 Z2226 44),(R (R Z6310 u34 34) u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),(R Z7350 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z186 72),Z4336,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1381 91),(R Z5378 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z6713,Z2415,Z2415⟩,⟨(R Z3208 u94 94),Z7534,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u74 Z593 74),Z4644,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1559 27),Z5656,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,Z6872,Z2639,Z2639⟩,Z3315⟩,⟨⟨Z790,Z5009,Z790,Z790⟩,⟨(R u37 Z1881 37),(R Z5970 u80 80),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2815,Z7029,Z2815,Z2815⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1127 85),Z5171,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2304 101),Z6390,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7391,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4432 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1398 27),Z5436,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2439,Z6739,Z2439,Z2439⟩,⟨Z3259,(R Z7702 u94 94),Z3259,Z3259⟩⟩,⟨⟨Z673,Z4700,Z673,Z673⟩,⟨(R u91 Z1598 91),Z5734,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2688 116),Z6899,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3384⟩,⟨⟨Z898,Z5061,Z898,Z898⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6028,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2853,(R Z7077 u80 80),Z2853,Z2853⟩,Z3729⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4168,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 Z1202 24),Z5214,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2353 u38 38),(R Z6536 u34 34),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7442 u80 80) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4520,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1447,Z5491,Z1447,Z1447⟩,⟨(R u121 Z2523 121),(R Z6779 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3276,(R Z7740 u34 34),Z3276,Z3276⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4914,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5765 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6943 u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3489⟩,⟨⟨Z932,Z5088,Z932,Z932⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6084,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R Z7126 u94 94),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4272,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5330 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2380 u102 102),Z6656,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3174,(R Z7481 u80 80),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z511 74),(R Z4576 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1510,(R Z5550 u36 36),Z1510,Z1510⟩,⟨(R u116 Z2580 116),(R Z6833 u94 94),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3297,Z7834,Z3297,Z3297⟩⟩,⟨⟨Z765,Z4950,Z765,Z765⟩,⟨Z1812,Z5820,Z1812,Z1812⟩,⟨(R Z2779 u38 38),(R Z6992 u34 34),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3570⟩,⟨⟨Z989,Z5109,Z989,Z989⟩,⟨(R u74 Z2161 74),Z6158,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2935 121),Z7165,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5140,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 Z2233 44),(R Z6316 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),(R Z7356 u34 34),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4360,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1385 91),Z5387,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2421,(R Z6721 u34 34),Z2421,Z2421⟩,⟨Z3219,Z7559,Z3219,Z3219⟩⟩,⟨⟨Z621,Z4657,Z621,Z621⟩,⟨(R u27 Z1566 27),(R Z5671 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2676 116),Z6877,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3351⟩,⟨⟨(R Z799 u8 8),(R Z5017 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1895 101),(R Z5988 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2829,Z7036,Z2829,Z2829⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,⟨(R (R Z1147 u88 88) u94 94),Z5178,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u101 Z2313 101),(R (R Z6496 u34 34) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7401 u34 34) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4456,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1403 27),Z5451,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2447 44),Z6746,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3264,(R Z7720 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R u24 Z1621 24),Z5739,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2692 116),(R Z6922 u34 34),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3390⟩,⟨⟨Z906,Z5066,Z906,Z906⟩,⟨(R u101 Z1995 101),Z6040,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2857,(R Z7084 u94 94),Z2857,Z2857⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4188,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1208 24),(R Z5269 u36 36),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2358,(R Z6558 u34 34),Z2358,Z2358⟩,⟨(R u121 Z3142 121),(R (R Z7448 u34 34) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4536,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1487 85),Z5518,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z6787 u80 80),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3280,(R Z7758 u34 34),Z3280,Z3280⟩⟩,⟨⟨Z727,Z4919,Z727,Z727⟩,⟨(R Z1759 u102 102),(R Z5772 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6950,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3512⟩,⟨⟨(R u27 Z945 27),Z5093,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2093 121),Z6100,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2899 104),(R Z7132 u34 34),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3787⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5340,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,Z6668,Z2389,Z2389⟩,⟨Z3180,(R Z7488 u80 80),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z544 91),Z4592,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1514,Z5584,Z1514,Z1514⟩,⟨Z2584,(R Z6838 u94 94),Z2584,Z2584⟩,⟨Z3302,Z7842,Z3302,Z3302⟩⟩,⟨⟨(R Z771 u80 80),Z4957,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u104 Z1845 104),Z5849,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2792,(R Z6999 u34 34),Z2792,Z2792⟩,Z3577⟩,⟨⟨(R u116 Z1025 116),Z5113,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2170,Z6166,Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R Z7293 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1107 24),Z5146,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z2242 44),(R Z6340 u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),(R Z7361 u34 34),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4384 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1390 91),Z5401,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2430,Z6728,Z2430,Z2430⟩,⟨Z3239,(R (R Z7688 u34 34) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z656,Z4671,Z656,Z656⟩,⟨(R u91 Z1584 91),(R Z5710 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2680 116),(R Z6886 u80 80),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3359⟩,⟨⟨Z830,Z5022,Z830,Z830⟩,⟨(R u101 Z1901 101),(R Z5992 u34 34),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,(R Z7058 u34 34),Z2837,Z2837⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1174 u21 21),Z5182,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2322 101),(R Z6522 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 Z3089 116),(R Z7408 u80 80),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4472,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1423 91),Z5457,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2463 104),(R Z6768 u94 94),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3268,(R Z7725 u94 94),Z3268,Z3268⟩⟩,⟨⟨Z687,Z4728,Z687,Z687⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5748,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u116 Z2696 116),Z6930,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3456⟩,⟨⟨Z911,Z5073,Z911,Z911⟩,⟨(R u101 Z1999 101),(R Z6058 u94 94),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u24 Z2863 24),Z7090,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4228,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1216 24),Z5288,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2365,(R Z6566 u34 34),Z2365,Z2365⟩,⟨(R u121 Z3150 121),(R Z7455 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4552,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1502,Z5530,Z1502,Z1502⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z6792 u80 80),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3284,(R Z7766 u34 34),Z3284,Z3284⟩⟩,⟨⟨Z733,Z4930,Z733,Z733⟩,⟨Z1765,(R Z5783 u36 36),Z1765,Z1765⟩,⟨Z2755,Z6958,Z2755,Z2755⟩,Z3546⟩,⟨⟨(R u91 Z970 91),Z5098,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2112,Z6116,Z2112,Z2112⟩,⟨(R u57 Z2926 57),Z7139,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4308,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1331 u10 10),Z5361,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2404,Z6680,Z2404,Z2404⟩,⟨Z3192,(R Z7519 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z554 91),Z4612,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1518,Z5601,Z1518,Z1518⟩,⟨Z2594,(R Z6845 u34 34),Z2594,Z2594⟩,⟨Z3306,Z7852,Z3306,Z3306⟩⟩,⟨⟨(R Z775 u80 80),Z4991,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u104 Z1851 104),Z5869,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2802 u102 102),Z7006,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3595⟩,⟨⟨(R Z1036 u88 88),(R Z5117 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2209,(R Z6236 u80 80),Z2209,Z2209⟩,⟨(R u121 Z2945 121),(R Z7301 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4084 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),(R Z5156 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2276,(R Z6358 u94 94),Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z7383,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4416,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1394,Z5417,Z1394,Z1394⟩,⟨Z2434,(R Z6733 u80 80),Z2434,Z2434⟩,⟨Z3247,(R (R Z7695 u34 34) u94 94),Z3247,Z3247⟩⟩,⟨⟨(R Z668 u69 69),Z4684,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1591 91),(R Z5715 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2684 116),Z6892,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3376⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5039,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1971 37),Z6018,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2843,(R (R Z7071 u80 80) u94 94),Z2843,Z2843⟩,Z3668⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4152 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1189 85),Z5190,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2345,(R Z6530 u94 94),Z2345,Z2345⟩,⟨Z3105,(R (R Z7435 u80 80) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4500,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1427 91),(R Z5472 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6774,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3272,(R Z7735 u34 34),Z3272,Z3272⟩⟩,⟨⟨(R u74 Z702 74),Z4908,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5752,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2700,(R (R Z6936 u34 34) u80 80),Z2700,Z2700⟩,Z3471⟩,⟨⟨Z921,Z5082,Z921,Z921⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6068,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u116 Z2886 116),(R (R Z7118 u34 34) u94 94),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5320,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2374,Z6592,Z2374,Z2374⟩,⟨Z3167,(R Z7474 u80 80),Z3167,Z3167⟩⟩,⟨⟨(R u74 Z507 74),(R Z4568 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1506,Z5540,Z1506,Z1506⟩,⟨Z2573,Z6801,Z2573,Z2573⟩,⟨Z3293,Z7784,Z3293,Z3293⟩⟩,⟨⟨Z749,(R Z4942 u36 36),Z749,Z749⟩,⟨(R Z1789 u36 36),(R Z5788 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2771,(R Z6987 u94 94),Z2771,Z2771⟩,Z3563⟩,⟨⟨(R u91 Z979 91),Z5103,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2148,Z6145,Z2148,Z2148⟩,⟨(R u121 Z2931 121),Z7160,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3818⟩⟩,⟨⟨⟨Z176,Z4324,Z176,Z176⟩,⟨(R u27 Z1377 27),Z5371,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2409,Z6702,Z2409,Z2409⟩,⟨Z3201,(R Z7526 u34 34),Z3201,Z3201⟩⟩,⟨⟨Z560,Z4632,Z560,Z560⟩,⟨Z1526,(R Z5615 u36 36),Z1526,Z1526⟩,⟨(R u116 Z2623 116),Z6851,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3311⟩,⟨⟨Z783,Z4999,Z783,Z783⟩,⟨(R u116 Z1860 116),Z5954,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2806,Z7024,Z2806,Z2806⟩,Z3603⟩,⟨⟨(R u85 Z1075 85),(R Z5128 u36 36),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z2220 u108 108),Z6284,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7343 u34 34) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5135,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2227 44),(R (R Z6311 u34 34) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2954 57),(R Z7351 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z187,Z4348,Z187,Z187⟩,⟨(R u91 Z1382 91),(R Z5381 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2416,Z6715,Z2416,Z2416⟩,⟨(R Z3209 u94 94),Z7538,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u74 Z605 74),Z4648,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1560 27),Z5660,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2646,Z6873,Z2646,Z2646⟩,Z3316⟩,⟨⟨Z793,Z5011,Z793,Z793⟩,⟨(R u37 Z1885 37),(R Z5971 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2821,Z7030,Z2821,Z2821⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1128 85),Z5174,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2307 101),Z6394,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7395,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z323 u8 8),Z4440,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),Z6742,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3260,(R Z7703 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z674,Z4704,Z674,Z674⟩,⟨Z1606,Z5735,Z1606,Z1606⟩,⟨(R u116 Z2689 116),Z6900,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3385⟩,⟨⟨Z901,Z5062,Z901,Z901⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6030,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2854,(R Z7079 u80 80),Z2854,Z2854⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4176,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1203 24),Z5215,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2354 u38 38),(R Z6546 u34 34),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7443 u80 80) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4524,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1469 u21 21),Z5492,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2532 121),(R (R Z6782 u80 80) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3277,(R Z7754 u34 34),Z3277,Z3277⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5767 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6944 u80 80),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3491⟩,⟨⟨Z933,Z5089,Z933,Z933⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6090,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u104 Z2893 104),(R Z7127 u94 94),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4276 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5333,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2381 u102 102),Z6662,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3176,(R Z7482 u80 80),Z3176,Z3176⟩⟩,⟨⟨(R u27 Z522 27),(R Z4580 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1511,Z5568,Z1511,Z1511⟩,⟨(R u116 Z2581 116),(R Z6834 u94 94),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3299,Z7835,Z3299,Z3299⟩⟩,⟨⟨Z766,Z4951,Z766,Z766⟩,⟨Z1813,Z5834,Z1813,Z1813⟩,⟨Z2784,(R Z6995 u34 34),Z2784,Z2784⟩,Z3572⟩,⟨⟨(R u24 Z1001 24),Z5110,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u74 Z2162 74),Z6160,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2937 121),Z7166,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5141,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2235 44),(R Z6326 u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R Z7357 u34 34),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4364,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1387 91),Z5390,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2424,Z6722,Z2424,Z2424⟩,⟨Z3232,Z7560,Z3232,Z3232⟩⟩,⟨⟨Z640,Z4660,Z640,Z640⟩,⟨(R u27 Z1571 27),Z5691,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2677 116),Z6881,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3352⟩,⟨⟨(R Z801 u8 8),(R Z5018 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1896 101),(R Z5989 u34 34),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2830,(R Z7053 u80 80),Z2830,Z2830⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5179,Z1148,Z1148⟩,⟨(R u101 Z2316 101),(R Z6510 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7402 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4460,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1404 27),(R Z5454 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2448 44),Z6747,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3265,(R Z7721 u94 94),Z3265,Z3265⟩⟩,⟨⟨Z681,Z4719,Z681,Z681⟩,⟨Z1622,Z5745,Z1622,Z1622⟩,⟨(R u116 Z2693 116),Z6923,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3441⟩,⟨⟨Z907,Z5067,Z907,Z907⟩,⟨(R u101 Z1996 101),(R Z6042 u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,(R Z7085 u34 34),Z2858,Z2858⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1210 24),(R Z5274 u36 36),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2359,(R Z6560 u34 34),Z2359,Z2359⟩,⟨(R u121 Z3143 121),(R (R Z7450 u34 34) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4540,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1493 85),Z5519,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2563 u52 52),(R Z6788 u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3281,(R Z7760 u34 34),Z3281,Z3281⟩⟩,⟨⟨Z728,Z4926,Z728,Z728⟩,⟨(R Z1760 u102 102),(R Z5773 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6953,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3515⟩,⟨⟨(R u27 Z954 27),Z5095,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2096 121),(R Z6110 u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 (R u104 Z2902 104) 116),(R Z7134 u34 34),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4296,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨Z2392,Z6670,Z2392,Z2392⟩,⟨Z3181,(R (R Z7512 u34 34) u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u91 Z546 91),Z4596,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1515,Z5587,Z1515,Z1515⟩,⟨Z2586,(R Z6839 u34 34),Z2586,Z2586⟩,⟨Z3303,Z7846,Z3303,Z3303⟩⟩,⟨⟨(R Z772 u80 80),Z4959,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u116 Z1847 116),Z5850,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2794,(R Z7000 u34 34),Z2794,Z2794⟩,Z3589⟩,⟨⟨Z1029,Z5114,Z1029,Z1029⟩,⟨(R u44 Z2175 44),(R Z6233 u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),(R (R Z7296 u80 80) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3891,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1108 24),(R Z5148 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6342 u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7364,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4404,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),Z5402,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2431,Z6729,Z2431,Z2431⟩,⟨Z3240,(R (R Z7691 u34 34) u94 94),Z3240,Z3240⟩⟩,⟨⟨Z660,Z4672,Z660,Z660⟩,⟨(R u91 Z1585 91),(R Z5712 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2681 116),Z6887,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3372⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5026,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6006,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2839,Z7062,Z2839,Z2839⟩,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4140,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1186 85),Z5187,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2325,(R Z6524 u94 94),Z2325,Z2325⟩,⟨(R u116 Z3093 116),(R Z7409 u80 80),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4475 u36 36),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1424 91),Z5460,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2464,(R Z6769 u34 34),Z2464,Z2464⟩,⟨Z3269,(R Z7726 u94 94),Z3269,Z3269⟩⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨(R (R Z1654 u88 88) u94 94),Z5749,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u116 Z2697 116),Z6931,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3460⟩,⟨⟨Z914,Z5074,Z914,Z914⟩,⟨(R u101 Z2000 101),(R Z6062 u34 34),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u24 Z2868 24),Z7092,(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4240,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1219 24),Z5290,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2367,(R Z6568 u34 34),Z2367,Z2367⟩,⟨Z3155,(R Z7456 u80 80),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z503 74),(R Z4556 u36 36),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1503,(R Z5532 u36 36),Z1503,Z1503⟩,⟨(R u116 Z2568 116),(R Z6795 u94 94),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3288,(R Z7767 u34 34),Z3288,Z3288⟩⟩,⟨⟨Z734,Z4934,Z734,Z734⟩,⟨(R Z1786 u36 36),(R Z5784 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,(R (R Z6982 u34 34) u94 94),Z2764,Z2764⟩,Z3547⟩,⟨⟨(R u91 Z971 91),Z5099,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R Z6126 u94 94),Z2117,Z2117⟩,⟨(R u57 Z2927 57),Z7142,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4312,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1347 74),(R Z5363 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2406,Z6682,Z2406,Z2406⟩,⟨Z3195,(R Z7521 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z555 91),Z4616,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1519,Z5604,Z1519,Z1519⟩,⟨(R Z2616 u52 52),(R Z6846 u34 34),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3308⟩,⟨⟨Z778,Z4993,Z778,Z778⟩,⟨(R u116 Z1854 116),Z5870,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2803 u102 102),Z7007,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3596⟩,⟨⟨(R u85 Z1069 85),Z5123,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2214,(R Z6250 u94 94),Z2214,Z2214⟩,⟨Z2946,(R Z7304 u80 80),Z2946,Z2946⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z5159,Z1112,Z1112⟩,⟨(R u37 Z2278 37),(R Z6362 u34 34),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7386,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4420,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z1395 27),Z5424,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z6734,Z2435,Z2435⟩,⟨Z3251,(R (R Z7696 u34 34) u94 94),Z3251,Z3251⟩⟩,⟨⟨(R Z669 u69 69),Z4688,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1592 91),(R Z5716 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2685 116),Z6895,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3378⟩,⟨⟨Z883,Z5052,Z883,Z883⟩,⟨(R u37 Z1972 37),Z6020,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,(R (R Z7072 u34 34) u80 80),Z2847,Z2847⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1190 85),Z5192,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2348,(R Z6532 u94 94),Z2348,Z2348⟩,⟨(R u57 Z3106 57),(R (R Z7438 u80 80) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4504,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1428 91),Z5474,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),Z6776,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3273,(R Z7736 u34 34),Z3273,Z3273⟩⟩,⟨⟨(R u74 Z704 74),Z4909,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z5757 u36 36),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u37 Z2703 37),(R Z6937 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3472⟩,⟨⟨Z927,Z5084,Z927,Z927⟩,⟨(R u104 (R u72 Z2047 72) 104),Z6078,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2887,(R Z7122 u94 94),Z2887,Z2887⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4256,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5324,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2376 u102 102),Z6598,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3168,(R Z7476 u80 80),Z3168,Z3168⟩⟩,⟨⟨(R u74 Z508 74),(R Z4572 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1507,Z5541,Z1507,Z1507⟩,⟨Z2577,Z6803,Z2577,Z2577⟩,⟨Z3294,Z7785,Z3294,Z3294⟩⟩,⟨⟨Z761,Z4945,Z761,Z761⟩,⟨Z1791,Z5789,Z1791,Z1791⟩,⟨(R Z2776 u38 38),(R Z6989 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3564⟩,⟨⟨(R u91 Z980 91),Z5104,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2150 74),Z6146,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2932 121),Z7161,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3820⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4328,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u91 Z1378 91),Z5372,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,Z6704,Z2411,Z2411⟩,⟨Z3205,(R Z7528 u34 34),Z3205,Z3205⟩⟩,⟨⟨Z565,Z4633,Z565,Z565⟩,⟨Z1553,(R Z5616 u36 36),Z1553,Z1553⟩,⟨(R u116 Z2626 116),Z6853,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3312⟩,⟨⟨Z784,(R Z5002 u36 36),Z784,Z784⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5958,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2808,Z7025,Z2808,Z2808⟩,Z3604⟩,⟨⟨(R u85 Z1077 85),Z5129,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z2221 u108 108),(R Z6294 u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7344 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5136,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2229 44),(R (R Z6312 u34 34) u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2955 57),(R Z7352 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z191,Z4352,Z191,Z191⟩,⟨(R u91 Z1383 91),Z5382,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,(R Z6716 u80 80),Z2418,Z2418⟩,⟨(R Z3210 u94 94),Z7554,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4652,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1564 27),Z5662,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2674 116),Z6875,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3339⟩,⟨⟨Z796,(R Z5013 u36 36),Z796,Z796⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5972 u80 80),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2824,Z7034,Z2824,Z2824⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1131 85),Z5176,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2310 101),Z6398,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7397,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4448,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1400 27),Z5445,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2442 44),Z6743,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3262,(R Z7704 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z675,Z4708,Z675,Z675⟩,⟨(R u24 Z1615 24),Z5736,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2690 116),(R Z6917 u80 80),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3386⟩,⟨⟨Z904,(R Z5063 u36 36),Z904,Z904⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6032,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2855,(R Z7080 u80 80),Z2855,Z2855⟩,Z3743⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨(R u24 Z1205 24),(R Z5258 u36 36),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2355 u38 38),(R Z6550 u34 34),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7444 u34 34) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4528,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1470,Z5509,Z1470,Z1470⟩,⟨Z2537,(R (R Z6783 u34 34) u80 80),Z2537,Z2537⟩,⟨Z3278,(R Z7756 u34 34),Z3278,Z3278⟩⟩,⟨⟨Z725,Z4917,Z725,Z725⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5770 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R Z6948 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3493⟩,⟨⟨Z934,Z5090,Z934,Z934⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6094,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u116 Z2896 116),(R Z7128 u34 34),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4284,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5337,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,Z6664,Z2382,Z2382⟩,⟨Z3178,(R Z7486 u80 80),Z3178,Z3178⟩⟩,⟨⟨(R u27 Z531 27),(R Z4584 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1512,Z5578,Z1512,Z1512⟩,⟨(R u116 Z2582 116),(R Z6836 u94 94),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3300,Z7836,Z3300,Z3300⟩⟩,⟨⟨Z768,Z4954,Z768,Z768⟩,⟨Z1814,Z5847,Z1814,Z1814⟩,⟨Z2788,(R Z6996 u34 34),Z2788,Z2788⟩,Z3574⟩,⟨⟨(R Z1013 u52 52),Z5111,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u74 Z2163 74),Z6162,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),Z7170,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,Z5144,Z1095,Z1095⟩,⟨(R u44 Z2236 44),(R Z6328 u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),(R Z7359 u34 34),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨(R u91 Z1388 91),Z5394,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,Z6725,Z2427,Z2427⟩,⟨Z3233,Z7564,Z3233,Z3233⟩⟩,⟨⟨Z648,Z4664,Z648,Z648⟩,⟨(R u27 Z1572 27),(R Z5708 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2678 116),Z6882,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3353⟩,⟨⟨(R Z802 u8 8),(R Z5020 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1898 101),(R Z5990 u34 34),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2831,Z7054,Z2831,Z2831⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1154 24),Z5180,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2317 101),(R Z6514 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z7405 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z352 u69 69),Z4464,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1421 91),Z5455,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,(R Z6764 u80 80),Z2451,Z2451⟩,⟨Z3266,(R Z7722 u94 94),Z3266,Z3266⟩⟩,⟨⟨Z685,Z4720,Z685,Z685⟩,⟨(R u24 Z1626 24),Z5746,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u116 Z2694 116),Z6926,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3443⟩,⟨⟨Z909,Z5069,Z909,Z909⟩,⟨(R u101 Z1997 101),(R Z6044 u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2859,Z7086,Z2859,Z2859⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4216 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1212 24),(R Z5276 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2361,(R Z6562 u34 34),Z2361,Z2361⟩,⟨(R u121 Z3144 121),(R (R Z7451 u34 34) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4544,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1496 u94 94),Z5521,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z6790 u80 80),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3282,(R Z7761 u34 34),Z3282,Z3282⟩⟩,⟨⟨Z729,Z4928,Z729,Z729⟩,⟨(R Z1761 u102 102),(R Z5778 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6954,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3539⟩,⟨⟨(R u91 Z964 91),Z5096,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2102 121),(R Z6112 u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),(R Z7135 u34 34),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4300,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1329,Z5350,Z1329,Z1329⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3186,(R Z7516 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z548 91),Z4600,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1516,(R Z5588 u36 36),Z1516,Z1516⟩,⟨Z2587,(R Z6842 u34 34),Z2587,Z2587⟩,⟨Z3304,Z7847,Z3304,Z3304⟩⟩,⟨⟨(R Z773 u80 80),Z4963,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1848,Z5851,Z1848,Z1848⟩,⟨Z2797,Z7003,Z2797,Z2797⟩,Z3591⟩,⟨⟨(R u116 Z1031 116),Z5115,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2196,(R Z6234 u80 80),Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R (R Z7297 u34 34) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1109 24),(R Z5151 u36 36),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6344 u80 80),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7365,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4408,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1392 91),Z5415,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2432,Z6730,Z2432,Z2432⟩,⟨Z3245,(R (R Z7692 u34 34) u94 94),Z3245,Z3245⟩⟩,⟨⟨(R Z665 u69 69),Z4676,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1586 91),(R Z5713 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2682 116),(R Z6890 u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3373⟩,⟨⟨(R u65 Z866 65),Z5029,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1969 37),Z6008,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2840,Z7066,Z2840,Z2840⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1187 85),Z5188,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2329,(R Z6526 u94 94),Z2329,Z2329⟩,⟨(R u116 Z3096 116),(R Z7410 u80 80),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4476 u36 36),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1425 91),Z5461,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2469 104),Z6770,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3270,(R Z7731 u94 94),Z3270,Z3270⟩⟩,⟨⟨(R Z694 u10 10),Z4904,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5750,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2698 116),(R Z6932 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3469⟩,⟨⟨Z918,Z5077,Z918,Z918⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z6064 u34 34),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u24 Z2874 24),Z7093,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5297,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2368,Z6578,Z2368,Z2368⟩,⟨Z3158,(R Z7458 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z504 74),(R Z4560 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1504,Z5535,Z1504,Z1504⟩,⟨(R u116 Z2570 116),(R Z6796 u34 34),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3291,(R Z7768 u34 34),Z3291,Z3291⟩⟩,⟨⟨Z737,Z4937,Z737,Z737⟩,⟨(R Z1787 u36 36),(R Z5785 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2766,(R Z6983 u94 94),Z2766,Z2766⟩,Z3550⟩,⟨⟨(R u91 Z973 91),Z5100,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2118 44),(R Z6130 u34 34),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2929 57),Z7143,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3816⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4316,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u74 Z1353 74),Z5366,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2407,Z6686,Z2407,Z2407⟩,⟨Z3196,(R Z7522 u34 34),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z557 91),Z4624,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1521,Z5605,Z1521,Z1521⟩,⟨(R Z2618 u52 52),(R Z6847 u34 34),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3309⟩,⟨⟨Z780,Z4994,Z780,Z780⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5871,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R Z2804 u102 102),Z7008,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3599⟩,⟨⟨(R u85 Z1070 85),Z5125,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2217 u108 108),(R Z6254 u34 34),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7305 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨(R u37 Z2285 37),(R Z6364 u34 34),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7389,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R u27 Z1396 27),Z5431,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2436 44),(R Z6737 u94 94),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3257,(R Z7699 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R Z670 u69 69),Z4692,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1596 91),Z5721,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2686 116),Z6896,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3380⟩,⟨⟨Z894,Z5058,Z894,Z894⟩,⟨(R u37 Z1973 37),Z6022,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,(R Z7073 u80 80),Z2850,Z2850⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨(R Z2350 u38 38),(R Z6533 u34 34),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7439 u80 80) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4508,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1429 91),Z5478,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),Z6777,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3274,(R Z7738 u34 34),Z3274,Z3274⟩⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5760 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R Z6940 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3473⟩,⟨⟨Z929,Z5086,Z929,Z929⟩,⟨(R u104 Z2054 104),Z6080,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2888 104),(R Z7123 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4264,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5327,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2377 u102 102),Z6600,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3172,(R Z7477 u80 80),Z3172,Z3172⟩⟩,⟨⟨(R u74 Z509 74),(R Z4573 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1508,(R Z5544 u36 36),Z1508,Z1508⟩,⟨(R u116 Z2578 116),(R (R Z6829 u34 34) u94 94),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3295,Z7788,Z3295,Z3295⟩⟩,⟨⟨Z763,Z4948,Z763,Z763⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨(R Z2777 u38 38),(R Z6990 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3568⟩,⟨⟨(R u91 Z982 91),Z5106,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u74 Z2152 74),Z6147,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2933 121),Z7162,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4331 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1379 91),(R Z5374 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2413,Z6706,Z2413,Z2413⟩,⟨(R Z3206 u94 94),(R Z7530 u34 34),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u44 Z583 44),Z4636,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1554 27),Z5636,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2630 116),Z6869,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3313⟩,⟨⟨Z787,Z5005,Z787,Z787⟩,⟨(R u37 Z1879 37),Z5960,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2811,Z7026,Z2811,Z2811⟩,Z3613⟩,⟨⟨(R u85 Z1081 85),Z5131,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z2222,(R (R Z6306 u80 80) u94 94),Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z7347 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5138 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2230 44),(R Z6314 u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2956 57),(R Z7353 u34 34),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4356,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1384 91),Z5383,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,(R Z6720 u94 94),Z2420,Z2420⟩,⟨Z3211,Z7555,Z3211,Z3211⟩⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u27 Z1565 27),(R Z5670 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2675 116),Z6876,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3341⟩,⟨⟨(R Z798 u8 8),(R Z5014 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1894 101),(R Z5986 u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2827,Z7035,Z2827,Z2827⟩,Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4112,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1140,Z5177,Z1140,Z1140⟩,⟨(R u101 Z2311 101),(R (R Z6494 u34 34) u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7400 u80 80) u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4452,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1401 27),Z5447,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2445,Z6745,Z2445,Z2445⟩,⟨Z3263,(R Z7718 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z679,Z4712,Z679,Z679⟩,⟨(R u24 Z1620 24),Z5737,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2691 116),(R Z6921 u94 94),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3388⟩,⟨⟨Z905,Z5065,Z905,Z905⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6038,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2856,(R Z7081 u80 80),Z2856,Z2856⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4184,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1206 24),Z5261,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2356,(R Z6552 u34 34),Z2356,Z2356⟩,⟨(R u121 Z3138 121),(R (R Z7447 u34 34) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4532,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1473 u21 21),Z5510,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2541,(R Z6784 u80 80),Z2541,Z2541⟩,⟨Z3279,(R Z7757 u34 34),Z3279,Z3279⟩⟩,⟨⟨Z726,Z4918,Z726,Z726⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5771 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6949 u34 34),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3495⟩,⟨⟨(R u27 Z941 27),Z5091,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),Z6098,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z7131 u34 34),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩,Z3786⟩⟩,⟨⟨⟨Z139,Z4288,Z139,Z139⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5338,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,Z6666,Z2388,Z2388⟩,⟨Z3179,(R Z7487 u80 80),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z541 91),(R Z4588 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1513,Z5579,Z1513,Z1513⟩,⟨(R u116 Z2583 116),(R Z6837 u94 94),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3301,Z7840,Z3301,Z3301⟩⟩,⟨⟨Z770,(R Z4956 u36 36),Z770,Z770⟩,⟨Z1817,Z5848,Z1817,Z1817⟩,⟨Z2790,(R Z6998 u34 34),Z2790,Z2790⟩,Z3575⟩,⟨⟨(R u116 Z1019 116),Z5112,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z2164 u108 108),Z6164,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2940 121),Z7171,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1106 24),Z5145,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2239 44),(R Z6338 u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),(R Z7360 u34 34),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4380,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1389 91),Z5400,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2429,Z6726,Z2429,Z2429⟩,⟨Z3234,Z7566,Z3234,Z3234⟩⟩,⟨⟨Z654,Z4668,Z654,Z654⟩,⟨(R u91 Z1580 91),(R Z5709 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2679 116),Z6883,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3355⟩,⟨⟨(R Z803 u8 8),Z5021,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1899 101),(R Z5991 u34 34),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2834,(R Z7057 u94 94),Z2834,Z2834⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1158 24),Z5181,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2320 101),(R Z6516 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3074 u52 52),(R Z7406 u80 80),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4468,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1422 91),Z5456,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2454 44),Z6765,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3267,(R Z7724 u94 94),Z3267,Z3267⟩⟩,⟨⟨Z686,Z4724,Z686,Z686⟩,⟨Z1629,Z5747,Z1629,Z1629⟩,⟨(R u116 Z2695 116),Z6927,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3446⟩,⟨⟨Z910,Z5072,Z910,Z910⟩,⟨(R u101 Z1998 101),Z6046,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2861,Z7089,Z2861,Z2861⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4224,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1214 24),Z5285,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2362,(R Z6564 u34 34),Z2362,Z2362⟩,⟨(R u121 Z3149 121),(R (R Z7452 u34 34) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4548,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1501,Z5529,Z1501,Z1501⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z6791 u80 80),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3283,(R Z7762 u34 34),Z3283,Z3283⟩⟩,⟨⟨Z732,Z4929,Z732,Z732⟩,⟨(R Z1763 u102 102),(R Z5782 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,Z6956,Z2753,Z2753⟩,Z3545⟩,⟨⟨(R u91 Z967 91),Z5097,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2106 121),Z6114,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2923 57),(R Z7136 u34 34),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4304,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z5352,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2403,Z6678,Z2403,Z2403⟩,⟨Z3187,(R Z7517 u94 94),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z550 91),Z4608,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1517,Z5591,Z1517,Z1517⟩,⟨Z2592,(R Z6843 u34 34),Z2592,Z2592⟩,⟨Z3305,Z7848,Z3305,Z3305⟩⟩,⟨⟨(R Z774 u80 80),Z4984,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5852,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2800 u102 102),Z7004,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3593⟩,⟨⟨(R u116 Z1035 116),Z5116,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2207,(R Z6235 u80 80),Z2207,Z2207⟩,⟨(R u121 Z2944 121),(R Z7298 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1110 24),(R Z5155 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6346 u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7367,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u72 Z285 72),Z4412,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1393 91),Z5416,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2433,Z6732,Z2433,Z2433⟩,⟨Z3246,(R (R Z7694 u34 34) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R Z666 u69 69),Z4680,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1590 91),(R Z5714 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2683 116),(R Z6891 u34 34),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3375⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5033,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1970 37),Z6010,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2841,(R Z7068 u80 80),Z2841,Z2841⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1188 85),Z5189,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2341,(R Z6528 u94 94),Z2341,Z2341⟩,⟨(R Z3101 u108 108),(R (R (R Z7434 u34 34) u80 80) u94 94),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4496,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1426 91),Z5462,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2475 104),Z6773,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3271,(R Z7732 u94 94),Z3271,Z3271⟩⟩,⟨⟨(R Z697 u10 10),Z4905,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5751,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u116 Z2699 116),(R (R Z6935 u80 80) u94 94),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3470⟩,⟨⟨Z920,(R Z5078 u36 36),Z920,Z920⟩,⟨(R u104 Z2045 104),Z6066,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7094,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4248,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5318,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2371,Z6580,Z2371,Z2371⟩,⟨Z3160,(R Z7459 u80 80),Z3160,Z3160⟩⟩,⟨⟨(R u74 Z506 74),(R Z4564 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1505,Z5537,Z1505,Z1505⟩,⟨(R u116 Z2571 116),Z6800,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3292,Z7782,Z3292,Z3292⟩⟩,⟨⟨Z739,Z4940,Z739,Z739⟩,⟨(R Z1788 u36 36),(R Z5787 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,(R Z6986 u94 94),Z2768,Z2768⟩,Z3551⟩,⟨⟨(R u91 Z977 91),Z5101,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2129 44),(R Z6132 u34 34),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2930 121),Z7158,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3817⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4320,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1355 u94 94),Z5370,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2408,Z6688,Z2408,Z2408⟩,⟨Z3198,(R Z7525 u34 34),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z558 91),Z4628,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1524,Z5607,Z1524,Z1524⟩,⟨(R u116 Z2621 116),Z6850,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3310⟩,⟨⟨Z781,Z4995,Z781,Z781⟩,⟨(R u104 Z1857 104),Z5872,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2805 u102 102),Z7022,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3602⟩,⟨⟨(R u85 Z1073 85),Z5127,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z2219 u108 108),Z6282,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),(R Z7310 u34 34),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5165,Z1115,Z1115⟩,⟨(R u37 Z2291 37),Z6378,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7390,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z321 u8 8),Z4428,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1397 27),Z5432,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2438,(R Z6738 u34 34),Z2438,Z2438⟩,⟨Z3258,(R Z7700 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R u91 Z1597 91),Z5728,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2687 116),Z6898,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3382⟩,⟨⟨Z896,Z5059,Z896,Z896⟩,⟨(R u37 Z1974 37),Z6026,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2852,(R Z7076 u80 80),Z2852,Z2852⟩,Z3727⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4164,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1199 u88 88),(R Z5212 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2351 u38 38),(R Z6534 u34 34),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7441 u80 80) u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4516 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1430 91),Z5488,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2519 121),Z6778,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3275,(R Z7739 u34 34),Z3275,Z3275⟩⟩,⟨⟨(R u74 Z715 74),(R Z4911 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5761 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2732 101),(R Z6941 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3475⟩,⟨⟨Z930,Z5087,Z930,Z930⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6082,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u116 Z2890 116),(R Z7125 u94 94),(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4268,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5329,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2379 u102 102),Z6654,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3173,(R Z7480 u80 80),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z510 74),(R Z4575 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1509,(R Z5547 u36 36),Z1509,Z1509⟩,⟨(R u116 Z2579 116),(R Z6830 u94 94),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3296,Z7790,Z3296,Z3296⟩⟩,⟨⟨Z764,Z4949,Z764,Z764⟩,⟨Z1811,Z5799,Z1811,Z1811⟩,⟨(R Z2778 u38 38),(R Z6991 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3569⟩,⟨⟨Z985,Z5107,Z985,Z985⟩,⟨Z2160,Z6148,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7164,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4332 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1380 91),(R Z5375 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z6710,Z2414,Z2414⟩,⟨(R Z3207 u94 94),Z7533,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u44 Z584 44),Z4640,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1558 27),(R Z5653 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z6871,Z2632,Z2632⟩,Z3314⟩,⟨⟨Z789,Z5008,Z789,Z789⟩,⟨(R u37 Z1880 37),(R Z5969 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2813,Z7028,Z2813,Z2813⟩,Z3614⟩,⟨⟨(R u85 Z1083 85),Z5132,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u44 Z2224 44),(R (R Z6309 u34 34) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2952 57),(R Z7348 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27543 ok27543)
