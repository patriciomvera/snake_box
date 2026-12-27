import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s39698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 8117414157129253093408) (lf 57349)) (node (lf 125906229502117) (lf 13423067166) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 9127223304) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 9445453616455050592264) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 900812294652502148) (lf 3178801) (lf 9445732873716808532038) (lf 900812294652502148)) (node (lf 61027123601455) (lf 131956831289446) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832771277) (lf 12013649934) (lf 14832771277) (lf 14832771277)) (node (lf 8389533797) (lf 7305631306099873546252) (lf 8389533797) (lf 8389533797))) (node (node (lf 1269787) (lf 3244383) (lf 1269787) (lf 1269787)) (node (lf 1098981675319574692) (lf 9298023790048298139676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232641372183) (lf 1112492472791433248) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 8781370833098833657870) (lf 2056371) (lf 2056371))) (node (node (lf 122608365609119) (lf 12080144436) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 1008923975818674262) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265136760400524181660) (lf 999913472794427443) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719037) (lf 140749300564016) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204359) (lf 3211529) (lf 9445732852826087604256) (lf 1204359)) (node (lf 8486285992611741450374) (lf 15033794656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674953) (lf 936847137911209992) (lf 15369674953) (lf 15369674953)) (node (lf 1603345245797105700) (lf 8117459179931387346952) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1008900884732313624) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 999877188910473230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 8117360102938608271372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6862900449933387776138) (lf 3260781) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023615) (lf 6862999535715749363752) (lf 2023615) (lf 2023615)) (node (lf 8120967253) (lf 846775147242684452) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 8781496933888400261134) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793629) (lf 1134992876326379548) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 963880284305670208) (lf 139100905906333) (lf 139100905906333)) (node (lf 105784551419033653416149022) (lf 76974940848136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887615) (lf 122060555403356) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3326223) (lf 9445669804630327558180) (lf 1105927)) (node (lf 11342766217) (lf 13423247412) (lf 11342766217) (lf 11342766217)) (node (lf 118210990497927) (lf 16577036300) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 5903597691702104670220) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 8265006119719660945432) (lf 132503030849705) (lf 132503030849705)) (node (lf 184725470322766) (lf 11006828580) (lf 184725470322766) (lf 184725470322766)) (node (lf 7584210993) (lf 8191345237617185357836) (lf 7584210993) (lf 7584210993))) (node (node (lf 10478164998020239958042) (lf 3424627) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526453) (lf 1117002670025932840) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357961242) (lf 936847140595564592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 90170288537626) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123705863938201) (lf 123158725222496) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 1008923977697722454) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 6493893499862860808200) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 8781388854094412939290) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 8781650074967428808752) (lf 13356032135)) (node (lf 97318390243469) (lf 15034024032) (lf 97318390243469) (lf 97318390243469)) (node (lf 647235) (lf 891789700019830796) (lf 647235) (lf 647235)) (node (lf 16711983305) (lf 114358605185036) (lf 16711983305) (lf 16711983305))) (node (node (lf 14429708439) (lf 3342673) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 9150666008041444212760) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 15973376110) (lf 14698586323) (lf 14698586323)) (node (lf 17248952497) (lf 140747018862606) (lf 17248952497) (lf 17248952497))) (node (node (lf 990895282853224588) (lf 3441021) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001528627387) (lf 109963646435386) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057693) (lf 936857579513495603) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 130852622024736) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 131951596797976) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567473) (lf 9150666047623862812768) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313249) (lf 122054918258696) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002353) (lf 8781641055673546145818) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155655) (lf 9482770506746634698944) (lf 8117459193125526880288) (lf 155655)) (node (lf 8412526037914533249156) (lf 11544100904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 806229004821676040) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214430625952) (lf 8191093033839028895752) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1155085) (lf 3326257) (lf 9445723872015111913552) (lf 1155085)) (node (lf 4228243471) (lf 139654083887216) (lf 4228243471) (lf 4228243471)) (node (lf 14832738445) (lf 1112479277443743758) (lf 14832738445) (lf 14832738445)) (node (lf 24428642404) (lf 8781370831999322030092) (lf 24428642404) (lf 24428642404))) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 516119) (lf 9372026940224896368670) (lf 516119) (lf 516119)) (node (lf 122609976533143) (lf 936836691409895456) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 7305649321597894688782) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365592731) (lf 1638539) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 1135039059036438640) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690034775) (lf 1071971072536854608) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153060609606975676) (lf 122058407919676) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1335443) (lf 3326217) (lf 8117360116132747804708) (lf 1335443)) (node (lf 26940786647049) (lf 17047060606) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554317000) (lf 990866692798906376) (lf 125358554317000) (lf 125358554317000)) (node (lf 2007269) (lf 8117504215927661133832) (lf 2007269) (lf 2007269))) (node (node (lf 1216014783430647814) (lf 3178813) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1071961176731410574) (lf 1144008873553674264) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448463) (lf 1152999578522771470) (lf 14027448463) (lf 14027448463)) (node (lf 140203773452463) (lf 7305757406889440149516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539877081226) (lf 3211631) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361316282518) (lf 9297969753449839362088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1549291054145634328) (lf 936847139790258212) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 8781541969884674048014) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 1116979578335592478) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 1144024269400817728) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025195679) (lf 6493884492663606050824) (lf 123710025195679) (lf 123710025195679)) (node (lf 140203773386943) (lf 140752387571806) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764803079) (lf 3293467) (lf 8781650068370359042084) (lf 4764803079)) (node (lf 101716168319113) (lf 105565599039546) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789254) (lf 806232303625043980) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870067985174806694) (lf 7305550241306580729868) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1677910035) (lf 3162443) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607917) (lf 1117002668952191000) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 12617932860) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657969233) (lf 9445732841830971326476) (lf 8657969233) (lf 8657969233))) (node (node (lf 103914386186381) (lf 3252619) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 9298167911833444024360) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 1112510066051481648) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 114359544709146) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008894837821505688) (lf 1144052852273938499) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 1080987069293920352) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 8117206978352254140424) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 8117414153830718210074) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1188963496369373188) (lf 3424553) (lf 8781541995173441486908) (lf 1188963496369373188)) (node (lf 96768634421388) (lf 16644636792) (lf 96768634421388) (lf 96768634421388)) (node (lf 1695949) (lf 1112510063635562508) (lf 1695949) (lf 1695949)) (node (lf 16712081577) (lf 140746884644876) (lf 16712081577) (lf 16712081577))) (node (node (lf 1677910025) (lf 3277145) (lf 1677910025) (lf 1677910025)) (node (lf 1482805) (lf 7084306414808068325404) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 846775146571595802) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 7305604285601620901902) (lf 811091) (lf 811091))) (node (node (lf 52229017165851) (lf 3408255) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 1080969475228827712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 990900775847247923) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615709) (lf 108862657576996) (lf 8389615709) (lf 8389615709))) (node (node (lf 29139809902597) (lf 98966515908636) (lf 29139809902597) (lf 29139809902597)) (node (lf 96716463925156082222497824) (lf 9372063005305799114848) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010214945) (lf 6493947543058389352456) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358969537) (lf 6493992592248802672672) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 8117504229121800667168) (lf 548883)) (node (lf 6912548903) (lf 123156577386536) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933327044768) (lf 806234502379896840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772459235) (lf 8117360100739585015816) (lf 15772459235) (lf 15772459235))) (node (node (lf 147336437276676) (lf 3473717) (lf 8781650099156684619868) (lf 147336437276676)) (node (lf 61027123585039) (lf 900806797093486616) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449747535) (lf 891811142040076302) (lf 7449747535) (lf 7449747535)) (node (lf 13503584177088541540430) (lf 7305649320498383061004) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515687) (lf 864785697729937448) (lf 1515687) (lf 1515687)) (node (lf 1108007568553853078) (lf 1071944679626792992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 8781388847497343172622) (lf 8121131061) (lf 8121131061))) (node (node (lf 8191075032088930599054) (lf 16107266160) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399599773) (lf 9297969756748374245422) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690001951) (lf 1071977664975962163) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 120959567364166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 10920688686960707141640) (lf 13423198254) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 125358554316932) (lf 1071955126732570632) (lf 125358554316932) (lf 125358554316932)) (node (lf 61029808365639) (lf 8191345235418162102280) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 783713206178758790) (lf 3350935) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62125695688745) (lf 900818891721572376) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 12013748250) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 8117459182130410602508) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129505521691) (lf 3342703) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 9150422822457658785832) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 990882085961695268) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8781587005880947834894) (lf 1040503) (lf 1040503))) (node (node (lf 10625756950164884652056) (lf 864783491928686632) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 9298167925027583557696) (lf 4362592303) (lf 4362592303)) (node (lf 122610245099679) (lf 8117197971152999383048) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 7674566195271317061658) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 8117459201921619902512) (lf 9597689991)) (node (lf 12416589993) (lf 126456320278586) (lf 12416589993) (lf 12416589993)) (node (lf 13490512009) (lf 806234502648332300) (lf 13490512009) (lf 13490512009)) (node (lf 15504023721) (lf 8781289767206029213708) (lf 15504023721) (lf 15504023721))) (node (node (lf 5838725143) (lf 3293515) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880044) (lf 8265096191712208519192) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008921229322191048) (lf 13959299123) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577380161132323012656) (lf 90169483231246) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 121506840682637) (lf 3449251) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 1071953475719815216) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 140747824168986) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453062808) (lf 11543969816) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 1117024662405972080) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 84671522357256) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889525313) (lf 8191246166121964421146) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1188972293469052932) (lf 3244331) (lf 8117504250012521594950) (lf 1188972293469052932)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 1112511163147206668) (lf 1794255) (lf 1794255)) (node (lf 1117024664420122792) (lf 6936669403027247153164) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 88520954929289) (lf 3178845) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716797751741530148) (lf 837764099160358940) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7852499029) (lf 1112503467505221658) (lf 7852499029) (lf 7852499029)) (node (lf 2007267) (lf 9445426598155821203470) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615255) (lf 3309953) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 117661167353942) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928845) (lf 1112511167039520838) (lf 123709890928845) (lf 123709890928845)) (node (lf 70926889361469) (lf 130852890460196) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10773348927598900822020) (lf 117658213859356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421873) (lf 9372081032898448162936) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490641) (lf 8781343808202534502408) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224751857) (lf 8191093047033168429088) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 8191345248612301635616) (lf 1138821)) (node (lf 11745419427) (lf 12483657786) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 1112485874110955528) (lf 811075) (lf 811075)) (node (lf 1053968771944571042) (lf 8117414143935113560072) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 918820095354028164) (lf 3424567) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015240155279) (lf 810742501127651352) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 936847138313863182) (lf 5302181903) (lf 5302181903)) (node (lf 132507192090855) (lf 8781388846397831544844) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 87421711769747) (lf 3539303) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466535) (lf 6641611585233067819048) (lf 1466535) (lf 1466535)) (node (lf 5839167513) (lf 1153057305031344160) (lf 5839167513) (lf 5839167513)) (node (lf 7852433461) (lf 8117360104038119899150) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 17046790270) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 1008916279371497518) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364451359) (lf 1153042462899437660) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711701987074490430) (lf 120960238452816) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122437) (lf 3211535) (lf 9445624768634053771300) (lf 1122437)) (node (lf 92919941079177) (lf 138550143057966) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512300269574) (lf 1112467182681440268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208400242012120989734) (lf 9445732839631948070920) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7600842271574514024582) (lf 3522881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369155862660497448) (lf 8486340027006813945880) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1712209) (lf 10738393120) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 8117504218126684389388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477261) (lf 3482023) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 9150449844055423057960) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 1071955128611618852) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 9445723835731228196878) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910173) (lf 109962840268846) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 9298239982621621616704) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 78074452492296) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841393) (lf 6493992588950267789338) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10134610055) (lf 3244321) (lf 8191291214212866113584) (lf 10134610055)) (node (lf 19998818338) (lf 13423345728) (lf 19998818338) (lf 19998818338)) (node (lf 1712329) (lf 792710508217499660) (lf 1712329) (lf 1712329)) (node (lf 15503794345) (lf 90169349013516) (lf 15503794345) (lf 15503794345))) (node (node (lf 14429659287) (lf 3211601) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 8486511163792654336024) (lf 434227) (lf 434227)) (node (lf 1080987069898653896) (lf 14764703795) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363537) (lf 114358739402766) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 990879889489084556) (lf 3219847) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341787) (lf 109963243782196) (lf 4228341787) (lf 4228341787)) (node (lf 68725987057755) (lf 891816092325429308) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 108862389141536) (lf 16980599003) (lf 16980599003))) (node (node (lf 6644080675) (lf 105563317338136) (lf 6644080675) (lf 6644080675)) (node (lf 35738356260913) (lf 9150593984532266614870) (lf 35738356260913) (lf 35738356260913)) (node (lf 8657838173) (lf 103363220307976) (lf 8657838173) (lf 8657838173)) (node (lf 70926620958785) (lf 8191291202118238208026) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 900803497552822404) (lf 3359023) (lf 8191345269503022563398) (lf 900803497552822404)) (node (lf 7449485359) (lf 131956428636256) (lf 7449485359) (lf 7449485359)) (node (lf 1794187) (lf 1112519959240359948) (lf 1794187) (lf 1794187)) (node (lf 1117024664285675688) (lf 8191048000041778364428) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 101165808427158) (lf 3293533) (lf 101165808427158) (lf 101165808427158)) (node (lf 846777897163571364) (lf 1135001674567352348) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 1112519960179884058) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 7305631307199385174030) (lf 2023651) (lf 2023651))) (node (node (lf 88521357582479) (lf 10604339230) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 136352865026168) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1153057307581481030) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 114361021104176) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517413531813) (lf 138548935098396) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171377) (lf 806221308240166920) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 7305631303900850290696) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224555201) (lf 8117360113933724549152) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700960) (lf 8781496943784004911136) (lf 155653)) (node (lf 6641602578041397330052) (lf 117658348077086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695665) (lf 12013600776) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564941984) (lf 6493992579054663139336) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 3211569) (lf 9445804931310846591046) (lf 1155211)) (node (lf 61026184060943) (lf 138553901154406) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432077) (lf 16577052686) (lf 14027432077) (lf 14027432077)) (node (lf 200119438671972) (lf 7674566187574735667212) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 8855392004271011168284) (lf 516153) (lf 516153)) (node (lf 103367511432038389123694614) (lf 891811143248035872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 9445453619753585475598) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 12483387450) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658630518499585720348) (lf 1026943871886327904) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9298167940976811278492) (lf 999913478498795600) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 108864268189756) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335431) (lf 3227913) (lf 9445804910420125663264) (lf 1335431)) (node (lf 1384489) (lf 16107536496) (lf 1384489) (lf 1384489)) (node (lf 15369674957) (lf 1112503466297262088) (lf 15369674957) (lf 15369674957)) (node (lf 1876195) (lf 8191246156226359771144) (lf 1876195) (lf 1876195))) (node (node (lf 25840603750407) (lf 3440955) (lf 25840603750407) (lf 25840603750407)) (node (lf 855780697969049742) (lf 1080958478770372632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 999877190588547086) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 8191147079233580695564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043492070650799079562) (lf 3309933) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1368215) (lf 7084360464600666636328) (lf 1368215) (lf 1368215)) (node (lf 6510256153) (lf 891811143516471332) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 7674737325460087685134) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749209) (lf 783713201077731358) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 1008916280579457088) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658228184424664121374) (lf 5682227753418909384712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 130856648556636) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1006706695) (lf 3162395) (lf 8191345250811324891172) (lf 1006706695)) (node (lf 101716705222821) (lf 123157382692916) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575865450695) (lf 806229005090111500) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503777959) (lf 6051171644292049518604) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3260743) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 963880281621315608) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756686) (lf 16577232932) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202577) (lf 8781641047976964751372) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88521223397517) (lf 3473779) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 1135017068535447592) (lf 12416622761) (lf 12416622761)) (node (lf 14967087323) (lf 990888681219186736) (lf 14967087323) (lf 14967087323)) (node (lf 17249018101) (lf 96767358402586) (lf 17249018101) (lf 17249018101))) (node (node (lf 123708011454621) (lf 1080981567642140758) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 1080981571735781462) (lf 12953575611) (lf 12953575611)) (node (lf 6510338141) (lf 6936615357632695353352) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808577) (lf 8117360110635189665818) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7674737350748855124028) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 15302459492) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 1112497969007476748) (lf 745551) (lf 745551)) (node (lf 16711983273) (lf 120955675049996) (lf 16711983273) (lf 16711983273))) (node (node (lf 14429642887) (lf 3359063) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 774706007795548188) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 15972884590) (lf 14295916691) (lf 14295916691)) (node (lf 16174948529) (lf 6051225688587089690638) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 1080966176693944378) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861204) (lf 936857586157355078) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 140748226822176) (lf 16846250171) (lf 16846250171))) (node (node (lf 1017911383462019235) (lf 138548666662936) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862567457) (lf 9298240000213807661152) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657838161) (lf 130851011411976) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002337) (lf 9445723842328297963546) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286727) (lf 9482770504547611443392) (lf 8191246169420499304480) (lf 286727)) (node (lf 8412526040113556504708) (lf 95668786282536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 1112473779482869768) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 8781388844198808289288) (lf 6913040483) (lf 6913040483))) (node (node (lf 147336437276676) (lf 3375413) (lf 8781650092559614853200) (lf 147336437276676)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 806241099852414990) (lf 1695823) (lf 1695823)) (node (lf 200119438671972) (lf 9445453618654073847820) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 32437673615379) (lf 3375461) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123072213014) (lf 783720904437121064) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951430) (lf 1112503467907874848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 1638467) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 1135043457082949752) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701915) (lf 1112519963803762768) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606779068) (lf 130854501072956) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 729663413244969092) (lf 3178765) (lf 8191147092427720228900) (lf 729663413244969092)) (node (lf 31338833158153) (lf 98967723868206) (lf 31338833158153) (lf 31338833158153)) (node (lf 116561924391044) (lf 1112510063367127048) (lf 116561924391044) (lf 116561924391044)) (node (lf 1876133) (lf 8191291192222633558024) (lf 1876133) (lf 1876133))) (node (node (lf 1216014783430770703) (lf 3195197) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8781505959783715618958) (lf 7084333434206809341976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972615) (lf 1153019920428040206) (lf 14966972615) (lf 14966972615)) (node (lf 131407143362735) (lf 8117414146134136815628) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 9371756729744811786280) (lf 1515577) (lf 1515577)) (node (lf 12691900407449786155032) (lf 936838890433151012) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16443547829) (lf 9445624756539425865742) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293661) (lf 1134993976845107230) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 9298122889031309770816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 6936606350433440595976) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 140753461313646) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543626759) (lf 3326235) (lf 9445804912619148918820) (lf 1543626759)) (node (lf 12416524453) (lf 13423296570) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575865442438) (lf 720652914179440652) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175128805) (lf 7674485122781442850828) (lf 16175128805) (lf 16175128805))) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 1135017067461705752) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 132505178579145) (lf 16577429564) (lf 132505178579145) (lf 132505178579145)) (node (lf 8657969201) (lf 9445804899425009385484) (lf 8657969201) (lf 8657969201))) (node (node (lf 121506572230797) (lf 3375481) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 9371954888128416448552) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 999895880608145456) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 120956614574106) (lf 8389615707) (lf 8389615707))) (node (node (lf 8265006124671624773784) (lf 85772107743256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 1117015866312949856) (lf 12819325103) (lf 12819325103)) (node (lf 6510338129) (lf 8190993954647226564616) (lf 6510338129) (lf 6510338129)) (node (lf 70926889590897) (lf 8781496940485470027802) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1188972292462395396) (lf 3522857) (lf 9445624781828193304636) (lf 1188972292462395396)) (node (lf 103365905588364) (lf 16913072252) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794253) (lf 999876089398845452) (lf 1794253) (lf 1794253)) (node (lf 16174882985) (lf 5903651734897633214476) (lf 16174882985) (lf 16174882985))) (node (node (lf 31338296188937) (lf 3440987) (lf 31338296188937) (lf 31338296188937)) (node (lf 64325524299813) (lf 9150341751067296202780) (lf 64325524299813) (lf 64325524299813)) (node (lf 981902380739747986) (lf 891811142845382682) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 111830139851395718072385586) (lf 7674539167076483022862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165839) (lf 3441023) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126003273486450842) (lf 1116998272247857216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441811996) (lf 990900781685899334) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615677) (lf 114360215797796) (lf 8389615677) (lf 8389615677))) (node (node (lf 55528894308389) (lf 102265050841116) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 9298276037806919712880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123710025212113) (lf 7305604282303086018568) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358904033) (lf 6936714450018637217824) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 548899) (lf 3293443) (lf 8191291205416773091360) (lf 548899)) (node (lf 6912598055) (lf 138549740404776) (lf 6912598055) (lf 6912598055)) (node (lf 9445602263833815416992) (lf 738665113665699848) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789603) (lf 8191147077034557440008) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3522869) (lf 9445732885811436437596) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 8264852997332330070040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 891790799531458574) (lf 5436465167) (lf 5436465167)) (node (lf 13503584177088541540398) (lf 7674584201973245181964) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10404368998033204142098) (lf 3408231) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515671) (lf 109962706878504) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 1071944680231256096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 9445471634152094990350) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191210140627843104918) (lf 16107044931) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021037) (lf 9297996778346138517550) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 1071977669606621276) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 122059079008326) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 8117459195324550135844) (lf 2483134469)) (node (lf 10920724719606218145800) (lf 123156980039726) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 1153019920025387016) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 8781641045777941495816) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 927828394254614662) (lf 3375425) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62126769446959) (lf 8264952076524132401176) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972559) (lf 16577151002) (lf 14966972559) (lf 14966972559)) (node (lf 8855513644349823500462) (lf 8191246158425383026700) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537051025421) (lf 3375473) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 1112510065246175268) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 9445669792535699652622) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516225564) (lf 1116985074618228776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 8190984947447971807240) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 8117288053041151606810) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 8191246178216592326704) (lf 10134560903)) (node (lf 11879653513) (lf 131953878499386) (lf 11879653513) (lf 11879653513)) (node (lf 14027399367) (lf 1112479277309526028) (lf 14027399367) (lf 14027399367)) (node (lf 16712081639) (lf 9445372553860781031436) (lf 16712081639) (lf 16712081639))) (node (node (lf 10268893331) (lf 3342667) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880040) (lf 9150539907251877609496) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080978823360118984) (lf 13960110160) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248952559) (lf 96766553096206) (lf 17248952559) (lf 17248952559))) (node (node (lf 121508719763613) (lf 3473785) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405299277976) (lf 109962841129006) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 1071955129416925232) (lf 16846119067) (lf 16846119067)) (node (lf 8255135803) (lf 90170691190816) (lf 8255135803) (lf 8255135803))) (node (node (lf 1335331) (lf 95667712540696) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 8265105231896812109908) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 87970057289736) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889394241) (lf 8781541976481743814682) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92919001325703) (lf 3260715) (lf 8191291226307494019142) (lf 92919001325703)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (node (lf 1925327) (lf 1071933684510515212) (lf 1925327) (lf 1925327)) (node (lf 1080990369708572840) (lf 7305604284502109274124) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 101715631349897) (lf 3195229) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 864785696924631068) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804051) (lf 990890334647713818) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 6051252710184853962766) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615247) (lf 10201686040) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 123158725492832) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 1071965574978715718) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566557) (lf 140748495257636) (lf 8389566557) (lf 8389566557))) (node (node (lf 95119098552483) (lf 123155772080156) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 98415686901772) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 9445426594857286320136) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304224751841) (lf 8781388857392947822624) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8781641058972081029152) (lf 1204357)) (node (lf 15503515811) (lf 12886310976) (lf 15503515811) (lf 15503515811)) (node (lf 14295867593) (lf 846775145363636232) (lf 14295867593) (lf 14295867593)) (node (lf 1876069) (lf 8781496930589865377800) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3473719) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458762415) (lf 864785696656195608) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 936826795805245454) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 9445471633052583362572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 6862972514117985091624) (lf 1466519) (lf 1466519)) (node (lf 8120967255) (lf 792723697793630244) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 8191147080333092323342) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 1134990678310223896) (lf 1318945) (lf 1318945)) (node (lf 139101174472861) (lf 8855446057362144362542) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 1071978769118249054) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 122059750096976) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 8117504231320823922724) (lf 11074117765)) (node (lf 11342766245) (lf 139649654702126) (lf 11342766245) (lf 11342766245)) (node (lf 12027736546106338197510) (lf 9395658764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911075) (lf 9445804897225986129928) (lf 16040911075) (lf 16040911075))) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 1369155863667154990) (lf 8855274908481676066840) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192783) (lf 16577200160) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521677) (lf 3539313) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825541145) (lf 9298023796645367906344) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 1153019921904435236) (lf 6376087635) (lf 6376087635)) (node (lf 2023655) (lf 8781650056275731136526) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954589) (lf 109964048228416) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 9372026958916594040896) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 5682236760618164142088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841377) (lf 7305649328194964455450) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208351879) (lf 3277089) (lf 8781587024572645507120) (lf 11208351879)) (node (lf 19998916654) (lf 131954281152576) (lf 19998916654) (lf 19998916654)) (node (lf 14027399305) (lf 1112485874379390988) (lf 14027399305) (lf 14027399305)) (node (lf 16712081637) (lf 96766418878476) (lf 16712081637) (lf 16712081637))) (node (node (lf 10671546515) (lf 3244369) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 8855446045267516456984) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 14765416540) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 120955809267726) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 990895282853224602) (lf 3375485) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8254873627) (lf 1008905284121002036) (lf 8254873627) (lf 8254873627)) (node (lf 53332555816989) (lf 990895284127760444) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 114359947362336) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 13423018008) (lf 319523) (lf 319523)) (node (lf 35738356162593) (lf 9371954913417183887446) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321697) (lf 108860778528776) (lf 6510321697) (lf 6510321697)) (node (lf 70926084087873) (lf 8781587012478017601562) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 900812293645844612) (lf 3440943) (lf 8781641079862801956934) (lf 900812293645844612)) (node (lf 26941189316623) (lf 136354475212896) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925259) (lf 1152998479011143692) (lf 1925259) (lf 1925259)) (node (lf 16040943843) (lf 6051252709085342334988) (lf 16040943843) (lf 16040943843))) (node (node (lf 101165338640520) (lf 3342685) (lf 101165338640520) (lf 101165338640520)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151175) (lf 1153019921233346586) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 7674566188674247294990) (lf 2023635) (lf 2023635))) (node (node (lf 122606352326807) (lf 10603749406) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 139651399909502) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 990906273405468723) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 120958090969136) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 95119098552453) (lf 95668115193886) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557105825) (lf 630578722608611336) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345474209) (lf 7674566185375712411656) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956250849) (lf 8191147090228696973344) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171700928) (lf 9445579730438756728864) (lf 286725)) (node (lf 8412526040113757855906) (lf 123155906297886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695649) (lf 9127780360) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 7674584199774221926408) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1171595) (lf 3244337) (lf 8191345275000580702288) (lf 1171595)) (node (lf 3154436111) (lf 136355548954736) (lf 3154436111) (lf 3154436111)) (node (lf 1810637) (lf 806229005224329230) (lf 1810637) (lf 1810637)) (node (lf 24428544100) (lf 8117288045344570212364) (lf 24428544100) (lf 24428544100))) (node (node (lf 50029859676187) (lf 3318163) (lf 50029859676187) (lf 50029859676187)) (node (lf 466983) (lf 8855446047466539712540) (lf 466983) (lf 466983)) (node (lf 122609976631495) (lf 936836688792412192) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 6493992582353198022670) (lf 1859763) (lf 1859763))) (node (node (lf 105014032031887) (lf 12886040640) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126696767516) (lf 1117015864433901664) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9298154428528259072156) (lf 999913474472263760) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664395965) (lf 114361826410556) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204363) (lf 3260681) (lf 7305703376888051138596) (lf 1204363)) (node (lf 22542605918217) (lf 16644407416) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369609349) (lf 990866690986631176) (lf 15369609349) (lf 15369609349)) (node (lf 15369789605) (lf 8781541966586139164680) (lf 15369789605) (lf 15369789605))) (node (node (lf 1215997190170861574) (lf 3506491) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071961176731410598) (lf 1116987275789402136) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966989007) (lf 1112511163281424398) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 8781442889593360089100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539944263818) (lf 3342701) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023591) (lf 8264952085320225423400) (lf 2023591) (lf 2023591)) (node (lf 8120868889) (lf 1112497970618089508) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 8117459183229922230286) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793625) (lf 864777999202385950) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 1117002671636545600) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424395685918) (lf 5903588682303826657288) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824415) (lf 140752253354076) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543577607) (lf 3195163) (lf 8781641061171104284708) (lf 1543577607)) (node (lf 97318121808009) (lf 131953475846196) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350214) (lf 1112473779751305228) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 131407143526599) (lf 6493893502061884063756) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3293511) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 1008916277895102488) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271053890756686) (lf 12013928496) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202545) (lf 9445723834631716569100) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 103914654638235) (lf 3506547) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 1144024267790204968) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 990890336124108848) (lf 14832853203) (lf 14832853203)) (node (lf 17249018041) (lf 103364428267546) (lf 17249018041) (lf 17249018041))) (node (node (lf 123708011454617) (lf 1080987063388209219) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 1117010368754810966) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 7305550239107557474312) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023743073) (lf 8191147086930162090010) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1122313) (lf 3326245) (lf 8117459208518689669180) (lf 1122313)) (node (lf 103915460010125) (lf 15436677222) (lf 103915460010125) (lf 103915460010125)) (node (lf 745539) (lf 936847138179645452) (lf 745539) (lf 745539)) (node (lf 15369576617) (lf 122055186694156) (lf 15369576617) (lf 15369576617))) (node (node (lf 1253401) (lf 3211609) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 17181335680) (lf 14698602707) (lf 14698602707)) (node (lf 141303419117745) (lf 6493947546356924235790) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18144022454295) (lf 3359103) (lf 18144022454295) (lf 18144022454295)) (node (lf 855787295844221082) (lf 1135009372222488634) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839366271999406669852) (lf 936857582130823238) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 96768029491236) (lf 16846119099) (lf 16846119099))) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 70922862534689) (lf 9372026976508780085344) (lf 70922862534689) (lf 70922862534689)) (node (lf 6510223393) (lf 140746616209416) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002305) (lf 8781650062872800903194) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548871) (lf 9482761497348356702400) (lf 8781541979780278698016) (lf 548871)) (node (lf 8412526040113757855876) (lf 102265856147496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545760) (lf 806232303356608520) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778806307) (lf 7305703361494888349704) (lf 6778806307) (lf 6778806307))) (node (node (lf 17985282052) (lf 3391797) (lf 9445732879214366670928) (lf 17985282052)) (node (lf 7449468943) (lf 774704908015468568) (lf 7449468943) (lf 7449468943)) (node (lf 5436465223) (lf 1112485874513608718) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 6493992581253686394892) (lf 1957999) (lf 1957999))) (node (node (lf 50029859659795) (lf 3391845) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515699) (lf 810742502201393192) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 999897534305124384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 8117306060842591354894) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592719) (lf 14362435670) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 1144050656337707128) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690034719) (lf 1153035865829670992) (lf 53332690034719) (lf 53332690034719)) (node (lf 1139548161054572732) (lf 140750105870396) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3195149) (lf 8781442902787499622436) (lf 1089541)) (node (lf 31339370061833) (lf 102266258800686) (lf 31339370061833) (lf 31339370061833)) (node (lf 125358017413252) (lf 999897532694511624) (lf 125358017413252) (lf 125358017413252)) (node (lf 16443547813) (lf 8781587002582412951560) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598982) (lf 3277117) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 8264925054926368129048) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1152999578523328526) (lf 16040714439) (lf 16040714439)) (node (lf 140203773255855) (lf 8781496932788888633356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 18143888236557) (lf 3285391) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 7084387486198430908456) (lf 4362543157) (lf 4362543157)) (node (lf 1549304248956272664) (lf 990882084149420068) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443416757) (lf 8117504219226196017166) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293657) (lf 1144001176099864606) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8855446067257749012544) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 7305541231908302716936) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 6936696432321592819738) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 7305757426680649449520) (lf 2617368583)) (node (lf 11342749833) (lf 123157785346106) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 1112477078286237708) (lf 14027399367) (lf 14027399367)) (node (lf 16711999717) (lf 8117206980551277395980) (lf 16711999717) (lf 16711999717))) (node (node (lf 5838675991) (lf 3244363) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497320616) (lf 1144024266716463128) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 132506252353737) (lf 13289021510) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 84671925010446) (lf 7583965233) (lf 7583965233))) (node (node (lf 121508719730843) (lf 3408249) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711688377) (lf 9298275998224501112872) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 999895882286219312) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 122056126218266) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880453079196) (lf 86871619387416) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 1135030264822464608) (lf 12819325087) (lf 12819325087)) (node (lf 8657838175) (lf 8781289765007005958152) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590849) (lf 7674737332057157451802) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740061028098481635332) (lf 3162411) (lf 8781641074365243818044) (lf 9740061028098481635332)) (node (lf 103365704188044) (lf 17047289982) (lf 103365704188044) (lf 103365704188044)) (node (lf 1925325) (lf 999897532962947084) (lf 1925325) (lf 1925325)) (node (lf 16711753897) (lf 6051225687487578062860) (lf 16711753897) (lf 16711753897))) (node (node (lf 2214797321) (lf 3490139) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 9297915703657241051164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 936847139119169562) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8117261024846317568014) (lf 2023669) (lf 2023669))) (node (node (lf 52228882915343) (lf 3473791) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 1135012670757371968) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 990900777659367494) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067549) (lf 120957285662756) (lf 8658067549) (lf 8658067549))) (node (node (lf 10773132748219717271556) (lf 105563585773596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 96718788228421268288241696) (lf 9372063014101892137072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345490653) (lf 7674539163777948139528) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904001) (lf 7305649331493499338784) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 8781587015776552484896) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 11678351406) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 1112479277041090568) (lf 581699) (lf 581699)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 3359031) (lf 9445804943405474496604) (lf 112711552966797)) (node (lf 97318524477583) (lf 6862945483724127797272) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1112497969141694478) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143398363182) (lf 8117306059743079727116) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10404369013426501156891) (lf 3424615) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023609) (lf 1008900885806055464) (lf 2023609) (lf 2023609)) (node (lf 6510272597) (lf 1153009474127421472) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 7305703364793423233038) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104910) (lf 16644137080) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021021) (lf 9298023799943902789678) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364451415) (lf 1071977665580089436) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634747966) (lf 130855172161606) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 8191246171619522560036) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 131953073193006) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 56630687948871) (lf 806222408020246540) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 9445723832432693313544) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 927837190347636870) (lf 3408193) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446953) (lf 900822190256504856) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714383) (lf 10737836064) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762365821102) (lf 8781541968785162420236) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129237069837) (lf 3441009) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 9371783751342576058408) (lf 4362543145) (lf 4362543145)) (node (lf 6241869907) (lf 999897534573559844) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 8191345238716696985614) (lf 974935) (lf 974935))) (node (node (lf 10625756967207516225560) (lf 1134999473396146216) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523358271) (lf 9298194946625347829824) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 8781280757807751200776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 8781370839695903424538) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3178785) (lf 8781541988576371720240) (lf 11208302727)) (node (lf 12416524425) (lf 138550948364346) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 792710503654096908) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175128745) (lf 84671790792716) (lf 16175128745) (lf 16175128745))) (node (node (lf 10671562903) (lf 3440975) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 8265105198911463276568) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898670284) (lf 13959618640) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194321) (lf 103363622961166) (lf 16175194321) (lf 16175194321))) (node (node (lf 121508719730829) (lf 3539321) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 837768498280611892) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1071953476324278320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 96767761055776) (lf 17114833147) (lf 17114833147))) (node (node (lf 2617548835) (lf 98966247473176) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 9150548947436481200212) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329633) (lf 90169080578056) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926621089889) (lf 9445624763136495632410) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 92919001325701) (lf 3309867) (lf 8781587036667273412678) (lf 92919001325701)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (node (lf 1695883) (lf 1071955127001006092) (lf 1695883) (lf 1695883)) (node (lf 1117019166727536808) (lf 7674539165976971395084) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 828750302635278472) (lf 3244381) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702591025317) (lf 1008900885000749084) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 999897533902471194) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 6493974567954688507918) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282395) (lf 10470121500) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 125357748748388) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 1153030368271532102) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389369917) (lf 103365904662576) (lf 8389369917) (lf 8389369917))) (node (node (lf 99517413499043) (lf 131951865233436) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 108863664611398) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490593) (lf 6493974564656153624584) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224686305) (lf 7305703374689027883040) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 9445723845626832846880) (lf 1335429)) (node (lf 11745419399) (lf 1638572) (lf 11745419399) (lf 11745419399)) (node (lf 15369609417) (lf 891811141637423112) (lf 15369609417) (lf 15369609417)) (node (lf 6778806309) (lf 9445579717244617195528) (lf 6778806309) (lf 6778806309))) (node (node (lf 918828892453707914) (lf 3522871) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403519221903) (lf 109962706747416) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 1112503466699915278) (lf 6375989263) (lf 6375989263)) (node (lf 132507192090799) (lf 7305703363693911605260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407194837147) (lf 3195245) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 7084333443002902364200) (lf 1564839) (lf 1564839)) (node (lf 6510272537) (lf 792723702357032996) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 8781442890692871716878) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022470681) (lf 864776899690758172) (lf 18144022470681) (lf 18144022470681)) (node (lf 103915996946589) (lf 9150593962542034059310) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364353055) (lf 1153052358504087662) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358985951) (lf 130855843250256) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1155205) (lf 3260687) (lf 8191291207615796346916) (lf 1155205)) (node (lf 97318121824393) (lf 102266661453876) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504384708614) (lf 12013633548) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007367) (lf 78074720927756) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (node (lf 1369155863667154984) (lf 9150422813661565763608) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513271053890756686) (lf 11006271524) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8657969263) (lf 8781587004781436207116) (lf 8657969263) (lf 8657969263))) (node (node (lf 51131384602653) (lf 3359091) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639529) (lf 9371810772940340330536) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 891811144321777712) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 9445732842930482954254) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954585) (lf 1008911878976176192) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 9298276011418640646208) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 5903597689503081414664) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841345) (lf 7674584209669826576410) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355835527) (lf 3326241) (lf 8191345257408394657840) (lf 13355835527)) (node (lf 19998916642) (lf 138551351017536) (lf 19998916642) (lf 19998916642)) (node (lf 1646729) (lf 891789696731340812) (lf 1646729) (lf 1646729)) (node (lf 16175112393) (lf 103363488743436) (lf 16175112393) (lf 16175112393))) (node (node (lf 14429642899) (lf 3260753) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 9150593950447406153752) (lf 417827) (lf 417827)) (node (lf 6107586579) (lf 14899634270) (lf 6107586579) (lf 6107586579)) (node (lf 132507191877809) (lf 122055320911886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414157133615939724) (lf 3391869) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 94905178124558541550665754) (lf 1135006073687605300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 1112510066856788028) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816747) (lf 120957017227296) (lf 17114816747) (lf 17114816747))) (node (node (lf 811043) (lf 117657945423896) (lf 811043) (lf 811043)) (node (lf 35738222010401) (lf 9372026971011221946454) (lf 35738222010401) (lf 35738222010401)) (node (lf 70925010313297) (lf 114358336749576) (lf 70925010313297) (lf 70925010313297)) (node (lf 116061638510497148659695712) (lf 9445669799132769419290) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 7379454317793297612932) (lf 3457327) (lf 9445723866517553774662) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 138553498501216) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053962173398220938) (lf 1153019920293822476) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 16846282987) (lf 6493974566855176880140) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278472) (lf 3162463) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675520925874) (lf 8486367050803601473564) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376054855) (lf 792721498770374688) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 8117288046444081840142) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282383) (lf 1409163) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1008922876307046484) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 990906279244038224) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067049149) (lf 122057602613296) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 1112466082901360648) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345375905) (lf 8117288043145546956808) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956250817) (lf 8781442900588476366880) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171569856) (lf 7674737335355692335136) (lf 548869)) (node (lf 8412490009117514285188) (lf 139648580960286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197630113) (lf 16577003528) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564843680) (lf 8117306057544056471560) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1269899) (lf 3309873) (lf 8781641085360360095824) (lf 1269899)) (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (node (lf 1679501) (lf 806232303759261710) (lf 1679501) (lf 1679501)) (node (lf 24428642416) (lf 8191075021639542636556) (lf 24428642416) (lf 24428642416))) (node (node (lf 32437539397651) (lf 3342687) (lf 32437539397651) (lf 32437539397651)) (node (lf 516135) (lf 9297915704756752678942) (lf 516135) (lf 516135)) (node (lf 122609976631447) (lf 936847139521822752) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 6936714440123032567822) (lf 1728691) (lf 1728691))) (node (node (lf 122606218076303) (lf 12885450816) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658900736126696718364) (lf 1135030262943416416) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1826911) (lf 1112511167710609488) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 120958896275516) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335435) (lf 3293449) (lf 7674638258362913259556) (lf 1335435)) (node (lf 26940786663433) (lf 16912842876) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369674885) (lf 990890333439754248) (lf 15369674885) (lf 15369674885)) (node (lf 15369789605) (lf 9445624753240890982408) (lf 15369789605) (lf 15369789605))) (node (node (lf 1216014782356905990) (lf 3522875) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071953480082833550) (lf 1135001674298916888) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040730831) (lf 1071955127135223822) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 9445525676248111906828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618171440365453450) (lf 3162479) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023575) (lf 9150395800859894513704) (lf 2023575) (lf 2023575)) (node (lf 8120967193) (lf 936838887815667748) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 8191246159524894654478) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293663) (lf 1008893187278503966) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 1135017070146060352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862875) (lf 6051162634893771505672) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824383) (lf 130856782774366) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617319431) (lf 3277083) (lf 9445723847825856102436) (lf 2617319431)) (node (lf 11879653541) (lf 138550545711156) (lf 11879653541) (lf 11879653541)) (node (lf 1035941177416278150) (lf 720652909616037900) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143297191) (lf 6936615359831718608908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 945853788618670227) (lf 3342663) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030833321) (lf 1080973871933161496) (lf 132503030833321) (lf 132503030833321)) (node (lf 184725470445649) (lf 16577331248) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856716849) (lf 8781650055176219508748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506840682651) (lf 3539315) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 9150593959243499175976) (lf 16711622837) (lf 16711622837)) (node (lf 16846135515) (lf 990888683031461936) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 108861986488346) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 864779649745649816) (lf 1135030260728823904) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 1144031966519083094) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 7674485120582419595272) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023743041) (lf 8781442897289941483546) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9740061028098481635332) (lf 3375401) (lf 8191246184813662093372) (lf 9740061028098481635332)) (node (lf 103365905588388) (lf 16107765872) (lf 103365905588388) (lf 103365905588388)) (node (lf 181425459019842) (lf 990890333708189708) (lf 181425459019842) (lf 181425459019842)) (node (lf 16712081609) (lf 130851279847436) (lf 16712081609) (lf 16712081609))) (node (node (lf 18143619768329) (lf 3227993) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 6862945485923151052828) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 806234503587856410) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731607728) (lf 6936669404126758780942) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18144022454287) (lf 3383707) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004373065261234) (lf 109964049088576) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441861148) (lf 1112503470458011718) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 55528088969251) (lf 11544002588) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862469153) (lf 9298276029010826690656) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657838113) (lf 5903651732698609958920) (lf 8657838113) (lf 8657838113)) (node (lf 141304358969585) (lf 9445732849527552720922) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 9445624766435030515744) (lf 286739)) (node (lf 3154452519) (lf 13423149096) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595480224) (lf 738665109102297096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 7674638242969750470664) (lf 15504023779) (lf 15504023779))) (node (node (lf 17985404941) (lf 3424565) (lf 9445804936808404729936) (lf 17985404941)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376005711) (lf 1112492471583473678) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897071) (lf 6936714439023520940044) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564857) (lf 837764099965665320) (lf 1564857) (lf 1564857)) (node (lf 1108003719927611542) (lf 1112511164489383968) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 8191093037137563779086) (lf 8121131109) (lf 8121131109))) (node (node (lf 7010483411371519295630) (lf 15033524320) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 1144052855360962684) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 999920075568562268) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204125884) (lf 114362497499206) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 872488965) (lf 3244301) (lf 7305757420083579682852) (lf 872488965)) (node (lf 10920724719606218145828) (lf 105564793733166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125358554284164) (lf 1112511162878771208) (lf 125358554284164) (lf 125358554284164)) (node (lf 1892455) (lf 9445669789237164769288) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3309885) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 6862999526919656341528) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893165199) (lf 10335182874) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017742) (lf 7674737324360576057356) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537319477275) (lf 3309935) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 8264979106917989695528) (lf 3825639465) (lf 3825639465)) (node (lf 1549304248956256280) (lf 990890335318802468) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 991351) (lf 8191291195521168441358) (lf 991351) (lf 991351))) (node (node (lf 10625612834976808796184) (lf 837761894164414504) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 9150593972437638709312) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 7674476113383164837896) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 7305631313796454940698) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 7674737344151785357360) (lf 4764852231)) (node (lf 101716705222793) (lf 125356808634426) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646791) (lf 738667308125552652) (lf 1646791) (lf 1646791)) (node (lf 15504023753) (lf 8190993956846249820172) (lf 15504023753) (lf 15504023753))) (node (node (lf 2080563219) (lf 3260747) (lf 2080563219) (lf 2080563219)) (node (lf 1080961229026328744) (lf 7896161310237346398232) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855446076609906966728) (lf 16577511494) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926083956785) (lf 87970459942926) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 103914654638221) (lf 3424633) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 9372062974519473537064) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 1112511165563125808) (lf 14967070875) (lf 14967070875)) (node (lf 8523833435) (lf 130852219371546) (lf 8523833435) (lf 8523833435))) (node (node (lf 1008911880453079192) (lf 92369177608216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 1144037464077221984) (lf 17114325179) (lf 17114325179)) (node (lf 6510338081) (lf 9445372551661757775880) (lf 6510338081) (lf 6510338081)) (node (lf 70926889525345) (lf 8117459189826991996954) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1188972293469052934) (lf 3195179) (lf 9445804925813288452156) (lf 1188972293469052934)) (node (lf 846773498580074636) (lf 123159664394326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679499) (lf 999876091076919308) (lf 1679499) (lf 1679499)) (node (lf 1117024664420122824) (lf 6493947545257412608012) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 3825410057) (lf 3539291) (lf 3825410057) (lf 3825410057)) (node (lf 11363716799950966136882) (lf 810742501396086812) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820755) (lf 936833392875012122) (lf 6241820755) (lf 6241820755)) (node (lf 2056437) (lf 8191048001141289992206) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550798358) (lf 3211649) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 1144019870012129344) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733455517) (lf 999907980940656710) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067517) (lf 122056797306916) (lf 8658067517) (lf 8658067517))) (node (node (lf 10773348921001831055364) (lf 116558702215196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 96718788228421268019740704) (lf 9372081028500401651824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123710025212065) (lf 8191047997842755108872) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358772929) (lf 8117306070738196004896) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9445669802431304302624) (lf 1106053)) (node (lf 15503532199) (lf 12081004596) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 806241099449761800) (lf 680003) (lf 680003)) (node (lf 15772442787) (lf 7305757404690416893960) (lf 15772442787) (lf 15772442787))) (node (node (lf 774704907278172292) (lf 3408183) (lf 9445804944504986124382) (lf 774704907278172292)) (node (lf 131403519221927) (lf 900812294651707416) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 936826793187762190) (lf 7449731143) (lf 7449731143)) (node (lf 13503584177088541343790) (lf 8191093036038052151308) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10404369013426366930962) (lf 3457383) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564851) (lf 1144008874627416104) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 1153019921635999776) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 7674638246268285353998) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843072142) (lf 16912572540) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557073053) (lf 963880283097710638) (lf 106115557073053) (lf 106115557073053)) (node (lf 52232909938719) (lf 1112519964609069148) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634616894) (lf 140750776959046) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 8781541981979301953572) (lf 11074084997)) (node (lf 97318121824421) (lf 136351119769646) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504854511682) (lf 639588120886624268) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13208400238163494748198) (lf 8781650052977196253192) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 927837191354310794) (lf 3440961) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11216124835161333678120) (lf 8412553050711841521688) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8781650092566125265038) (lf 12013797408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 9445624755439914237964) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51131384569883) (lf 3457393) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543129) (lf 8265006128515753967656) (lf 4362543129) (lf 4362543129)) (node (lf 8255152219) (lf 1112511164757819428) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 8781641049076476379150) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516209176) (lf 138550008840259) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341807) (lf 9150666030031676768320) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 9445363544462503018504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 9445453626350655242266) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355786375) (lf 3211553) (lf 8117504237917893689392) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 806241099718197260) (lf 13490512009) (lf 13490512009)) (node (lf 16711999657) (lf 87970325725196) (lf 16711999657) (lf 16711999657))) (node (node (lf 10268893319) (lf 3178833) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 9150548914451132366872) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 16577593424) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194289) (lf 108861181181966) (lf 16175194289) (lf 16175194289))) (node (node (lf 846764701413228684) (lf 3187075) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4094124059) (lf 864790096044884020) (lf 4094124059) (lf 4094124059)) (node (lf 1810525) (lf 891816085010481203) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 103364830920736) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 102264782405656) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 96766150443016) (lf 6510321745) (lf 6510321745)) (node (lf 70926621089857) (lf 8117504225823265783834) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 756688309476966532) (lf 3326251) (lf 9445669823322025230406) (lf 756688309476966532)) (node (lf 3288719375) (lf 125359358771296) (lf 3288719375) (lf 3288719375)) (node (lf 1925339) (lf 1071933685114978316) (lf 1925339) (lf 1925339)) (node (lf 1117024664419893416) (lf 8117261023746805940236) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 87971199107208) (lf 3277149) (lf 87971199107208) (lf 87971199107208)) (node (lf 134702859460773) (lf 1080958479038808092) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 1071955127940530202) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 6936696425724523053070) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326811) (lf 10469531676) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 131954818515056) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890863261) (lf 1153030364848906310) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658288700) (lf 108863462883376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744801) (lf 630578718045208584) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474257) (lf 6936696422425988169736) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224686273) (lf 7674638256163890004000) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 8781650066171335786528) (lf 1138823)) (node (lf 15503581351) (lf 14362706006) (lf 15503581351) (lf 15503581351)) (node (lf 13758963845) (lf 1112497968739041288) (lf 13758963845) (lf 13758963845)) (node (lf 7852564517) (lf 7674737322161552801800) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3359035) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 954857689203769368) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 990890333842407438) (lf 7449731087) (lf 7449731087)) (node (lf 132507192058031) (lf 7674638245168773726220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102814874558611) (lf 3244397) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 9297942731852075089960) (lf 1564823) (lf 1564823)) (node (lf 8120885273) (lf 1112485875990003748) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 7305757407988951777294) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342749213) (lf 1134992877333479452) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971885) (lf 9298167915131978907694) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424664186958) (lf 5239505895649074839560) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887647) (lf 140751448047696) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1351813) (lf 3293455) (lf 8781587017975575740452) (lf 1351813)) (node (lf 11879653543) (lf 105565196386356) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 9396215820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 5682236762817187397644) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570256915) (lf 3211591) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 9297996766251510611992) (lf 132503030849709) (lf 132503030849709)) (node (lf 184724396580942) (lf 12013830180) (lf 184724396580942) (lf 184724396580942)) (node (lf 7584211025) (lf 9445669791436188024844) (lf 7584211025) (lf 7584211025))) (node (node (lf 51131384569869) (lf 3391859) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639513) (lf 963880282695057448) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 1112497971423395888) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 87971265249306) (lf 2039929) (lf 2039929))) (node (node (lf 106113677893785) (lf 1135012668542779456) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 9372062987713613070400) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 6051171642093026263048) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808625) (lf 8191093043734633545754) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 8781641067768174051376) (lf 13355901063)) (node (lf 103915728511141) (lf 14362935382) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 891811141905858572) (lf 14027399305) (lf 14027399305)) (node (lf 16175112361) (lf 108861046964236) (lf 16175112361) (lf 16175112361))) (node (node (lf 10671546503) (lf 3293521) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 9298167903037351002136) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 15972810803) (lf 14430150867) (lf 14430150867)) (node (lf 17248952529) (lf 130851414065166) (lf 17248952529) (lf 17248952529))) (node (node (lf 990895282651873420) (lf 3416479) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105016045559963) (lf 864793394579767354) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 1071960077420576828) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 122056528871456) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 123155503644696) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 9298194964217533874272) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332555735073) (lf 120955406614536) (lf 53332555735073) (lf 53332555735073)) (node (lf 116061638510497148122693696) (lf 8191345245313766752282) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 900812294652502150) (lf 3522863) (lf 8781650087062056714310) (lf 900812294652502150)) (node (lf 34637904994319) (lf 139653010145376) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712333) (lf 1152998479011700748) (lf 1712333) (lf 1712333)) (node (lf 137454927306978) (lf 6936696424625011425292) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 101165808427144) (lf 3211615) (lf 101165808427144) (lf 101165808427144)) (node (lf 1098979476296319140) (lf 8855301932278463594524) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839052823) (lf 792721503333777440) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 8191075022739054264334) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326799) (lf 12080734260) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311901) (lf 1117009267364134996) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344076) (lf 990906275217506384) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719069) (lf 130853695766576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413499013) (lf 105563719991326) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728417) (lf 806222407751811080) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153045214564942032) (lf 8781370829800298774536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303956119745) (lf 7305757417884556427296) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p39698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65400c819b010e020c0cf87e3034626fc4cd89a483473e0400c847908ea26748aa85bf13321f0c39e81a3132a455c4cb499d935a26ac3e189a90e6e455c0d147e3833e3e040ca847908ea16ec8aa89a7134a1f244d6419f832a11e423a913d0336021c0418fc3033e17b40ac435da2360bba0cad13f0032066c1ae912b032a265c3f19136832b066c1ae912b003206543f185f122aa26aa0cac019132e3e0439c9157032a44c44ca499ba2aa44dc2f5893d02b226720cac0190336021c04289bd0fc21fac4df89c7034e266c0ca89aaa27f0d740cd912b034626124dec19b137a44ac00c899722b244de0cd91370c1126f67c085e7227e26f28abc351219d44f62dd8fc2931b021c04283c701c2063a1aed13f130906a61e487ed082100660d4898f06ba00644c6897280333f0c1ae81a9033600627e1c19b010e02140c89156931b02140cd8087034a25e41e3818f01c214744c640198696006407c4ad18b0624f200cc0270032007c23a80d915a10d760d4819b131e261489e81ad22b625cc06a80f883530d740d4898486bb3f0c1ae819b22c245ac2078975072e25f28b5c19d12e545861ae819b22c2459e208831f01f145861ae8f81069a0d2c7e19155132a25cc3db89990b56454e28f898c9f87459c4bc435d83520d744c2493d810e020c8b08e6f0fdf04ec7e1435d8ffe1fbc3da91670336021c0418979133226548a991550e620f043a4870d0bda1e5c4b2896912ce257c4ad88a122d6057449e897513060de416d810306b945ae1b6877712fa0e5c1c48975130604c48b4c2db06b9459e0d4819b010e02140c885ad22ce26344c283c70ffe063c4ca80d50a3e25ca8b3c19b035245244c2515b810e02148a8c313061e063a8a4c087010a45220d4c19b03523e043de9151225626628a8d15b12f106a63da915b22a2066c0438083010a25e489581910b0e2664398874922ca0ed43cb897312ca06a419b896712ea22cc0ae836d07d54596043819b010a03540c79163861e03e28b0c12d02623a828afc8b322bb259c4b2515ba2a20f5c0cd80870106058c0ac819ea2b313344c45151a2a217b47c087d10f9a26444ca8667131145468a8915792f24556043808522a63f140b38f1aa2a7021c042816902d63b928a8c19b010e021489581910bda3e043de8998a29f14f40b68112a29b0c7c208514b8116000c0895149878e1044189818ea28f42c4415514581c2450e26f850ea28323044a4883aa27f066c04380270032007c23a8085227a06442d983d5031e2b444c781ad12e544f64bc81a7131d068e4bc81a312e5223e4a8888ea277259c44f499b938e06b44cd513987a20a8a89bc579033f25d40cf8978a26b26144ca87c31331206640c888d05dd44ce89282eea1871c8c3c3489387a61aca117c22f0616430c433481b9036224a177c2d905dd44c64c287d71321067e0cf8984a22315e40e1808701064442897c16d1e7d44b64b3894aa257021c04285af032144a645b894f92a2253a180c2e1060124f604382e31279449e3aa8788a24b44644a6419581aa0f540c7419183220c7c0ca512383624486416911f92b2215a88ecf45026a3e1a45cc81b117124f61e18364922f24e448b481d903a24f4375511b916a44664af888ca22f1d843d74895903a22541855115916e21a64a88868926f24e449b511382763cfa888c39b02b9443e39582fea21b04d40968f5c85f70b8417d42ff85c20bfa54fc1530f11238e4b388e285531d543d642a7854e0c741544521954a148454f510b81b203ea110c1df04411e3e2a4812285f30b8417c478b8f1e1bbc3c54ae995d22c8c1ba8b2ca2131cf406c84df0a19441e1718364a20b1c943c65103876244061f790ff8616430c45944138dde1bfc27b40ff88263ce42eb8f3281ef03fc18980f68827178c2ec8f2c881f104c187840e97cb2ecc5f287d717d12fae5db8beb0f7a2fb287ec151007a026287dc40307ea0ca2850c03d214121ee149830b10f6254444c50f9810600f4243809a95a72b4c18f87b095af0d241a781ce95ab098404d487d8e620efc3cc829312da24e443e4ad38e72143437f87aa95a3035406985b708f200aa28acad115a62b5c28a8adc95a32b3c56a851715a12b3e28d8521159d43de04280b4a1eb17cc2de50f381c216cc1ea850d0dfe1eba878c03321df0234876c2b921d720b44ac8882842f021405980b500f601e407083d1069e085a855c083215543a64ab886c902f205c46350e79062439649688f6902b205443a4863920a218a871c54b0e1143864ac886ea1bf0a0c05450dd815242be857886ea1b712a426950d98a9e11f2854c0332152023286bc4a70daa134a86ac7750d11434e114804900d5434613c8258a19f1c6c3a350cd80460074865c25300f543264af893e917b255c45e50c790be256441050c58d821a12861c96711294306122807aa17f21b44ab882aa17b013c05450bb849a01ea85cc4a709a542de41590b592ae20da859c0f1065142c64ab8842a15f256441c50ad9246241441950ab8906026a854c1ef105e21864a4886089b312a405a44d789ae11a426c50a789621ada10bc73b042e0ca2852c3cf0ec20da2851c4b501714286243842ca13f0d2c0df80f8a13b087c324509b81b2143284cc251047e0ca231ac32d06de0faa0fdc60b0c6907ce0f981fb0055) (ReplayFast.packedGroup 6 0xf7c156910706ae29245298a550fee103a8c2d1f902c6118c34391b3230947e68fc91bf87be122c3438085237e24728fcd1f3010a18e424590070d0e120c48e80b712b209c444182bb07c2403c36f85f109a947ce8f98f8323ef397c09c8f58a3e747cc8ad8ea8a3e7021431c915907be47cc0b1915b1d5e1a1c48e895910ae220c0d782bb04e203b46d6805109b147ce8ac83df010a122c8ca91f312b2220c15d8271017200848ad8e730a9e04a4343835512420e148fac92d115947ce8ac83df23e31a1c490892d115a47be1ab8384a2b31a1c8ac8e809aef22c441a46398c72124c76b4a8b82c62a2a31cc639091e35dc0bf8f929aef3e0c6bb91ed891e3e4a8f5c6d30f361ad28f4c0ed035d479e496885a9bd702142458deb0d0e014448e80b512b209c48f2c8830575478643689571101475e34391cb1ce645847e751cb88c646ce8bd891aa35725644794d778c721a1c0c38921125a22b47ac83df1aee04bc7a34d77870a0d5c7a34c1f802e008c8d24a8b8bca06ca31cc4930922123c2458463235618e47948f271e563c7c8dd879f0d0e3c94490892d11ee2a2c77c85f50b76153c77481370bae159a545c463236518e67c18085092246ac247848b239646b431c8e231c4a307c71385f50f3e16ec2dc854b01662a0e02c850e8c73472c0428491091e122c31c91e120fe1a1c8d3891b123a3acc4ab895910da220c05b82710576096c1b883570da63f440a189f48c73124424791ab23ae021424590831aee1e2c343891d016e2a1c4ac82710d3e1a8c4418a8315160aec15c82110c720ed43cc91e3922a25444b551e18922472c042848b0bea02cc02c8f950f3e16ec8efc5b923bb152c8edc73d0a1d47661ab8a54a3af122c8e891d323aa46ec8d38eb2a3ab469c75b51d3a34e3ad28e8c0852336005c05951cba3961a1c48e895911b2473e2f284c6a38f0aec13891c6a367177c8d951cd924243942b351cb892246ac247848b201e1a1c805900d0f3e246c48e895712b221b446c91cb0b76170426351cb8916123c8058491201a1e7c23b854f1f5e47268e291c78da61ad28e2c27123870d5c12d51c18a8616ea8dfc95911060aec13880b6a377150c3cf91baa37b150c8ddc5ed0b7546de2f791b6a37317a426351b7891205442a185bb0b02160c3d291b58e4a1e228d0c083234146ce09e8566a363121c01e91af8c5610b28d6c085234146ae343891d12b246a646c91a2a34f00bc8b351a5870e0ba41358202a347178c26351a180a202ca8cfc139011d46762bc8a5ca3371224042919982a202628cbc69b0dcd465648e8686a32700bc0465191898e0af48c7d12b11bd463639e87390b7d4626235846922df1cf439c85b4a2db0d5c80151358dae1aca07fc5e5090a45b424984b901fe44d424285d7231245b4237846900ba45bc2f1901ca313175c8c4518b85d208228c4d16d091a12142f1907ca30700bc035516da26a45b48c15187a2c23a028c1c5d7230546160bf81871f5d460e242848d0922124c2e0846b08d241ec792879f0b7605fc2f29008908f24b442351818db61ad28bfc08f22fb20ac8bdc957108645e61ab8114a2e31e7c2dd516da26a124424985d722e245b43cf91748f0300e403e477b8ef61e04384517380ae11442235171a2e201748b9517783ca09a28bac46d08d21b4c31f86aea2e711a4898517180ba124489a85d708de11a424285e5203645be0bf80b2a2db121479b516b843e0a928a5c91b1246255c48288431066452a8b3d1530119459612f82caa2c31dd409f915b8d0e4566856808ea2af26ac47c440587ee1014194515585ce0b940155153a15a1a1a89ec22903d944de2eb85e5203144d62428469226e44d489e805d226145260798078a27f175c760513d891e124c2eb8f34a26f123424785d720f144d624784910bae4242898c63f089e111a896c357143144ae4828886a22f05fc2db511191c223ec25f84630ac9433e86791110b96175c8495111a19e42242e1908ca19f17342f185d921093f0e03d8079069e03e2568c17902fa0ca24e3c039085926fe10881fa937b177c26349ada15a1a124d5c905124526a601f842e8b7b0d3c07e45b98b7a11c42dc46a188e611dc2db469b8d421a6c23e49a781ba14324d2c739079e445a3d7c7390f5d267e1c9875b0f112676170834505f90806100826686cb0b8c1b2499b8db213524ccc1d72151265e4ab881e931b1b7c26a49759cfa04d47fc419986260c3c0cc49738bde160a49ec04311a702344168959104201a244fc8d308cd213604687f9897e1d1e41a88b111c10d961e6836487371cdc3a34141913e259c4268140833b01ac0cac9491045006600c8997033a06540cd839b0ff2103a0cec19d032a066c4b9893d0ff31fe40ca819b0fca26347e149738ff2006423c846f15a2267a3fcc019132e06740ca819b0ff224f68a48978833b06540cd9155133225d40d0819d127a263c4b985ed0696459a4ccd155032a00644cc819b131a265c1cd87e5081d26660ca80192222265a4c6c47908ea16ec4c685b492cb44b44b241a39072067e4ac891c832b06540cf81a30336021c0428479032211d42da80e122b6263c4c281ad01f225ca0d1c019132e068c0cf8087033602140c885ad22b606544cc8f810fe626548a9897293331ed489a87e38e6e433a0d1d165033f)) (q (ReplayFast.packedGroup 6 0x28a61358b68894312847c146398a8646ec89385ba8b3b12042fc84d08943167476b849d1f26128431c8a290906122c2f984d5094228a431c859d1dae4654241849f1f2a1b643c58a2701060ab4133803b0132050c343849f123a2564441827705760f8490a8fd4a32b120c04182ad02a2481a31cc6391f1d389e0a1854f024937162fa9170945312842ce863909163e3c6e28ed7093e12748ca922714511ea63d485ba94530ab41358e2712fa288c5138a1b0f6a1e2c24085f909a228843338a250f8228a43aa869b0792150c3d752278c7216747c78ed7093a122c1f08e26a44b458483c52219d6e458483e51958916474c835c4810bf2418e22d84d09c4f0ab4135897d1446289c71386d921021e2c13b8543090228547d7c69d08f9389e15682a704ee28526e2c59d232a256444192210c7216742508f8f1b8a127483585f3093e418c8ca895910723ebc24583d707c2389c36c920309aa058c23680a504e2487a910d2210575488e6d691611c41488613b8dc49f5f00040218fae96c709ac8838b62a43f1b6490ec79f0d69486e36c921784d62bda901c6d90f3e46ec8acc8090b76202c3ac900f8e361e327d7d1671b59371672491a71b89128625083df0b3a3b5c13b9204906f1d6c1b344a1894204ac8ac80830b3a18e48038ef90d0e120c48d891d12ae256441b886d11063ebc6fc8c93806a0262250d15919260f7c2ce8639201e1a1c48e892112b224b442b8883115a23dc15e8385070e0cbc13b921909060f7c041846306ae3ba425080350132052c79291fb8bb6159a807c3df2409324e8ac859d0c72401c77c86870906127c48e8921201a2564496888311ee480c80783e1242d128690c83b705b6083c6498dc504f23ca436a84a11e4e23562e780ed036d1286241848b0b0e128446a895111320c2c07391fb036d486613b8f229f5f3ebc90bc27705753ebe021849d2016127c80683e1201e1e7c2f8849d2016122c13b91c3014a3ebc0b1854f0b7545668fb859d22b20f7c8ca895911060aec3438923120a20cc04782771c9146960a191a5013148568e18e170d0d22ae4ac88aaa4272ccc1b78b28932f01b44cb886ca4230d2c204520b86ae470c1c2886d12ae22a28e5c5c70acd452e231914a9c2f43a448d459d9f06385c0428639055a482c2ce51bf9f2a126c7c951a588d6048a2cec59d0d0d3f462fe899a8b3b167470b86391fa2058c0bf8173237e120c48e89591106469424180850f6a0f8415d827109b2005c8cd80990f1606e452e51a58916469424d91cb1f2e47562fe84d4a3973e5436c8f96a34b122c8d251bf88c63f348d9d1b30d0d3f4631c8e170b3a021424591d1016e09c47c784830d0e118c48e892112b224b444188f705760f847e885c10bfa159c83e4fd189163f4426a51a5a10217f44c64fd18dbe3e5a70bcf830b3a18e470b812b23aa46948df81731fa2126c8e58f47091604dc0998eb123e712042fc91d78daa13528e5ceb502663f4a7e8ceb302663f428dfc59d0c72385c8d2812b23aa0214156848b232a46fc05b89590bf209c444191cb039946962458eaf234a04cc8d681731f994756042848b02fe46548d68959110646942f980b7039a09c48e5c3d70575469675791a71c3d385e2ce8e1702c605cc3438923239624147398833011d385e8eb8e170b3a18e48f982ad091646948d691bf07c241ac2fc849b09aa418c36c8e27a3aa389a8ebce170c7247cc2ce82ad090246fc0b1817323ad483e36c920d84d6288a8e9ceb522c241ea8dfc48b235a41ac24d906304d6288c51386d90f1541ae75991a71c45385e2ce863923e60214245817f0be6465405b895904e2220c15d83d707c2073470b84d50d0e248c4828833011e1b7c75b5063a3a6389270bc08502fe02cc01080b70be611ac24085bb07a6057c09482e31bd71d841b3459d810a18e41568deb1c2e46fc8338fff20c6120c343891d12422564496885712de23dc2ce812b240d167624d9069241a41ac1f385d50fbe16740d9520d8916118c36c84d50b8217dc2b39064a37f385c0428639055a46fc905c12b1f1e482624192078132471604e803b04cd46fe31c8e171bd647141ef91bf02c6481c9049201090602142458857110606cc15d85c104e2135426c801701323e4c24d85d50b923f540a5907d0db241ea7eacfd30db23f52904d1bf02c6472c343520787be41cc343891d12b2215c2e781b2a37f46fc8e252058576220c900c9592329471631c8e171bd60ab480386872016120c48d891d1242126c4ab8959125a4034421886d110623dc8e2816324023ebc901840f201e0f844f68a5d02961e2a901c48b08c61b6426a85c10bee159c804520188c645e28e2c483010a122c23180b3016e005c13891c501320aec7d7814b07c2402480785670db247ee2e084d49c2f122c8fd8ea9234e459c3438e17000a246c028895721ee21b41388258a3f747dc8fd51ff84523a428fdc68712462414419808f1cbd47ce8ad8eaea34b0214245919512b2220c15d82bd04e202e400b802300a21a1c11182ad1242248c4968905115a20cc0478dad045246947484deb9f0637ac8f981871e8e04bc7ac51f9a00e04bc7e651f39bd604ac8f980850c72122c7c78483230b02cc00b80989bd73e0c8fc8163031a061c8c283df23f637ac8fec687123a256442b91e8a3f7) (q (ReplayFast.packedGroup 6 0x122c91b826b05422b8c1ef81a502ba153c8b8920495c704e409e8eb8834b2bcc5718af5081206941a58a8c95f7421c8b08ebc92df40448b08e82886b327493a86070942126424684351db11a661ab8eea886b128464e926d24ea49bc2e0848d086a1a640c392728d3304ac1ef854301061284246848b231a3e7c3b78687123a25644b787df0f2216fc939878f0af30314060850e886b128464e926d24ea0ab4207926f07be150c2448083092e12342459283232e16b42bc8aff15f611f421a869915f915e62448083091a122c2bc8f9f0ede2ee45d5847d086a1a645da519787be150c156840f0912020c8d0918d250a2bfc23e91970d3a19f42df80b900b2143c37984df0f121612942c3df01ee4a14717928981da276293ac4a1193a17b4935526d8b82126424682ad24da17b420792751c963bec799813907be27b4942c76f233949d624684970b8249b42f68f5b07be150c156848b250a058c0c392750ede1a1c48e892312b2241442b8833233e48bc943c12f1ce94a162079237250a04e47305285810a4a0c1358b6915e61a742bb847ca507423c373876f15fe15e45dc526d89321254246848b1d763cbc809813907be49b4419882d120a25644438857057606cc938c27102c648da64ec4a10932123464e92711db149fe2c087250c7149c6938926aa4f30e1408a90b1115149c693c848b24de0f7c93e8687123a24844ac892d110622b493f8187091a49c2940c497091a3e7293fd225010602da93ec48d24f71dbc7cf52798932123493d92791c963bec799876f22a6467a93dc495091a42343b7915324d949e624685431eb648161ef848d240a058c0c392750ede1a1c4908923125a24144568833233e39d409791eea4eb3afc8be8fdca40b0f7c1568497091a122c91b85bb04e249d43b79204a4ef24744ac91e4a4eb103c7ea908ea2fb04bc231917d233d32762508499091a327476c8495091a3e6c3438921125a22b424b848d091649bc7ce91bb030e49c693983df24e149ce0978f48a4e30e141ab8f48a4df12347ad526d892a123475d919f2025489e8cf8e60a3ef125c2469015233e3af264ec4a1092e126424a848d09161d9c8fb8489193a47dc3b384a1244e49ae24a848d1f35489e2448497091a122c9108f9ca3ef1d9c250849709321254246848b090a489c64ecc9d1e5e3cc42a191f6a44f12842428767092e12542468f9b0916150c2c192211d7a122c80a83df233e20cc4828887057609c49139236a4a71e7c9295269925a2092933c79f0db211ac2368dc5243e1abc0bd821f080948f62fc84810a8648f42bf52658f4a1c22931c0d51f85498652d84cd14b1497e076806ea4bb05a42e7925b81da06c292cc56524af46ac46c44a189423e0a92ac91d12b22362929c80910060d34204818d054216ec23b86b4a49b20d445888e11379489613882baa44346ec0c5922091ab121492648238696102418f80fa8943128446a922480e30f7c07682bd110a2524411806f80e2000403751bf88fe263246ac8d5094246fc2fb876f1f2d4936926857ea48713d427991c8a37f128446a9243237d4946245899aa49f20c48f381b6a37f1dbc7cb84810916135436c91bea49b13d42799222a4971e7c2da91458e7a4512924c6d5099d491e2da873d248b03842875243891623542f5848124831164268523f842a0a92541c085150548f604285430bd605fc541d18d0b6e02cc26f8a82a46b1e8c91a523b85c60d9a91ac4df010a143c1918059054a02e2919c6df099d235646a8f8ea38b12240418151238948b6421895710a948ae02890f691ab128446a92258eea3e428e2d1c5233525ce2a1897291ab23548f6518780a200d403d4c959162217246ac8d50912124424984a10ece122c2a19187192a3ca43b7922aa30f124446a84a10ece461c0c5876f0912122c7ca92211f2d488e8e4847ca443150c2f6879f0afe474e2da91438e7a450a8e4c67d0cf61c228c3c4a10ede122c91684911f292356250848b11aa48cc8f484930922123c8c3923523a61dbc910922502fe1e7c91c91ad08ee153c911802f011a20cc482887522c2122c8e48fcea47305fc6e251e98eea41c28c3c4a111aa48cc24584630926461c1ef8139233e20cc415882d120a255c4ac88871086215c15d8271246a47a491b8163030e48bc2ef91791f9d48de04280b6a46b1dd479252338eea3ac28c3d187201148be1ef81b291ab128446a922f23da3e3a918d1c306ae21cc4238114a45f3e3c2498ed709221dbc245817f1f2a48b68dd8f96a4331014194874510192a2e00b802304d6081a46ac48b151647a4757900720e6467c09c83df093a20cc4168f23120a25644438857057609c487b805111aa387a8f4c48b0926123c8058f271d660f7c042919f027220cc416890512b2221c42b82bb04e243dc05b805102c647a47114a8b89162a2c7579007233e04e41ef8833105a24144ac888710ae0aec1389219200e021487b80b700a2058c8f48e1e9517124c2488543090a12843b3848b0ede2a2c64a8f2924573cac2f691f7a3761e7c2bf91450b692a2e8fb849109421d9c24580851eb248ac1ef919f106620b44828959110e215c15d8271151602da915c5431d6e3ad42f691bb244e160a914d1bb081e09ac50d5227830e055a8cad12720ea126c83951278922123c83f4fd58d46) (ReplayFast.packedGroup 6 0x406c2b386df0bb2408a8bfc3df0575361e3b787750dbe4252443c2e90942125c24c888714af39448b08f36910f0ba42508497110e118c343915b12423a247618a51925a23dc8fd4887891646b40428497055a1dd480d8ec31c660f7c0478833120a248c443868505760af430d8271044608a405c8a8b20890ba603884a1092e126424582e91dbe1ffe0418543231a17ac2dd848109aa02dc54183d30afe0e1e3f082a885d3128424b84991dbe122c8d680850942125c3ff8687123a24844ac892d110622b48ad8e891b6a0f7c1c382bb057a0ba41388223045202e474c80170046293e31582088fff122c0388543231a17ac2dd85b70902128424b82ad0ece1dbc2bf87ff246a3b2a3ffc48b00e217ac2a185b709021d9c2bf876f235a46342dd84a1092e0ab43ff92351c751ffe24580710bd6150c2db84810ece15fc3b780850b76128424b82ad011e20cc4828923110e1a1430d87ff20460f7c15d82bd04e2088c11480b91516412a3ffc543231a0ab491a4071894201c43ff4a0d82fe08024b7c50f0f4a16d2038c4a1093212340388ed88f330f841c243d98c5e10f20fcd1bb236d01c603884a1092a1234156896f07b207e40bf81731fb2471409b908487b301c44b784a1092a1234156846303f2058c0bf81731fb247148428775236507e6038896f010a128424a848d0916474405980b70042005c13891a503f242146c38fd883f31284246807112de125c8bf81f909421234042896f00e2122c05b827123a20aec4418959123a1a1c3b78775040242220fcc08512de01c424580b3002e00848d280b705421284246805900b6125c24a81f88403021405980590bea1e7c8ef923883f30f641f0910704e20ab40fc868707c20f5c48d895710da470c6768cf11fba0ca42fa879f0da61d1440541f986e60df450c8a53147a099c351869f03f2080452b8a51141a293c39887990422478c0fd491592a224528bfc085091602cc00b8021234a02dc13891d1210e3f6c6c3c775242925be03884a1092a12344b7816302fe05cc7ec8ebb0266118c8bf496f89424a0424a848d091646b44b791711b0e37728b8ce61027e3e626c3cf9b091646ec7cf876f234e3982444c8b1111133be0e681c90696102a4b7c48b235a12842469281092a25bc6d78e2b22e2122c8d691bb1c5e307e3b7915a92df25bc250848d00e212546778c1f210a3aec3ba91a6983f1284038896f19de12349408085055a122c60f848d0916118c3b787751d7242240479239106620ac2a7890512ae3f5c57e887510860692677c48d2502021424a848b19de3aec6c18d87234e023c3b3876f1066423448285fb110e0aec13880b900b60164369840510121e8490c4cefa502122c2f78543237646342468085055a122c6778c1fa34e1a1c48e892112b224b444188ad05760af41388223045202e460f8e9299df1234042848b0ece1dbc6c688d492df122c03891ad09421234940808519de25bc6d79171a2c238a24b7c4a100e20214940848d091646b4677849512de128403880852502122c8d68cef07c20f5c8e380710942123424591a71d7e17d43cf92390a9a45c43c6871b0da6202a8e3c7670eea123484491978bea1e7c8b8c6d3101133be1f08495091a122c6778e2b237638ba677c495091a3e6c1f0848d091617bc2a191bb231a3afc6c691a70ece235264ec4df0e112eae12c8af5800a01a2571c15b01312236369888c93eb1d14194493fa39a1a1a446c74510091ffe2468f8480e3128424680711f091c6649f86ea80e3128424a848d00e23e6a34cc357086b118c93c41a5822e003c12e4071834a10d42508499091a2b8c76c8071091a061c34c812f027a3f5a34cc071030e058c1ef848d08c64a0434c8687123a24844ac892d10ae220c45688f7070a2bf42b483df070e1c641c2848d09160aec15e81af04e248ac3ff91ef1bd91ffe19783b7041e0b64073822905e222344af889706160d5c677469987be0ab424584630ece1dbc3ba90891fae2bf408a884312ae215436992530b8206ca038c3df092e1264246848b08c61ffc0388f2d1e621dd43438921125a22b447b83850ace17042f08f330f3e16ec2a786988fff04f47cc407187be020c24b848d13ea153c5d580710d0e24744908959125a220c456838506aa04a40109225214501c624684970106122c8d089f50a9e2eac1ef84610ede1dd457a90891c5217043cf80490b7e03b403884f9036e088c42b885d12b222c4369891d118e296c342843d0ffe186c317867097570f7c24590870eea1a1c48e892112b224b444188ad05760e1413883550172008409449f589160f7c24b848d08c632745d5848d092e32740ad876f0eea422436989f495eb12343ba876f21121d9c57a4c9d87be421c7ed877523e12eae343891d124225644968883115a23dc1c28afd0ace17845da85c117552ed61ab8fdc97570f7c3cf85bb08ee471a57ec3571fad2bee011820695eb0ab424586d324a52b8e93784a0834b10d42508495091a06944b7d08522c23aea0d2c4350942126424681a51c96458479641a58942123421a896f034a058c0c38ae30eea1a1c49189051066489a571ceb922fa3f5a0d2c4a1091a10d44b78ae307be0ab413581a515ea103c3c58b6d0ede1dd48444af582c22bcc4008af690a7242442941a5855a123424b896f15f6)))) (q (q (ReplayFast.packedGroup 6 0x295c74344cb80e2132c2508495092e055c57f8b0107be0ab43b885c11f5e4244411840f0f162e9a411c48309161b64269845b055a38c40768a5b104627823b8cb01055a1dc4207878b07be361c5d3c3df1bce424a3b8c48b0906135436c8c1f2121132e2508495092e01c40ab8aff1602132c2e083df09163ebc760808f105a256442b81b3036e058c8d680ed1c61132e2508495092e055c57f807116022e9c24584cb09aa1b643b8890512461a1c3b787752125132e2508495092e055c57f807116020f7c1568e6b081e296c2658fb28ee320cc47c808f1d821dc47644fb384d62d9a735c4a1092a125c0ab8aff00e22e9c6f5c2ad241d307e2ed8fae974f42448b08ec69603122c80c901f1f5e1704580848309aa1b642ec9020960345847434aff82ae01c42508aff092a125c15685f7081e2e9c24a8f5f0daa2c021b4c08506d12e9e60f901e95ff128424a849700e2055c7d384810916475a3ffc3e10ede482a287c02f05d303b4034415780e2128424b8499055a122c0ab812b05d217ac3ff850f14af120c04192068a1f04ac52b8ba7010e153c0c3918d0246049401082e7018a0304851850f054216fc3d2836685d30ab417487ff15fe3b3c09e8eda974f2e9c09c813d1c992e9e77e813f1c812bfe095808515fe482452bca57027204bc09e8e7695ff153c0c38085024604942dd87a905ce37aa52bca57027e04dc7354a579d0a04cc7d947ff82561ffc52b8aff1e0204f479b4aff8106120c0c3918494af295c097813d1fc1295e80d81371f691ffe3ff901b027e3a223ffc139027a3b0a174c12b0902150c2c185810e4a1ffc31c924b0f121bdc37f87a505d1221e3d291d28fff3d8409c812f1dbe399c3ff81871e9d055e03884a109320ab457f815714ae17042f8840f0f16221c1ef84991a322e9a443cfaf1df921b636c879f10da1cdc405486d8db21e7c901880910161c6c3c686ff0a9a0ba692285b482af2bfc038815709060ba4156848b1336103c4368c1f110d3ebe2318dfd8eea24fa443c48b0906266c3c582ad081e221a60fc3df24c12c061ef8a5a910f170423188870d0e248449688f70ace40741f08ba690db122c156807105d2055c57f8b0110da120c4cd878b081e061c0c683df0916120c4cd9107183e379e3b78a5c983f0f7c60f8d878eea297260fc3df1fc60d5c5244b01890613540418b0090db01c417481570906122c57f899b0f1621b41f0848309160ab44cd840f110e2972580c0b7145202cc351854b00b2476c2dc486d8906122c26a899b0106118c80e87750d0e246c4ab884310da2c040b1818722f23eda580c48b016e28a4138854f23863eda4cdc5f113352bfe03885eb14af055c174807114a3122c36a848309a928a605b86a30b751dc62318771100717842b343699f5e02da0aec2e306d1055e174807109421264156815707be307c5288b0114ae128403882e902ae307c5288b0107be0ab424585f10db2200c23b854f243e05741e88aff031e0c4c20448038f3e28a42da83c708121cf4070850f069a1bcc37f878d10052c060b183df055a061c0ae921b081e1e2c580876f0eea3b148be8fe294a30f7c24c82ad091629446c385f114ad361e6c3899b14af103c3c58d1914ad361e23585bb0f3e103c3c58a5d1a331dbc3ba8f3894a30f7c156848b14a217c420783df055a361a528cd19081e379c528854f02ba27b2528ca510b75379e042846b0b763f5405b4c1f80e2055c1ef82e9055a307c2078d878daa28a260fc5eb09024942528c08514a1055e17480710942126415681571b0e307c0b1818702ba486c207878b110e2c0434383e11f6e452c7454d879c82458477e4c1f855a122c8d68c1f0be2346260fcc1f1bfa45846d24d198f3e1b642dd854f02ba485a60fc2ad081e1e2c44391a71d160f8452bc26b16d9221e3b787752039055e17480710942126424584810bd6295c0ab8e41110e36f48ad85eb09021dbc78186d908be133a443ce410916469c3b784d50db23c0a0abc1630bd6150c240848b010a061c44381570d0e135460f80511f5e02d260fcda52296379a0abc5eb0a8612040ab488788c6221c34391a7123645ec7354887810a150c24587670ede488468c888694af17ac2a18499091646ec2dd918d14ae390460f8f0294af120424591ad14ae369460f8e0094af0214156840f110e469c74583e114a309ac34d8b68910f122c3b3876f1a2e23520abc76702ad0ba603884a105d2221c24c849714ae118c8b68a5122da061c6c34ba7977213345d3517f800a09626c3c483091645fc84a85f11b0e13528bfc48301061a1c48e8959110645fc13884d9002e2b8a8b6c16308c63c0480d81870eea3ed4343891b12ae210c8b6811494af058c8d991b7030e295a8dbd1b70eea1a1c49189051066023c73351b79d8645f47f051b382c63c04744901b030e1dd47da91a5a2961a1a4c6d1e7035d221e250849700e20ba40b18887131a120424585eb09a2116c6f1498d87be47f43b78fab0bd6122c240898c910f125c7b0415782ae160a174c0710942125c24c846305d2221c8d28f0114a33cdc3ba868714a224828d2c083092e122c05b827108c646942e085f1212a1a1c48e892112b224b444188f70ace45fc80d50958ede1dd484a51a58906122c26a8d870d0e248449688f7123a2564441846322fe) (q (ReplayFast.packedGroup 6 0x55a437c809201e202a40bc1b311e6159a34cc6991f6115e640b848d10ba15e2422c95910892176246885d1606377242ec48d1c5221bc07682b1036e01bc42dd26910b515e6042848b08c6342c808856711f22414457838506aa0d5c7d8854f025215e42df4817891a118c15a82b307be40446fd8567009223e447b8905125a21d4412917f00d510f62468b8707be10f41388b88887b1234042848b08c202e435a86b7008211dc31785bf09f21dd471480ed036e10f440b885c97131dd4437c48d1c52012407681b710ae216c4ac892d10de20945d54b878eea40425b4cb69026e04f47d84b69a02204bc7eb4b639c5a2c0e23185db160523ce88f88f2960b19e433b860f0c910f662308925118e0f62581c56711e603b44ac8b0190ae06da57fc835116223ec8fd4af782ae128424686cb1f3d0f66344861b07b219c23a1c7431019296e3658fdd176a10d252bc6cb211d1bde37b8f4894a3058c0c386991fb528a6365901693371cf4236812b0b02137c8e492731a0d20b68038fcd0def0f7c34c44a18d961b3483b440b892e3e721b4c6c10d9a41d20fcc47f0855055e250849902ae3b540ab84a10dee07e4095815700e2128424b82ad0916102c52b812b110e20b41b48a28910f02142a7818715ed0da624085430bd616044cd858309aa1c941b487890316221a416c12b1d5a400c416812d0902150c2f585811f96061c5414a29945239fc73881311d5528a6514812d02763f22514d001026a3eb2416cead20da04ec80141f982ae128424a81f91f111bde24a8f888a1f20841b3c959105907e6042815700e212842458367090607e428785f302fe135405b80b314521a8c02c8afe8a1f01c41b384a102ae143c37b86d503f122b66ad8d5d06511bde245848303f2266c3c5848b0906134c26a85c1055a103c37b8a5108b622b2528c48b090613542e086f700ca25ba456ce1d115a38624b7c0ed127f03dc4f046f788c61bda287c07106ce120c24585eb09aa1b54287492387ce3e32287c15703f212821b3c15700e21284156848b06ce143c2f9817f235a296c24b848b1d5a41b470d91a70eda46fc83748ad87ce1db45dc450f894201c40ab83670a1e1b545c346f7a0021bdc49f486d807e10b237bd0050eda4002287c4970916400c756906d011e20cc416890512b2248c41086870eda41bc2f8847f0a1e418c70d450f8092143a1b3c157094207e424580710bd612048eb41f9892e3e2a0abc4a1093212541b38edd00e20ab40fc812b14ae07e4095836702ae01c425084970932122c76f86f71db604fc71e46f78be612042a18a5112e616044cd817b0ded0e1e17190a483f301c42508499092e055c1b38edf070e122c2f9848309aa266c0fc817b10da25bc76d486d8106150c0a8858122861a6c2da41f98916120c4cd8083093207e468c8687124224b44568ee107c20e141aa896f1c4e21b24b7c499183e3b82436c3571dd9157e2a18580870f157c250836709320e1a2afc4a10932125c038815706ce3b7c2f9848b0f3e1b644cd846b090246246e285b510da058c0bb817b228606e49338b03160a327c6428c350abe469237bc7250f121bdc37f896e94a317cc240854324fe25ca1c3ce3d011e20cc48289230d0e1dbc770436782ae01c42508497092a0ab424583870256102c5808fa714ae0d9c0b9808514a213640288e65026637bc7f3876f234d29460b9827114a204cc7a64a519d9239e43b7921486cf04ac04280b701660a840108cef0bf22944090812305c6154c1b34b0182560214156848b1f4e295c7e8846b090229440b98af7824600840594a5194a23b0409b8e7894a304cc09f8fde881702142f9817f235a02dc0e481cd078a0d2c677840b09aa1fb488590f488170d2c2f9846b221616da1c3c07102ae12841c3840a899709ac513440b892a125c7d38b01055a122c205848314ae050c7e884cb14a11ffe3af87ae8997021424585c103763ebc05b90931fbe09c43ff440b892a125c7d38b01010a0ab42458ba700a246b405a816302fa05cc13584cb0f162bdc3518b630ede102c0dd8af896c7424c7648fe70eea469257bc26b16c62bdc5c481b906e62da2265c48b0bfa1b642654d878eea1a1a5d3c495092e3e9c5808deb174e38c460f8e38974f12545d38ec11d92307e2ec8fae974f469c8b0876f21252e1e156920c9603122c8f94771a1d60af2205c2ad07c21dbc5b68b8f170e102c3e0834d17150e1e0388157010a122c2f9817f016e02cc02c8771090613541c38a290d462bfe2a591db21e924765a68b490f822d421c3c07102ae122c042817f01660e1c02c805b016e46b42508497123a3e8c7d785d91f55247603881570be609c4250849716021dd4343891d12b2220c15d807102ae17cc15683d715fd2c061568d931b2e101457fc1cf01f60c3c1524771891601c40ab82ad0ee2296e1358a230be602140bf80b70542208c67783871452153c0af4823a47211ac4cd47718ee2122c0388157070e05fc8d684a1092e42544118faf0bb23b2c8d38e3a90473b0c8d38e328ee301c436f848b00e2055c2f984cb88fe13521c3c08502fe02dc2f984810a8648f426a85bb231a28a41e9838682af128424c849502ae2bfc2658f351dfe04f460f44cb95fe055c03884a1092a0ab4265812b0ee204e409e8a571d811dc60959019027e) (ReplayFast.packedGroup 6 0x42641694fad89fa26fa776c4ad0c7e1aca756c043014d39c614e92369cd712b42224e278c4a387631d86189c330a746f5c4b5246d379e02180a89b8b12bc02e80b89b2f023400080a89b1309dc12d4d5d8ec20f3c91d4d5b850633ba56ac16d229e2b4e00480a6959f0a0c34b4a838c7e111a127c05d121108f611e824f065126fe027843892e312bc02e80b292cf010c415895fa16a02a24aec0a912b3002c12c4957890a271a117c02f045d25462598a828c7312c431c421780a2085a4a4c48d0981208e2588822928f19f48f54945896237124a1c4b524711ea625887a892831ccc4df49398e722b4a496c08315a91d062938ace83f71ccc0fd46378e6618da319c7330c65140e39a85028e5f1cbc3a047978e621e5a3cac7310f2910fe20a843e886f105421b443b882a10ea176c2d905d90bc616c82f08873105421c4635875e18d241bc2e3106d08064878200910f12cc443490f891a449a484c4ad226122ee25891ba914f22ec453487f917621fa435c8bb10d523ae4a888ea912f254444b48b192a2243a43bc8b110ed21964588864909722c4425484191622102464c959119100564ac801490bf256442f48cf9212233a488c93912211c664af8718924f257c4ae490d92be2432450c95f114121e64b38878909f259c4274905920a25c2457c905115d23a649688e891cf252447348c19292230244cc9571131203e4ab880e91fb255c49348ef92ae23f2375c9470dd523b64a286ea91d7250437548d192861baa2a0c8ef0a81233e4768540919b23ac2a04467919e119a465c8cd08cd232646584669137234423348999192119a185c89b0615225e44c830a9023225c185401590220052409c8130029203e40780149a17050c04c846b024533be24c90bc934f139c4d342a98e720aa23c7c0870f1d324e39c90f2824b021c0924121810e0482093c087024d04a60438128816302140584c1f810a428a05cc08501711eae39c87aa86d70b8c1b547b38e721eca3d6c7390f59048e0438122813b020c04e409f8106027a04bc083012d1ec639c87b0818f0b9c06342fd85c20bf25dac73b2139192639d864883c70b940f140b3810a02ca26cc08509b1026e041809a8133020c04c4bab8e7a426a285c73d0a15144e39e85128a1b1cf428645118e7a144205ac4b501692e9e25491ac920724b44814b89807e121427a8b878c5a10c20abc54702ad2d8e04281730f1e073401080c107e610040588b03852a0ca2497c905125d2bf631186290e112bde3c9869695c712cc2a185ef222d296e25a829d0d65295e2008a0c94a3013c20a8821107222fc034806b014e02a421c80cd077a083c1174a0d80a62832514c3f305360b4a506c05506510cee0418489233108be8c18069067608ba4cdc4b10a8617bc2db4875810612240a88c9290bb14640344829916220a2421c485010643f241ac83511622384260482d80663d9a040c25300ff01fc00b80808e471c8c3c44817890217dc26a46f78eea159a2bcc0492305128607685db036d10f602482e8816f02dc43a8f84886b01bc15a81b688170c2c37590c9112d092e2319230841b092c1944205841a007410240b5810a016c14f80b487b31c8c3c6436983060ca20abc5450e1102de05b926b02ae1b347c74201a32a125424b908a816f2bdc2458085081605fc059805900b602dc0ab843507b208042fa81570d76122c1b484971b12362c20291590bea10140e787a30f3a0ca490c8ad706a21e343788723213a19c21ecc5f5091602140bf80b300b2016c02091ad0d76150c8dd91d1237a16dc8c683690f4613e424b8e2d1b123af40178329080a023456b81cf106a0d4490c88b10ece0f6221ac40b02ae122c2468a0d06d1102e0ab848b081612842468a29086a04ac09788871e9110d60ab840b0942123424b8a5714520f7c156840f087a10d42bc8a2907be0ab4207848b0dee061c443814b24511bde1ef8543091627b48ce85bb02c6296a21ac48d092e295c51483df055a103c21a85798f16297221aca2907be122c21a8163030e296a21ec157081649f425044358a86021415680b70d4e11f424492288817122c2058875086a04ac4438b68886b055c43a840b08c610f40b181870dee17042bc83df105a205c21a482d87be118c4168357022a210c4ab8855036520b63ba8fd68af32e1c2bc46f7881621d4416843d02c6061c24582ad02ae1aec92987670af20f7c21a85db02b627ca34cd1570d1110d67eb8afd086915e623186991f620acc918443d8dee122c0ab882d0f3e21d4205899b0b82122c8d086bb0af20f7c528843d10b929468f490711606387a2bcc48b2342401c5c385789337021405980170f3e16ec235854f15c51bde20582ad0ded20b643a840b02ae0da424b9087202a04f41ef8775105a29444cd4aff84aa0ca24cdd0870eea40541ef813d091646845b1482d892e421c3ba9015027a118c57f91f68def09ac0b089e6881702140ab86bb055a122c2a185ed10ea102c3cf91bb24a616d40c3877f0dee266c416848908f920b64168139250d20b674181331f611bde43a840b091646ec0b182ad02ae1aec2f692530ece061c4168b890dee1a625c4c3df24dd23de40a8848881720b443a840a913b0c2c45d889c905b21d42f681570d760ab424583692376494c0b181870ece47e441648758d9a))) (q (ReplayFast.packedGroup 6 0xba29bdd3770e8e4cf29bcc4f9238d4d367c2934d20994dde01793758276022a9b9c19508794d460179350a69b3e0c9a69371891a4dbe2f2843d26db4ce425f536b8a92049a9a9c79f0c121a82826cf8326a63e14826936b11b23d5c01e8415067643d47c3814320ce3d129b5d36b1ead471e25891c6a6d712fc2eb88431f0d47168e2881ea5c743841b388c9011a14c400292e3024d4da687083671192023c046810926cf001412e536588ce4d8e8728562a6c31cdc33852678a9e499a9a9d3531bb1482e0eb920aa6a74d4c7c1535f896605fc05953539f0a41349a9535da31214cc964535b82fe07329acc7030cfd4d5e01f93558c5610c29a9cf85269a39749a8c08d26970d9c9a5934f91b212fa9a5c049105620bc45e819526954d360178e5ca69701a428e8438a693177c0b38493268212fa9a3c84111c14d160b185baa687226446b534191ae42d4756533f82ce029a99ec5df097d21964328924a677235c25e53399052238299bc79f0b714136249904ca66b075c0f753339182236a92bd2570ad54cc625985b6a65f1a14996d25512914cae0cf8684a65326ac993c8df09814c9601793238d0a42b40465321805e4c7e4a4931d8e8e0232833c53911914136246848f09223ffc834904d1e3e419c98dc17f1c3147be0bf91eea63342d4440460f8c26183c0158449088e12ac4d353178956111a98ac34501f14c4e85a92eca623008403e530f8a9e065a893c499224d4c36420889ea61713cc286530980120ba2983c44f23614aae13892aaa60b09e4970415d8eb60572981d0c703dd4c0601892b2a5ff13f42d052e1913e212c43b92e0a5fb0edc43d52fb84460b3a97cc49711914bde0c580b2a5eb042c0d852e1a5c2044a979c68525e326ac44d52ed809e4bb2977c49f014d4bb624c80a69197230446552eb90824a1a30ac0ed0c294ba68d083d124554b9e2569222a5cb0a0c05552e386aa097293fc12724fe048a10bc4af00ae111c10b8444a5c3003c12c50df893e437a96fc489029602622f0c76d0bc215aa96ec3330e5d4b6e1468cee90d321a411952d986460a9296bc5830b021c943ab87088ec31d841e787aca1bb0a3486e909aa5ab0b4c1a886a50ced4b4e47488c2a1ff43fc1f552d189be13da967c4130cfd4b362438083030e153c059923708fa008414c92b102514b2e27c879f0b7d4b268728466a58f47ac943884111f54b1684d90af19dd4b0e34a892f107d498e9318078a52b059c756461580864a5210dc21b0c2a078a960c0e10a212bfe1208afea57f126c44c4b0381662c0c87b52bd853e0a8419452bb831606341944b0387a22c0a95cc4e723b547ae2e491eaa56f09c487b52b5a55a10f2959c43d009244c624a84fd22614ac63b1923aa55f150c2bf52ad90420d9c7da45078a0e13aa955c16301711bae8b488a70dd54aa61878192a54f05a429e8112a54b016402d832886d306141b4522d8a72059c089922d036146ee29c81672376044a951c02304114a8644a886704654a7e8e49184a53b097485f808ea53716fc2db92998f3e182294bd0af01554a560b585cf25274a1c948c1b1251f479c41e528d806e01e2945c06106514a1e24e816b014d4a1607b89daa507013c24c8167025a42de05390b7011546160439184a5031614093927f879a20da93ec0ed1f6d2a0e2568a82a4f3171c2b1527584ee4662937c0350131204e40a881286b30d641ad840aa4db190c224523d8e4248f2935c17f096646b2934c4b5016a2b448d64fb3896a3eca933c1770245498621d82710c5e1aca929c4fd0871426e0eb909aa4a3464c6bb889ea4970c7c154524583c218f430c523d868e0e6a91cc029040d48d621d914119dd460e114850fa326143c8c152318aa21c22914c50f0119489e70c829d016a05f40bc8ad1213210041695225879620da910c19500d1487e25a91a0a43713f452f51cd8072473290cc00b08752576419882b102a42d44ae52178066075c0489215a17e4342907c83906ce023a905c80f240d48261a182fd8e5a0bf2903c82b012148163aa87b2a4070f3c3b087b2a3fb09dc67751fb893e0a346f351f9922e0c2a8fbc0b300b20ca28f8c4df0a1943ce24f90f2a3df12cc2dd499d8e5a26728f5c5330ac942ce07990b2a31314cc8c451e99aee022a8f1c8bd0875477e2d089031185475e45e881ea3a7138c06351cd88a2015c03c50eb8da625143cf90eaa38f1e7c2da40df81b6037c01551c5a16a029a8ddc847107a029a8dbc7670d1146ce05691a5a15e09628cec76d0d961a2a8ccc1d704b1465631f8442a313170c2b25185896243628bec057005545ee23b8944a2f31db43658686a2db4424222515b84ee456441c80a8a2b3438413b88c92297004c12c5131903e22f421c512784ee43746c4511fa1fa096288bc4ed0855442e5068076a1fb21dc44f50f5890e00f404c50f38086437a875c4770d5d389e0f08e26a193101c0e750bd8e32244a852c909089e005c21750a38dfe476a84ec25305a5426e1468258a12b1ae42dc862f20df13e421f500f895e017413880b883bf077c0155005880e1b6c16950018c4e18b43844fe38a9e25127efc79f10113f56078823c9fa300e402b845100f53f2685885390226004444c48c588761a5449788c49f6f010c0344a5787e6295a7dac02f01153ece14e90f69f63) (q (ReplayFast.packedGroup 6 0x12547ca844d09161204269543b87ce50eaa2fc45313b551762f584d0a8b700bca1bc13b256912ee25d8f95092a3e9c24c8edf042e3e74a1b8de300a22e9c935803908b6498aa1bd437042e3e74245945b08b2134aa2dc4bb1f2a019424a8fa7042e3e7492085f3099a3d8407b80ed13b5490610b8f9d286e122c92054598166073c02c805b080950de10b847f1f3912ee25d8fa7093a3b7c02e82171f3a122ca1b8971089a111426f945781c21432a1bc4bb1f4e3e8ca1b802d093a3b7c10b8f9d091611fc2268429007a186c7339457012220cc4d586850d76134aa2bc13b026a3d847a7945582e625c28d7c47f089a10aa25dcfa3097646bca1bc2171f3a50dc0fc545388aa01e4222944581b23f0aa1bc217089a3e728d7c2171f3a46bc2e085f30be23d847d5876d286e00f47335437805a118c09d93e78ace47a447d51af807a399c01682171f3a113423f82171f3a122c9f344bb9f46085c7ce848b09da11fc22691af088a141427b8729085a42840168e6709764f9e26786bb22ce1db48df8faa8977085c7ce85c10be612ec7b051af842e3e74226847f08263e8c245801700ae10b46f1872909ee1414221864b099e17cc2f88f6101ee3eaca0b80ed19c71db45654827818a13aa25dc46302764f9c048424b8bca03b4a1b84c6842f092c7bf84bb091a3e542498edf0972123ca22848b19c2338c733803d28963d8441382171bc5209e243803d00ba46bc076806f104e44ac95b82b8a35f08a47b8844f235d092e2468f9509263b7c02e84b9091e51142458ce31cce25c487b8163030e09c47a790f521f204ac131824a897712347ca84931dbe017425c848f288a122c25d9453091a113c7ca5453888a51464b885ad14c1338e2498edf091a3e546708ce32796378aa27c13b289b4f9c04752fda5fa0972a24c44f10d9338e017808d06ce236441891e7105e06544198815091a3e542498edf00ba337c671944d28923d82a26c4931dbe12347ca84b9091e5114a25c17f12e151262f280ed05d2131c037800b008a011c245825904ba09c415883b7017221ec0b183350369511e0c389708497092c7c554459f3612447d35443890649ba936c06124d94a2e02f928aa883121c215543f830e04a2262c5e3098950f62a184ab0b692e1601e843096fb011c44a4525970a14945be543b8bce06da46ec8dd097d50e613b80a8a86f4ce4037519580ba12bc22249f7895a46524f8c31f061e03f24f7c9f713de145c4f854358086124c9b6d36d00d150ce00b92a2a8631294268542f89221b1c26048d3808600bc469542d890a10c2a15c163183d50a624694278bca12faa12c0290411508e2e984bea84313e4a0fc499137d507624984bea83705b47565419895202caa0bc5730e4a1e1aa0ac48902aa027a98bd1db262e1432a05c03f08612d9624785cb097d2d561708b5516ca2d741bc8aee96cb2d541bb837515f12d5617182e116ca2d541c08af0a7f30b8c170940a96bf4fe474e47438efe1d0a48cc91916da2d741b78b64923324645af837716ad24661b9837d16a921fe43f891881a7035c069802aa827124c05454118d3e111aa07c04300923242a06c6d30cf1502e0a983ff0f060e9aa04c8d709812b5685890b5093a2b52a03c043009e36b2a02c0dd0055500e39682fe814b010c0524bc5924e25a21f7c3b1055e083c1f74ac9978a500c562851b1591500e28f851d17952f165e08ac30a4e2f12881c2af041e440aa00c49301554ffe2e593fd891e13129fdc49309814b7638892dc926b253c49a4bd98e761ce43574bd780622f56021806a97a704cc047474180be111a28cc06322a9145628a874117a6147428c8bd697a72f542918bd88e8314943a0851f17a52836506807ca7f313f475153f7894e1b6426753f5892222629f9c6cd098546063cf9180a7e3236499e5343a686130a9f7c187174d4fb63608686a7d7058c2db53e995a6044a9f3d0e70ac94f9646c84c0a7c723649ec53e18a66123c46453df809e10ea9eec3d105494f6e2418098a7b3175c25f53d7825a023a9e1c367216a4f0c04553d58906134a9e9c4a909a1168e3c985a2813b0554131809ca7a3006c04c5153a2a602429e7c1470f1d4f362a781770b6d4f2e01c821788a2085a9e4c17301654f1e3a384c2a78b20cc41f808d2787000405353c1809210e21f7c33507dd4efe25a922aa22b153c09242198056455410c832887df08cc88a83ee8eb31d5c3ac847ca77b0d4407e43bf877e1e529ddc2a102fa48da9dcc27904b54ede299889aa76b115c02b8a82a767121423e53b1891205442c053af890217e426a53ad8ea245a29d5c05d095e43da9d4c7e107a61a8c15453a7876a0fb234dc69b0f594e9623f89c6a7471b344a453a1892613049a380a8a73f1d543d7539d8946114c214842b0c96005c22351cb8a66472a9cdc16d0a7a4c3405353998a8612c423e539780660232853c79f214d4e56999894892c3098404f486990d225829c9c5dd0d8612f29c8c28d01514e3e01d919aa71b226448d8686925b00ec496538b88e64e2635085b507aa1eb29c3c1db04260962940d2810245489e36b922696c7051c5b153858a864cc29c1c1470a921602826d04d1bb14e0602c90faa6ff1cbc89483eaa69b17b48e3504da69a41347c18f851eea00f49b88031125a3d9a9bec5e526da) (ReplayFast.packedGroup 6 0x1da918c55324614ff62e993fcab0f2364a41558590ee2382ac1d3c701155606046957f892220d2abec4b302fe48da8fbc4b301710bce179820495a32b448fb557b8e7a038419453618e764d8257bc49b15ed55e6a9188d691171d1ca5e47bb8f76222a881c3352205183e37c860ea41700cc905539b893a4e6a8ddc131237548b6098922c92a325c44a84d978926365a94bc28d252d451e09a9146a5d712649755577891a4cf2893c04f224d4ede24793b6a72712449c950eb896243aa966c4b325992b3e3608acea197117c865513d806244f2892c3332249475624191d4a9bf17d4a6f41178026045a7d6c4991f59519e0179466aaeb11fca9454fd876a53f29efc49927bd53d61dd94f485e31c44178409d891202729d6c3bb27594eee25a93ba9fc705dc7f154d38912534aa20c03d28812e162438b84a8070d14a01557381b2450a713c67b1c4d269e39e89a6aae30b6c16e825caadf128c22a84d2aadb0f9c15d556b91b255a62f2941caacf1b0434a5565849a01faab1c5330b4155863b693649127224c357555f894611542ce555d8a8617bc2c0555b8c5626a2aacc4871259025e01e8096aaaf11444e353a588b64e9289ec2dd05b244f2aaac48d2481554e2a4814d0b093f560a2835f02ea048211ec23d00f23f5403d423d80aa014c859823d00fd55460bb854f028a048aaa7c5eb09a9430601b90c0aa9b197c2694ba7974e4f74a4a471d87361bc438e86490ce5552e1a8839aaa9352f4aa3c74729ad551601c845d2195550e46c954189264f62a9fc491284d54f62518444aa77099c87c5453806a015c251945292b3235c85a88d921c209dc4ac9438aa734fd499d5537824611c4059553590c221c242ec85d08714bbe02192eeaa67123c2e284bea847123ca11553180864a1aa97c5330acd49262539248aa5b058c059552b806208a4a4c552989461134269522380ce002c0f7456d89e615b491155278c364312a92c4910d7e1302436c45910d94d462469350a5f709c497d486d8c5621b2a91c4150a66125444c55218d661ac41ea867d0b5e1ebaa8fc61b085154760249252aa37012441588bd24a523762b2848f21ca2372a8cc493026a3ed41b393e2aa2f00e4228842aa683124c9a0933caa2b438412c55138452526aa88c493267949d641090e124e9543e25284d4aa1b1b8c26b550b89be142aa81c45b09a506f623f8051174e00e422d93d3037a01e295fc533257d52ce36e845b08fe42e2949c16b25251ade25294b28d631adc23986b0a24b540c89292dca8d317149fa88f128d1077e03081dea4a7125492946ad8d4e1ab423e55098e9a1dda177c71705dd541e19e872ea9e30eeca7855058e2a0bbaa81c71105d954060a994f6a9ff1d348b447b187a61ec2a7ec7bd0f2f1d243cb511ba2360fb2445c749076a222c88c881b22ba22d44b1879707da17243bb54fba1d2096aa7cc777124e253294bc49f252e426aa50c49f2941521e26188d911ae0d9c85a8d96a28f14e4a439147011d53de3c18582a9eb1d443cb54f38e8e023aa78c7510b261e5aa77c45315050136025804d112d53b61e3840c8e4320cc40a825885f70d1c39082fa9137126444d54eba4aa1a1aa74c19500cd539e1e59106a9cb1704261444181c611048a154e38d8e131a685c1730286342c04c802108d202caa70c14b0321537e3d181810b75241e4208906a9bb0d3c19454db872e103aa6cc9bf11ad4bfe29992fea9af04ec04754d585720cd415d54d382aa52daa68c5d70985533e0eb90d0a99b1e1438454c18a861294a6054cb84520af2a64c121246e531e1af82a496fb01145be54c5808a019aa61c05d005553062f585baa63343cc1419318a8371274a0d54bfa8724c6698c82b8a96f00eca5b54bd8bbe130aa5dc03b04ca026aa5cc3df027a1282a5bc265013d52d602d82a4a9330124a4c54b38be61342a4cd499129152c6259817f23a152be1a282f89033204438b8818a95b078c01554a1a94202a2a55c05700f552a614e93aaa94f239c46d51c5a38a01a2a52c16307ae06caa51c7c917492bee00b8afaa94320fc4978696926321dc498549f89461154a4ec057088d2a7e2bf85810de61bfc54f549b8926010c2609499a67201aaa4bc3b110f5525602884d8a92700d485550eda1da023a08bc4650022045c1ab88499092205412e5491829e098c04b411786ae04dc08b548f8912052c9374171818205c4091548d86860be2a45c14f012d522602e8a82a90f04d408950e7a1ce023aa42c4b30165520e2e293fc81ff130407f84c6a90300e421742f186660bc2a3fc77522a551f6108947b8c1618daa3cc3990f1544d625a829d226951de24886bf098526fe24c89bea8eb1794076943490db11fc436547389221302930c96b0f2d226e02790b5117a498405442f7840e08140f082f70e11119e1ab84671136211c40a81a4a8e30f7c15e526380a2498c5d352eb9f5a013c97588c6a8df120c496546d8a7204c4089546b827a1724a34c5330ded519e09c8090a8cb1b34a31c4c324aa1a12a30d26323414fae2f184bea73b11744e349bf917a42d402789bf014e13e49f55387a70e07ea920c049087512ee114806a842f085c7ce84bb0902122c92085eb1f4e125424e8f951dbe113402e844528c225c4070850d09e64e72a30c2171f3a12ec92085eb1f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea2b15c62f2c555c06020843aadff42bc12d47798ef22022ae2d5c51f090a6e14b829aaad70d9cab556fd8be2135ab7dc73b0e6e19dab7cc2e105ca080ab62c3fd2d895bde0b192eca9571154a5556f58d7a299a14dc29b06515bce09c8dd8ade301641e396e4addf33bc34793deaddb04ec6ef56eb8dc654a2b74d099059d5b969b096e48fc71f8c1cd871f0b095b9e1fc82d2adcb59a410456e3819a01a2aa7c4812a9d5b862e084d6acd30b84b3456df84be081416683fd24795b763a292ba8443016c11056db82665b661ab96d784ba003c08851b98d9246e2b6ac1351e8154d6a9a9334a13b101c370909cad435a8484e56d382e604a2b68c145038d5b3e33f847cad9b599446b56cb827e04cc7eb56c98aaa11f2b63c53102515b1612386e105a95a8e3b796a285e7097c17956c391be54928b2c3fb22c95b06b16957cad7f18fc4fb87410d5e224c28686ff0f5d33e667b8cf906515af63b696a2ad77097c16656b982c64452224c05708915ade37f8786ad6b295c16956b38d7a1a0ab58c5f90902160a8e2c04323895abe39c86b0ad5b14cc2b156ab88e211ac269567184e259c2b54d0b523f55a9e364969aad4b17cc26b56a38d7a1a1ab50c2cf07f609b2b4fc8d9033e5a5ab45c3fb2d15430602b90c0ad3b1cdc39c880aad37124cad3422f893e010c415882f216a065405380a9045e01a2b4cc1d101aa0732b44c6e52d1d2a0e37084ad0c7e2a0c3a0968921315a5e35f8686ad2b1afc3425693851a2572541c6e115055a469188128ad1f17f426b495d92ba0232b46c83b11823eb2b45c25f05a951fe09f947e950712b431f8a830cee1d04030874506525a2614d87a10d615a1e13682cc851f058c0e5422f81960ef4147822ea9f70d5c09994fb240d5a1624085f727ed5a0e02e84448bab04b40b485d490071db440148178dbe205a398c7310e661a42b40c549029a160ab3fc7a310152176024885ca46712042fb9232a55f12042f592aeacfb1b248d155818d7e5602b3dd47d29fa1a4aafbc5cf2bed54be2e4952eacf3014485d56778da61e7c1ff8808ab130144ac49268ab77153cadd483787860e3441b4fe1828e15247f056758eda454ab39c4952b3507860f0802aace346647b5556d8d9655b2b37c12d1f36061c7a4566d8a9204a2953c12d254d162e35f808d106620ac1b3892f27ea2364348858b098559ae2488694acd30d04194566784d2287285dc0372175522e01d948aaa6f01742578447043f4eac10f93dc9a1754dc68556658936566ab31c5ef0a861ea2b30c3572771597e259817f017159762fd86e6acb71a8c3548670acb3455c345565782c625c2a9bc017003605cc0a19536acab476c2df565389f216fa99dc5d72c1a1afc248933aac872324b215651a7fe593e9999252ac9b495425e564b8bae14e49a1548b84ca522ab24c73d0e7216e2b23c7750d15591613c81d7223d590e46c9532ac832bfc859807eac7f05fc45d45678eea04dc2b347e58fca0aa2b1ec173279d58ee46d93feac73172c53c5637934e112aac4c03701e65622b1ad2550d1558ce29c8466ac630f14152518b83a6462ab17c497113123b627c93c0919f233c476562d84e24662b15c2710d6158a6097811586ae0452b13c6cd28e158960f08618ac471b4c304562187be5852b0fc223041150ae020942aac3b175c263561b8c7e112ab0cc6d3214d585e2f6857eac2b09e415d56138e32244c4a054e5a9ca16d2b08c7910d71583e1ce8208ac1b14e49fa560b8bae14e4a9c52d9863e4b62b04d0e904b151a62999468ac0f1e7c2f6880aac0b0b841728208ac0712342479052ac03177c82e55ff82aa099a8c7c4c1231e0ae2afec6cf2ad957ee191831101f109263a5840a8473092411c8328abf3186c34255f789fa57628f1c8d70002478a917c169245d57d640a9198abe714e409b8466abe3174c89b55ef87960a92807c163201d57b60148202a45f04bc91755b1895e56c2af4c9ab2bd21a12ac5c4b3030e562c09455eb8ede1a1aaf4c81510c64cd41589198abc714e4af155e791f226ac8ce55e58d824e32911c1952445578e09885648bab0f9c2ea81b2abc3548caefc8f128d5577629c94bd27ea235a106c23b0419576e06081288443190411055d982d214f42d055d7833e220a450d16911422042aeac14b2ba7152409255d1a5ae11f29eec97127ba4eaaae7c2790d2957361e38408ab97058c6e2546180a200d4a3055c987ce0af2479c13d0b9251ac479922eab8f23f448d55c582723d6aae1c08500a200dc8aa5113853248dc1e382d0a21b44348898f4aa473006c91c55c185c20b9410555bf827204fc80852f780b24bdaadec539026a159aaddc1872b73307cadbc02102512c0e02d8b02ab6b0a6491b55b380ba25c40bc8b02ab631cec39e805d08953f860b981249f973f2c099813f1fc13f2e7e5813520d956be7ae813f1ead56b6801813f20351b0e0998dd0898b124436184c4ab570a640be80b0ab5314e42998deeab4f4c74260500d8922123480655a58b8a177481055a38e76112aad0c13b23d5567e24b93c0ab3b123cacdc53d11310bce12182f2ab331244246907aab2f14e42998fd8822b14f40b48114ab2b0b9c1718126ab27124410b50938ba617a484955918966563e0c380b2ab1b051c0b9878f2b17008405955898492) (q (ReplayFast.packedGroup 6 0x143407089708ef705644e543fd9782377408a8bc11f1e398401783fd01ee03b43bd971d1f32022c2ed883123ce595c0d8480389ee26a23bdc05d095e113cb4185050a12161c223863d0c861dec44e808d106620c440a91e72ce237140b1966f03611dee6698cd70b82179c7cf86e121f61dec3a1976323790ff608a8f8f00ba12bc22784470c5e5a0c27c802f1f36126c55d971d1f32022c2e48533100620ac4188f9f11de4394370859f28d654bc3c88f850ece0ff43008808957704547c7805d095e113c223863d2d061a340428485187e04ac0968f490a924ecc33f87590ec6161455d8126987f04547c784af089e3e6c2e7849b2d0613e40178085011620ac41888ef23ce57647a48549276603b44d381b102c637143c78129053205349584abb818247c255bc6ff0cfd1dee87d86e1031a16cc84c877a900714cc24d86bd0f26200c34888fd11e11dee19487450cf220141a9862b0c521dec180489d8c564862445c9ab11be5342438c82b01191ea699696968a8322742a0443b8d7e4cba17cd37310e1045617c8bc11ba6045417c8c3f087610547a990f521f2098c7ab87a91eba056c3ba92cd2d2e222c7af47a9a1f2098c7ab90f502561afc24b84151782052c07b8f3f0f522e0c23383571ec63d7c29897150dc212cc2f68871102a230446f959f097a13e428e85b5070e2aea445c9ab276d21ce9f09586908f098c87c42f9978210ec08a8c3f108e125c17c8ddf21f2098c4398dd885f31afc24b80491292236446f88d711b624bc45e81950e62555431882f9033e10547b68cbd25f214d444548738d7e177c3ba969f0979211e21d809d187e045424b8bc1108e37546ec90f50296374435f85e506ae12f4ac29714908f10ec61f811521ea549446b88bd2b3e13e424b86bf11be24bc46d819511b2067c024868d010a052c01e96950c362e1427985750ade2e0c42384b325ee45bc9c285b52766031c0c687910eba19fc34b93890e0a185c13886e121325d1c01548479ede0be601882e8822b3d6c21d8415022a43e41318f8521ea04ac7cc815b0eea4b349148f9a822b10ec66b8c3f1ed643e41318f8521ea04ac5e08ddd19a610cc346814b1e920d5cb8a887110e6230442391f52b3e045427c8f9b25ee0be4a368f9e85f3150c04284b327662f0437085ed05f216d49c283d5070e1d7484c867f01ee03b43118aaf152a07ac55b4c3faab210ee21d8c3f1cc12b363c98acca663061c05c4c3f88762f0461f8ddca43300fc242842c987f30fc0179218987f10ec7ad4c3b8a9e061c998443b88765d7421d974f03ca105461d8c3f0d7e252446c88d725f2067c45e95552b3e18c427d888a919f0d8cb48488b8d7e5a54343874b0e262074485862088775d9cbb48497082a2f046028c010d7e222c2ab95252b02236446b8001033e4be49b488bd087610e4343969524a618c427d874b0e26233a445d6ed1bbe222c0475769892e4dbe017936eaecf5d54baf56c584be5b12baac02f2b014d3e2e0934eae9f5d3c7b58bc11baa396424b802f26de3d4aba7d74f2eaa5d9a9c9d39324aa5af2baad7552eae395a5c1cb832a395d5e0189756aeab00c4baa468f8d1e4662bb3d7671eb5585e2a19616aecf5d3cba28e60aecb055c24285ed0afe202427997638f3a1c2217cc3010e560be2bb0c3552ea55d765e08da085f30bec18082f9068619c437883110c915d3ebae974eaebf2f046e9575d9782368401984970d7e569abadc35502515d660eb919904ba09c41aa95b7ab6e02e2babd34b01195d5624b936eaea7061c88a4903892e13f4a8e87931186240c2cf57518a9e061c091574f97823772ba6c3572e295d2e29c813110055d2620a85331197232ca8e546d8ede51b2ba3c2d300b643eaba2c03124315ace3b696b2ae871b8c2695741951a52bc577573f8a6609c488f573d8eea15aa914d2bf11e254ba393c72706014866914843c9257125c34a892912564384460921904b1498e48d9694837b06f4931486590ca1a12b9dc36711b2508ab9cc08500a25cde01c9154ae6b125c3c985cd09fa1692b99c1332e6300cc048572f8c022982b96c8df239d5c2e7e488f0ac775c2c04652638072116c9314b83918258ea5adc6ff0f112c565ad8b1503d62e0a5e0c0512a8924e65e7893917815c560eb825cae170d9cb854901a4aa5a5247bc4fd02d2576429e812f11fe240442288c12e2a044a088c8f702214bde25992f6ae5731146218328adf300dcb7c5721ae42058409157298922123c7635727a95e01fab68c1732da15c9620385fb03a1447688e8133027e3d2ab91c1290246051491d56818f065a02a66c77d29995c86094812307160e4416a50938bbe424ab8fcf59025a3d1ab8ec13b1f315c6e1be8af8ae334f1c0465717ade6374a361c6c31bb151b61f18384a68b08dc91c42438f224d1211bc243046e0ca2569c16715a651b2a9ec38b0251115602b84552a795c560049252843b086410e8328ae2704ec7c3571188c60692b87c1691dd52f6e27e85cd0f262f6a9a5c48d26955c362488f3a8e3b135cb7d84810bee435c38e8b04851f124ca0e828f014d5c2e46c9426ae1312748e2455f8bd6157ab83c45708894bee9fd86bb25f50a3e2e0828ea5f72f5497d8de68b47127c29e816d0b455c160b592ecae070d4407c47a9ad46495426241898312) (ReplayFast.packedGroup 6 0x245c448469f85c60b8434f86a914a62914544836f0f75104601f966c81eb10440d380f501460ab451693ab061a079418c82572ce24e5c1b388d90d9a2524ab58269141128b6b9c81a6882359c49cb8833102a58b20d3c0f50146069c2088277186910462088c87145a23641b3808f27ae04ac9878c84945b028c20886cd239e321a515c949192110460518277034d06a69d080012d35069e05186cd01ea028c1568319062e0a8c50a826b146a28cc89588df08221ed42638c4906da028c1568a1505c628b41708a2b061a177c2e981a7145e0e640d48a3914764edc5e294f4834f312444090b511060d9c07a81ab034e023ca008c34882328cc624888306ce028c1568319062e0a8c1868411145e28dcbb54c49910242d4441836701ea31246cb8c86946f03d405183e70356023c63e4a3381460ab407a8319062e0a8c51a8a1504d60c6c15d82b9044628ccbb58a372bfa177cbb48d99295a063a51bc0a3055a03d418c83170546285413482e505c231246438d1709261f644ae8a37005a196c104576b81465db41f3976b190d5db60518cab2ed7124c4ac84c2946712e405182ad01ea0c6418b82a305c228ac50a826b06da09a40f28a3529aa0aec36986e70f6a449451b87f10fce1fec51c8a3b14661c543ddc7bb05d9329e13c8ca6aed30aec0d389fa9b3709e46cd407584f2364a039c07500e600aabb1c46329795cf607689deae6f13bc4754ca784ee329ab4fc043287159c607a8c3ca6ab00d404d4a4986f62c82505c229197d27f62498959274503d62438a49297632fc524897b01ea01449aa89fd0146010465b8a0b000a33346408cb1091a09dc0b391b2a6ab05249874a0b814625ec02889fd0082282c648849304ee50e4993d0af2331282e05184870ff2123436695e9264d03d665f830d0632028c156825712f60c5c07a8c0d045200c436694991a0601741518a0b190d2976366949881eb0c6c18680f501460c641568257180608a407689ce949333240518cb7055a0c5c1868409007a121c38086f507be43e487a8a4904ce1e342bd935494930b8c1708a3f947e29241bb8a5cacdb30c41148d38aad730741148d22941709dc50553c386ee0972409c81304b91fe630d939c814733143fc80a3196d27f6041976292f7020c01e915481473204249897b0146059c096956911b24f0c46b40a392f6028c20a804f13fa5bb4b368c0893fb25ecab589fcacdb124c17182e7261e04ac047882b216a029c0b1976e8147028c4bd96ed1805028e4bd80a3105627f64fe930f0256023a4fed39719ce576412f919f19d125e617182e72cd9028e85a849305c60b9c05180a701524a1c0b1976912f20a349da8cf692f3058c17182e72ce1028e020800b21d20c5c18d9737010e063c12c80a312f125ee4bd8c3d010627f4bb5976d2e7a020c01a917d216a124c17182e7014e4a1c0b1969f2ed333aca848d6ead3f124c85a80a702c6020c01a917d2d3e177c20a97712ed223648d5819f090e026c1318ce90eea2024344977589da5dce30d8b84aee30b8c173976f825214c444c569f9ad6013cb4f92ecaedb5dac249976d2ede010c601576fa16a0b8c17380a7250e058cb38576d92f632c2bb5c9fd11ae544466d5769aa2233cab41c26302b527f661e968312f7124c4fe897b18ce5d3eba788d72a2125ee18b831b0202063c4bd5763806a45f24bdc08302ce124c17282e72ec600d44bd802b0082029c41c8cdb2ecf124c833576399b64d24601575d91ae55a24fec317063604040c78c3d013a27f2ac7c263012d27f6ac7816705c627f2ba7d0b521622b4ab9ec0412e6d4c3e18b831b05c60b9c090930f2b294c4e989882aadf3551ca8856ed805e51d2b4fd28702c6363ab41d58b196159c6094854f19b9363e17182e719e654246c7565791ae4f62527c2e505c2293a97dc02f092620ac4178367216a065446c92faabb30914b7c47f9996e33143fc965719ba5764227966fa32a1794a2855d9999a576461e936f891a4dbab2bccc50ff22f04b2b8c03198a43e4131830d06360b8c07a8cb119920d5c07689d6acaf0b8cac38cdcab1f0d5c66447f9998a12e418b831b0b0e1fe40c98e1912e2338408a8ccc8ff333145e087f919b654cc46c83672b1e30f48d590f5029251ac66455d99782300aac7d37718051fe65e093890256052c2e9848f180630f43fc8fb4a2fb0b94173917cab17052c9c455878a9e562a31ac32d06de0d7431a55098a9e04a2a56c14d271151b627b9440a76f1c54a8453898a925652996c05d095e0214b418447134e190ca564fcf825a3f3a958d397215a5a52914c00d27e9162e37085090a0a18f4321858aa36f186c8db857ea3eb246c47886850aca186c276842ea37b189c33f4809827a5cf23bcd2bf10551d0e40688090e8a1e8c194458ba1f617b43a187090f3a1de21fec1151782162c6ed858b07fa0454baa8e5e987f00349f0458b87fa2f0461f858b1b4201742578bc10bca51dc46c8367011e04b4ac78dd0a01f113c44e458b987e0ff45e08da1178254fc46c88d706ce37842c58ddf2dda4afc003808a8b172f04a9f85e51bc201742578491089e2274223900f1baa18bc23280330b15403e02e84af088e18bcb4184f90d7e124446f88d7125e23bcb35900f0b4130fe5e080f701da113c4ed4ac5958a2b1c37086069577))) (q (ReplayFast.packedGroup 6 0x1f2831c47f20c55dc63e19770a76f0ddc9db55b3890a56ca11dc19b0229088611d8220ace71054b3955f1833657c2ad2c5df2b49340ead88d02af6b105497c4acf893e2b3a9d8c5ef276106b60a781ac949f00fc527541189025042b31c139196d553e252954ea7975ce49e552b98302598a84ac01725bd037606e92b89a0f028c6834a51893229422b8c4b1212915b62b8856c86b30b6c1ac42f7ac0a0bda96bc47725ad5ece3ae847caf6320e41b39396af5f050c9ed54e9845200bc9cb90a9105e002ca7457ad8bb65132a81c4a3293e120c01a95030caa52aabd5c12b0c295ea602b95448f0300e4315824d085e08144ce8780af4f448c7da57a58e5213dabd1c02f26963ed29d8c543276148d6027879f09621ad435782710c5e48d2999c49326655e8624a80492c9f172cb27579f8be630cabcec49d216a22640069286af3712d405a93bb15a159ae35f966aaacf126cab3562f882a58ba8c0c4b123015e661b388d92c395e5e1b39542abdf11fcaf75795830e2fa2934c62f0d614526028914924d145b62288057049a18ac3c09557290211a48b65793a30e5e4632f8a66af1f11748d84ad391b22b4c46b44bb806212ea5ebc22917ad5e36114824a9f6f130499c8fb69507113c541569b8d9a5a6ab74cfb300b20a7436b91132dd15e2e01795a6a60700c4a3a4bd580624c0c5ea53819f6602d49c04a5d845229729b6c48d26d94bc697890c4af13068c6ad578788be435abc2c89305451bc638186f109ed5e0e35e90c0af031164924577f894611342ce51f3894e47ca972c49f25c926364c6883caefb110c3a0c74123e15dee254958caef3117cb47c6df2d1d2ea609594428f7f3a9c3608eca8f731ee43df8ba8aeef4504a0f560f82da1f6a5f8d60f040d2fbe35183d30f592fae00d802100f50076011801d00f52ef66cb82a497731c1c8ed47c7878a0f440e747bf97de2fac5f78bf08f731ee45f58bef17711ee63df87c70f722ef25f8c7d117e12fbe3eb87c317dd2ee63df87b717712fbe3e68beeaee31edc3e08bb0aedf0c6c383850caedb568409d92c711f60004bb5cd7726e9593eb2784beaed3052c87a53338b9612fc7d6d3331f595c4600282e8ace309dc4ae4ad3908a42d4569566d80a25642b09c4ab2bfb015c223865100f555ae41c88bf11b255aaaf7c45b0d6d56ce22d9410845f20ac85a90f3045d55aeb7793faa98705244435473ab22061cac3805b2bde48daa2ec6c11b0d5046252945ca7ef061c2dd5395802e10aa7efc5f51fbd4da604194412487490c6cc52fb8d9a52f4968c8d9033e361a951d4d7106626ac8bc521d8be24fda8fbd4112171477e36684c6a3a712449ec5145829252da5f4c05123ed2efe0b392ec9767023c41989ab0d111f6e24e84fd23be507a3eac71f25a11f16399860b2c25035e06b87c5175e1f1c5f447c58f8a1f6c5df40d78fae1f543df8bb281ab035406b80b28233036c08c91d2a1fb1b247c650c18eda459a6f3c543238e451445d4d99890a4e626cbd0f707a202ca68bc037254601f2681c4af2b65321e02181672376000c8e24c338906543a60dc4e701ba031a4b0c03b12c12df625484d490971c7c1cd41a5909621dc0d24a2d908a4384b8888c8874b00ccb4d428fa72a5552082c105190106a622890c0820b0a3c08281a90d7e343469c41a989260b9c9fd81a911b20a34619893d19ed041614782e7020a32042498b7d27f6236451683a5186624f46734a2da7f6236424982e7145a30cc49e8ce896fb1b246868d3a945b124c17393fb22c22364619893d190e33ca1d2c0a30e021bd417182e107f628b412f81530f0e0e92082c28f1902041460d88d91a1a028c6738a33034e2df260dc2e706ce30cc0468ce7005a340a082c0a3092624f441c88d9283a17040818833105620548588105014e02acb6d8009008609c48a3909d184e4fe460d41058e0e0c6c0b1816d020a1e7c87585b90c7e476a082cd0d1a69040e249893d1072023404780050002001c0538103020a43f412e4d0d807e340e1238a4e990f028c5198cb098670d9c249808d011e001c09592e2927b0d9c046800726d10a3e64386bb0d923204019808d06ce2364a0e8833102a079404480a3233209c46818c33051e0fec13692fa851f00cc0468833102a0d9c46c941d105642d48cc8271014602240f28d03186624f4021882f032a2f5411180e5051e0b341368153283a175c66d4c338146075c12e8c330bae309c51993f918120d5c60d4d0384a65a82643c0332d363202624c05d095e111a5e2c00521a12eae2498de696fb34bca998d34834f153c17182e7034d2a06258921c94fb237ca394a4da68e4b6a522d42f268e43ca521c22921e128de04282e505ce530a519c147271128b617182e107f6097c1d14a0996fa22ca0d6c2e305c2098c0d64891949a290c1bb8a7c8f77121c34fc14324dd122e37a87070c56104627b8b84835b0fec1d141ab807a30f20d3c177025103d68f082b88147069cb9c9671014623641b391931805028e05180f52ce21b340d3942f098e252426080ff091e06ac8e78d028357122c04283170e0e0c6c02e93ab12e24554138802d011a459c41989ab22561a14a6a82bb05721c4c208869f08961eec34e847d0b6234340c98bab035a06ac08e89ca8f770b8c1708a53148a2a041b782ed1282) (q (ReplayFast.packedGroup 6 0x2c945958b2706720fb44598927a2ba172ca7a48ad87ae028c0cd87b50d760cb44d783af07da22dc45988b5111e253c89d915d124e4b7445687670fc21fc434389b3169e246c9d6959d29e922b63da80a506320c5c186831b05c60b841d38d5f09222ca445693b7271226d45768ce902125792594d505136a2bb45a695e50ff6156c5a44b078e2a0bb40f28266935f0f5c051819b014a0c6418b830d06360b8c1708b0f15ce2c1c59983a71652357c4568491135d2ca61eb82e30146066c5838b33065a1ed42fd8b2f16521f9c59a85cb29fa457c9d34b298bf60b8c17083a70f6a1c0418b8b31100e44943d981e512e6122413749af85c626bc35d85610aba4d0a583c32d0f6a1f843f88b35166244a49d34a4985c60b84583837114912c1e17182e115ca0dbc57343758ffa1fc459d41b986da1ed418b830d05c60b843f687f7100210245a88b3316522d345a4837525ba2bb44a581b922ba53c4583521385c60b84909981385c60b841b9837d1641602e05286e6b0131a140d19438a3b31dd48ec569b889a4282ab6c8750821545637a870710ea13da997d0af282547de30d93a4a22f220c6c1d0e1233135d601f96049a8343a48cc44118dea1c1c2084d07822e58ca60bc14f21e92ffe01d9604945711fc22691f6814b1aec36b86d514561b4c0528c1717fd315e24989590981305e05186d70917210c87a90f9029e122c1334bff8daa334a51cc44f222d029651c8bff1a8231946c68c21193200bc8c98833105626ac89590b52ce2459c24e91790ede360c6be8f85301255b415d80a51a0e0f5c0b185ef02a607325ffcbff18fa315c61a8bf90086305c85a88d72cf9305e249943897ff2ffc6458c171a7b124cbc54bff9aea2ffc017919306ce23649d1969b19212ffe5ff8c1d009e34f26bac909008234f48c9836711b25e2c249967d195534f65ff849304ee50e4b388839000a545251cc68d049e334c16b8a3918be2fcc5fc8415091a0124147894911b2235c997819f21c2232445e93870c161a1c3a5843912261c4c26d8718947328e4601919306ce23649d1967d1ae928e669e9321182d28ae515824d149d28ae36986d50dae1aec5159739147149560a78266947328e47c08c8b1a82124c05188751a8a1db42ee94eb098528e69da8a38948f291c1b78a5494730c6418b82a33016028c43a8a391956324464f848d1a7717748bc925527e528e638086f5014621d43c38d3b1aea09dc6b5876d147134eec0694dd1a761774697580b9ac6602c6944a2ba76a1b5436b86bb007228ac6a08d631a525ce4c05d80d193128aec078a2b010a01448aa4a2bb0160d9c46c93fb145560462f18f80b01f315c62f8c512e7230d4c06c277264e47f2c05d397197d602613b8c98b00f242400b844f13ee11b433e842b085a137c57e5805802a043c12e51379ff644dc7fc4fcfa0123f3c758580387921ebabfed10d2ffa398ac00c4b32fe93a9e3b68ea6afff1bec27b57fd9cae04c472a57fb878e0f14bf94fb789263eda23dc47b00555fe61e2821896070c94581571dae3a3d6abfbc5d90b863b22bfac05b01655fce02880b0a26f17242e28ff694eb15242bf4a0792ca53d2501c5cb226d166e7c281371e91164e234846b0b75163e2cd8593140e163c50145938b22164c53a57f1878e064abf7c48912595fb637284d4a23b4474bf68e5c9bf304546fc5693893e5a4a537c469088d08fe251823e8b3729fc537859b140943f687e8f84afdb447472a81371cc52d2e3db8b4aafd71dd45d9541980b65062bdfc02f10991d4602d829501610efe3a8915d04f20efa931d60d24c5584eb0997beafd311348d7857509a11f6e0b585c90a661f6a8fbd1f72a6d1a9e23b85bf0d421a9c1e985f10f595f9e33e847caed75dac47d57e58be246fabb3c5d90eda56f28e5c76d239547de02e84a323ee4eaab84c16b2e114ea623b91c692a317ac2a1817f2a9e55f4a60895127524aba927d3770276493aa6ec49312b24fca8ddc49302ce46ec05380112ece20e28a5d0e1119209e48a540d5896a014405a807900f6365c06a94dcafc71d743d557e18c1230eabefc45908fe435a92bc5df24ae4cf2beec9710166016428847e3869a1f8aba4c03100cd58a642290e12db121261ab962903ae212247bc49511ed5b2629c911e8c27184c0f14c338d3215aa4b6c19f0d1124de3728c328dfb1254ba4461783c61c0c37e86172d9124d6254847c899324d4397423f894e132433c866f047e19223cac7950da224dc4b64c338be230cabedc31d061e095abecc1a512495f5e4329334a45b069447d485ba45a059c00181b110b649f2ba7c4932e9d2d7625285f302fe4bdc91b84d516ae2d748ed57d591be4f62be9c13124b95f460b991acabbf14ccb1795deaf9f00bc95957cd8aea2982be5c90128ed4db6024936caf9326fc23b889aaf8f17acbe2c4a5099d5f0e24186b697df10640ec880e8aa70a8460f45518aa6154457e4b5d8dfe152c5f785ba96af16dc2dc854d17dd0dee1bd8b6d07022d5a1bdc37f06f62d7249ac9350da14406399833504224402902c3d324095f0625484cea2671c4489992dca25344a496e4b1b87620ebc58d57bf80ae114401c91cd00f644243288448a847235ca1157bda8464d1c94357bba50e4d1c9fe57b9890e49ba869c03121a55ede01c845100ae) (ReplayFast.packedGroup 6 0x104464c82e518ca3084017969288231b8c007440b972a2e441b78b9285cb003c371800f2ab2032469480c91932047424f897b0082437215bc28d27410326064811d0146003c35d810505ca186c15b969485cb0b94628803f1aea0b1cae042e590861042064c00f020a0b9408e86bb0192102c05188430dea1c1c262c44f28d9102e35d811d001e30d43708c7d2352438484d40c986320b5c18d806312f62fe461a8bf318be10ec018940f12920a3c20a94990c3e187446c82110456079c9d08fb7033e4be400a829101925a5c3a584dd08150b9600782e5020a003cbd480a506321c14324811d0dea0c34370825308ba0e6c63e8675098a186c480446f946e4eac01f8271233234e2172c035014655b4243865d2a2a10aa08ec0a519c1024e152957c80eb2bdcae396bc801f11bc0498317014a0c641529495023a331425486bb27ba136491b801702c615543bc8797001e309c03a9193106626ac89586850c360b92007c539026a11bc0498317014a0c641529495198a003c3f08c30801f331404980a50d7600bc8c991671066451c3b68815001e434436f8d9c8f2f024c0528cc518ea317c6338497082a14e4af2876d0fd91de6052846f198a0474049831706320a94a4a93dd095248dc2aa879709b2005c35d870105c61de463a8c4304f2561c3d98c6d14761e4c3f6c6df18f91de618c93dd05c61fb46188c09184e303460e958729ae10543bc8c2c8fdb0c649ee8317054a0c3418d82e3232620cc41589ab22561a1430d82e500ea09e467c95871ae6548c6cd42e585ca0b8450a82b92c3e09a23cbc319062e0c3418d817f02e633d467b8c092e5633cc675849b0a661054928455588de0c5c0528319054a024c25492370e021c1433f8085090224d42a4831b0a86064c22c859c823b024c23784a9010a0294382870106320c5c18d8483054a19fc26c9237126a005c9ed811d0aaa466c3cb455588de024c2548317014a0c64152923709b2005c9ed811d0e021c1c2aa85a90fd91f863f08c1c8fdb024c241846f0fcf11649e947e1882a125c98247978a86064a3a7d32b10711d268c990ad218911be0498459014a0c5c18c82ab08de28c2388c45f146119a6a219255292516661348a148ac321ac4aa950688df329c6a9828d19150cc624194ba81570a0c24f94be8127334c04980a50d760c6418686e70caa197c334866b0156095c37a8707113a200a055c7b50146093418c831705ca0b8417397392ada4e744ab82ab08d211bca4e807304d2603c50a89d1142e28946538331226645846a2404d8922246c47e8731124a222485a8283159e437c05582bb29aa0ed49148599009a1d3c930455b89221cc485a8283159e437c05582bb29aa1d241da92290b32013493043bf806e58121d1c60b0703244c199c90d0c4106e6a8a94408127334c66280a50d76028c373809327f228cc0dc815119c233246588c3d2afe2f4a0dcc0a3014a1b9c35d81b9198a024c9fc80a319c2332419986870d0a1d9c30d8b5504d621d45ff8a0b18050cce0518a331962246c49290b51aee2f4c61e8875180643cc1148c81271e32fa049c0a319c2564c66d8093070230f48b08cc906661d9cb4b9167123624944d580071aee237c9fa808f0ab651da1c0c0a305c60b841c08cc907fe0ccc1d1876704ca5a5c65f83bb923643a4a67438199b6028c38086f506da1dd46c3878d123626ac46f8381026e32c40d3948319b90e064d0960d27ea32c429895948127336c05187010dea04ac1c08c3d0286053c658878d199214e43ba8d872bca248420a89b721ca333404a8093147215a21c0c12b011e0dd61b388d923a50cce17182e107fe0e9a181c5d72f950ade4d58a7c83733314c0580a50d761c0437a8cd301460c0c199836d056e07941c0826f02a21e340dc877519b506e6909837503722cea1c0c2e305c22c3c586836f06ee2c441ba81b8856f0adc5278d38856f04ac051838104f20adc5278c50856f0db438086f502a21e3490982b71106067c6c386851a5e186c5ff4381811e20cc4d5912b0d0e604c15e4333866609e4670433386660e045278d2087030ccc051819b0f6a0c6418b83ff054a0b8c1708b1d16162c6c58c832d07420fb458f88b70e2a223c176433381460c6418b81e51992053c152826916150c0e18182e305c2292457487fd03720ccc1bb837915c90cce17182e116420e0457343038f6a0b8c17088ad06062cb45908ae70fda1ff43fb8801166a2cc45998b2f0e921c4496e856129f10c0e45680a30f6a029445988a7077e1f9c1998303077644cc59c87ed169d0efe3da86bb0ece1fdc3f087f10d0e26c459e8b3912364eb496e959d140d0cce45680a5014622cc45387b505c60b843f3879706664b74892894b129a44641df8b1116760e9c58343bf8f6a029435d83ff0fda357c1df8b51160e2c5a1dfc3bf299e478415b47978f6a029435d8b39136626bc5a683ff0fda256c3a68d5f169e45741df91690f2e0adcb3288808fcf1ed43fe87e70ff62cf459b89b5124e256a453c7b51146229c4a7896325ba26d44d7cb390fee26ba4dac7b50ffa1fec1ba8b370bae4eda4d7c7b516722bac5a68801276e15845a348b385c22c8c1ff89ae915b028c0cd80a505c60b841eb88ad164222cc1d389af9abe0c6418b82e104f20a9458c48b3875e1ed43fa87e10fe2)))) (q (q (ReplayFast.packedGroup 6 0x1b34ad34ae7811a1d1c9f94ae5890a00e422e939d0856188c31484f302ae53342c14ae1811a2a461b388d916c929f685a8899001a437a49cc4fd0b9a1e4c49c4a4f89e629260ab95d094771cf439d84428c3312142a2854715fa10a427a847108ee055c31e86190046111a51cc03f171218ac7138a25a85a285e0ab8a1589e647249d9419786260c3c0cb4a0b94162db43db8b6a94171f0c3de8b8a940f2e3c5b787cd171927be2a185ed1bce15fa4dbc65f00f526d6299876d24f126ce3668c569363445c15c48a58292563a429c759236916c62d8945687730ee48b4816f10a622924d7c3c7032d02c6b1e8173004202c24d0c53309364d924c3c47f085126062a1950092f7124c05393472a2125e62e285332685259e018937092b7153c09148dd8b8a14cc46e4955851a4b124a7c6d704a628a4170494d89260a344ae800500024cbc12c412188fe1b8c090492789da547a481d0c51236249485a8d7721be000404648b38072584a456c2290ff9229ec038eec913f49649f94889829a4daa440c4a50a9611f2323cd97032501860308647088d21ae25a856e81eb03d4a6748038a6646743b685c726c624823fec6c126311fde22f848321ad1fc6366931e8fdb175c42647e181a603e23dcc45d11391ece99496968adf15d42b7857b11a91e5e25a96e88e0b43e4b4190f48adb13d42b6470188fe116421646f5978a0232329c77527cd16b60f0870889ab03049a244c5853a088425a86d7048e3ecc91b82d3002e008cb784475a1ee01641679113046d11be01d8098884f0f243ff440b881a53b41e1812485db1c541be82ec87d31c7caa5435b82360d92071c0e328090c3626f931682bb0e540ae42e78eea5a5a171d0f92bfe43d2170c2e100aa014cb2042e180f201ec12090b285af173448142c9880e3f7a11fc497113d081624f889e83d7091c10241ab851a00cc4ae4063998a018c084c10919a62f0416441098072003c22d957503f2003c37a8319061a1c1c129871d09ed018e66280631a1a32fa031cc030212331422c81ab08fe047400787050e021bd418c830d06360b8c17381eb2d12135caba81b909a65aac1cd85f900c611d411f9155084e1e1c16b8127037604a216bc6f5061a0e6c38083170f5e5dbc66d82d7026a32c216bc00f13de070c3dc8ce483d7042466281ab023a07ac65b80ed05ae04ec9bb85db1062479c0d88c8102d6337216bc31b062e065c6408cdd19b618544bc812d196107ae22c847f001e1bd4186831b094a5f1c26785c10be203f41cd82d7196e00cc0f58c9f286e32420f5c0ed0b0e00cc0f58d6b093247140b181671b1d0b5e37a830d073632dc2e08033001e0b8c17380ed05ae327c655813b26ee493c41891e721ca06c40b182e12b7a4f9cb638c8485c31f443e68ae085af03b42e081eb05ae04ac096930f19e50b5e07685c10b0e0b5c0b185ad036227dc42a8d93216a4bba16bcd8f02ce2a420f5c043001e0b8c173813b26ee20bc418819523ce5d240d8822302c6059c33c861b17661db4a848cfa837317cca8741ab88fe003c090c45921b50426662811d1a1a07ac0dc8cd3014604240468833125e06ac69181212b02339c69c81731c3106ae686805d095e4eac2278fb3088e09c40878d388243028c046882b2ce634d4ac0931b1a710426662811d0372334c68681eb01460484205808d1066205449781090356017425793ab089e3ecc223827108de043e317966a8213028c08e8833102a5b0441988151056123420a81d704ba567444c8c2d021e0424024920a83573314051819b001e0b5c1708bf503ae0234419882b102a466412e8271076e0d5c1ad957d1ab235bc1fd959d05a6261c20c84171302088c19683e9215222dc30f88ea82430b8c17381ab02e611c40909237025609c404895f51065102e0518c09011a20cc4158815117a4664138957d275633d4675848f082a22649e0858910990efe17182e70a9e50fa164c105023906e60dc8cc483d700bc0198c10837304740828cd283570b8c17396d2823b04740d58c3c835b1c1c37a84f683571bd4383803d090e25ec0d58cd3013206b40dc857509ed06e600783190636135c26a845b0952018a0d6c459085506ae007957519a5047637a87070146047461e803d090e06b442180990256050c20584c5192235ac6ac8ceb0926341a08ec1ab023a30f405184871a16466c0d680990256336c6588539091a10542338cc8823b10cc0518319063630f44bd806308ba06e2064c4812f8d02963b68f80801f003c06486e30d76047437083170e0202943d681eb19a62f041df840b059107ae00780c9062e1c0405286e10f5a0b8c170844f2756312416082c3057e194c3258b1316c22d645b38b7b16f22dd40f5836f0f864492205c03d146e33321dfcce5082a4e4c66d849101462f0418c8317061a0c6c4218a3305ca300cbaa8c6d2e5614f42e8953885cb12cc2f7817f23810b2662f97551839032600786e30192047400787010dea0b8c1708c9905ca31941df82bf0592098c7c2828d0dc236343c4876f08150efe06482e521f23192172c0c919320b9408e800f0d760a341df8d290ef3426c40a8833272d0efe12295d9077e097c30d8f850d0a246c49290e91aee096412d800506ae51fc0488ced1afa28ccb314555a13642bc8fd441192ce464a172c11d0192) (q (ReplayFast.packedGroup 6 0x6549e08069019a32fc9d097b505ba0a4426d8248997f1afc2468415197e3bf2672c48d203634446898cdd1e0131d665884fb1eb2123463a901b1a2243e4131900319c34f64642c0310092123420a88d911ae236c4648c85117a065429a85370c3e55543e2806a99bb4f6466dc0310092123420a88d911ae236c85a88bd032a33bc9769555278201ac10983bd01a208ac44b885111924f8429c816e999b16bc3584cbf833e23246c38539197e3bda664d2990b7d32fe4528f3e99633d6465893511cad32de27d8c751ec132c627d95591ea532ae02490b5117a504cb159554994f4ccc7f84c9f91765b74b034c99a5762c5a648c48d27b111d6130829d096a11d2485d3a916fd1dae9a593968ea71514279882689f713ec7aa46318a864d3227dc6cd1eb254ac7ac93211cae1d4c7ac8c911ea612344a488d7117a4f0446c819f051e18c439994d30f524314389862112163d5c3b58cb509f532467ac894911b243840cf828f0d0e1a14389881d8c160e049c344fb89f620723a9cf590ea63d549d188d906ce464c72b47539eb212346488a5d1ff21d4c7fe8c990d761b247c08ca7193e12fa653c4b9163d327e20a88d911ae43849f088bd23323fecaaa82710f3e49a264ccff90ea633fc67e803100921234a4c89490196089411588d911ae236c87088bd032a4f0403480cd1143075c97e91988ea733fc67e80310092123420a95250d7e236446b88db293222f4b068195044a08ac9e08069019a43840cf91992e2a5ed46c3828b0ea6228252ec03114b932467aa8f59091a105464880050d9a4e8c14788d90e66067c8708f5d1b0e2324343868504b2097429b85350a721dcc305827505b61baa648c6cd19221a34024848d082a52644a4828f11b2235c7ae82dd10df232429a819f11921a1c342853710dd324624384150d9a252446c88d7033e438485a8f5d1ec2356cb068d871e7e32448a28f5699233bcc7f58149257e4ee4bb08ff090df1dcc3e246f7827e1bda3d0d38105a6094484c92bb0f4218044374c8b8eea1a1c7d7964c990b075c0cf885f21c2137634493c303e1032e02184930062526c7db84c12742089411588d911ae067c87090b5014e032c1de881103ae097434386850e9a1c4c30e8719082e005426e88c898fb0a34997909a98eb12e4636c1151eb10b7e5e08df91bfd03d613c822901e90b7616e82df101d0d0e396834298af1ca464e445588aa527c9d281f90ca24424bdb4c51889e3124621c63d265930f63008a78986313b4a404ba58eda1b245d184ed0d0e24844d590e511be5d8c2b14ba38d922e1430d963523712e865d28ba30a362e82585c6c1161530b627985808fff0f4c10e47af8ffe5ecc3d74c27811e5b547b64c1d825a483c5df4975aece3e023f7c975025a1fba4bac9751e7d259602e93ab095e09c4087844a871f0e3c4ce470d9292478c98f440d8e1a10323f4c48d137e5022206c3390e5e2594a7e43c991ae25221a6c3c9069a1fa42064c0d8a72456a604c12f1e9d2c767a18f75026e3dea2b0d4e10c010ace1598b1c867b45bc6874233867a08442b0823297ff156444c4bf58d7e3a925f9c7370e7220125e9c279051a3c5a5d3d1db01c216ea5cac477271508565e0821495d7054c5754b1182762c42164c6db059126062f68980847f105411f4b9389525fb25c8c4952bed2dbe3da8b6e971f22949664b8d894a5f92312c62524892e2e31594488b6312a49e4455f8902157a110c29f044107e622d81f889cb13942d84061895a01823f2c3c90fc908be017822e8e875a743a14b7f893248d25bdc4ad2d7d2de635f95dc96eb51448ca4b7188da4b5a582d6fb16091e0622e878096df12e48674b6d8bda379a5b5c0332b010ff60cd83fc96c728cc5b1466d872235721a1c34305fd08d63368208846308d4182823085530f5415442ed865a0bb2528c02f23260d9c5284b6789322c1a5b0c28329412d6e366883496b342d445e96ee96ab1cb41804ad38bbe2b4a5a8c22301ca01da5a7c14f27b52d36259808503ff1534bf341f583ea07fc0154b3d8626453259dc0572e0d2ce61469400966f25547614b35a5a614a2599c03908d6152c4e397a508552bce7d693fe86f7281c7c6837b15e65c6cba04b3196e62dc428d8b78965f1bcc5ad4b2d828a221a595c1450a4705dc88a44098a46102409c813d1cc52ca624e853322b52c9ea2090a109da186cb2c856881571b040558283000243ba592c48d0a52529c25f4b23889e27da590c19f22f1231624b88c48a4f1b0402696968a4756bc72b45218a42148c2938b7e963f3fe42eb8ff688131024b898b111d551026ad78e7e879b153c25993f6878b45fc046415d878e0f1491b40d3869e034c03980fa8237046c1e6815c869306fc90842c586920b142044b1d87620faa58dc21104652c662a18582906b20d40474141828253fa34dd7b30d352c5e95280b896274544ae64b11827a3972587c26329252b4e2498ad309852c361d8820f066a4a82585d0f30506127c9614b0784ee59c4002800104b242bca1c4aefaa6a533a10ad495042a2e9a505c37715dd07e601c81f8940f282c50344d188e211ac2684aed89265c623e6cbe117c61f345d64aeb8bf653da1b0c361074d151e9e3939688f31214a8b84f309ea555c02b8451007211c423c8547147645f4307870895d3) (ReplayFast.packedGroup 6 0x1f474280e529a2236446d88e7176924ae246892a976b175c22e948109da14bc590873f281a3a2a495ce7d0d9a130446c819f08ba09a4342892b0c36255c742492b8d9a13045bb88d90da6067c8bc8e8a8793003473e86cd1d1224ac1e48e40927b117485d492b831600346d28bb51d1239f4366848d082a1174315824d113a4e74742846d04f2534499d892b11b63cfc31788e72c4a24f25dac00d1cfa39ec7448b2594a6549249ec00d0316369422e89571d0a175ca4084ed00a200e403e80e5164a14bc27e873f1d0e19d40c38bb517d115662468415299e591440a90e911be246c9f985592d2d0506870819f0d0e24f4464825904ba157413a814099ef153ca9e895a99d7569480e4ce9a85e32ee46c89fd86ce438437a4979801a395a46ed48d2e4d07de87488bd233258ac9ef41a38c1216da006c1f7031600340d18f59007a4b7c79f8489125a028c20a8dd31d9e013c46e939b197633dc7af48dd91ba25547b048dd99ea3fca0d1c00d192207dc0c58dbd136637d2006cf59190a3d74006877521ea04ac243845d273a510430d84ed0d12248487285d70ad500366428979001a068c7ae90f904c627f40518d0121f2098caac8f6703ae040487a812b090e094c22e939d0dae01fca2085512ae613b425c8a670772237487e85c1238e3e224fec41509263cfc29c88c92a85068e4bc804f001a43e4131955913fa33a40d18f6099d333ac7b349fda03625547f7400da1ea121c4bc849313fa3fd48048ce9297605247f68f3f03ae09dc29c911f001a456a674c9fd19d23fd24fec97913fa3d520d1c6bf034533ee244814b018a4a0267cc4f50c522e120d1d2db0346361a67bc45d26d133d696d93472a4933ce29e960e99d731f480143c98792356a1dcc48d082a12fc46c88d721c223249f090b5117a097429b92ed283e03441dc48658bae53720f7c01310ca07ba1e4d0b507910ade35f82b699d326cc0fb8ef91dfa3bdc2468ce78d9a32c2672d1fd19b742d446b954092f307dc767486b8eea2c9a19ec6d316fd07de0c5975f010625e425a8487007a43e487a8c85243e4efc02892e919b6523c0aa82e31eaa3cfc1388163025612e405b81f719ca4b847ff801300220d5c088c11104b907de79f84b5014614c429e86ad03ee10c44358575067907de366861b03ee1a1406f802b1356064c60d88df29c9336e4bc8c85277e09c490f816321ea04ac66d81491e7e3d7429c8f5919cb105424692e099b7321462590f8996f061cbac4cb19116361a64fc6cd11924f924bcd00d190a25e47ac4117822e57ca4bcc97919235e3c1714979882a43d409589791ffa3fe46488f3f2cda05247fd94691ee9324624387f924c525e687a90f912f232440a48c4a99231b3420a8f3f02b60994b0584151fde591422e853d28c212cc80c49798d9a105480d8c911e7e59b44bc901e9923121c29c87f925e532160c58dd298975e3c1334c479252573a529c8d921c2533a527c8152d851ea612896e68c4f2e2424284b5010a10b4215862710d615b452744c58c5613123b5c29d0dae188c3148665226a1ac40ab91c905a619f427593810b66600a124c53906ae069411f418b996200c47ac82491922062c3b5848d1896311c72080cb0d923a2c5298e8508764ccc74344fb8f524f620c5cf59196200c43b58f59049201242468c9f04923d6427d8cb11922062c6428e85090a311c62580a10d1a0ab465b8e8b0f0627ba65bc0310d92178cb3e949926da2364112822b01d243844504c85988e312c050868d00620ab4024848d0bae4f649b688d911b603a407790e1032a01ac11288a0831701242468e7f190a062c64fd64f1d0d062e626829d0dae028c65f8e8b0f3e22ec358818b0c8243ec64f4c85891a3a149ec8c470d1a3212648c24919623d646488b6b1cad3246018876b1d110d6e7808b6b1c81092627d835b007a31d4124835b1eb232dc7678c9119b64ccc7af4cdb891a10ec7b18cbf8d921dbca7589489923122427d82ad00ca324221dc0490a8622ec2f6843b238d32de1ad848909f6092436b8083055a3d642468065014638647d9829d096a02740b1801700b2425404c8f3f025632dc65f84bf0b822d340c98321078e0f542b782d30d6219445c24b4d89123ecc00b809900b2027425a829d1c321b5c0418543169a06348b788d50ade42645c282d30c524e043c44cbfac52236265bc489192312e4826435b99623d641ad8ecf1eba294e64887a98062012420a88d705ba235c66d88bd0e66555221dc16309f2029c8a093c086b713ec12486d719623d6414e843b06b615043d0c73b2d5d150614e84b5128e028c14882631f66016405a8e190dae12e43d0435b855a1a3436b80a1053a3864051829104c643d41ad85410d92123480e8d1519c115060188049091a10544a49499051e28d452988d711b60894115873305ba0edc45e819510f65b8c9e0443b89f60924051829104c63d5a148cfb3002e12d436b8797013611b45ec4249996200c47ac8049091a10541248557196e3d8435f95250f5210eca4c828f11b2235c46d81e7044a08ac39990b5117a06549e08069019a3b3c9d092ed2f6a0b74407829109b604342cb874b0a8131d61319414849332c401884fb1eb20124246841518ea339435f95250f5210eca4c828f11b2235c46d87130c3a08941158733117a))) (q (ReplayFast.packedGroup 6 0x123420a854f1a661e7c0b192ed236620e441e8271033e23248f386b10d1215740d9864d0ece0f5c4024d8d9a7236748304d6b88ba00d47ba8f891f1a094caa290cd0dc201fc02980551b1a354eb818b049a3f1c146c9974f0bbe25547e38ba51a723e047e286d31aa5323eba7848708ba4e746478d930c36510402784870bbe028c69c8d731ece229468f902b0aa25f2c6b5902c991f177c38294dd1f71227e0fb82af113e121c00685df091a105405184b908ba4e74446861b1bce36940eb8ba52f9635cc64788a51da5323e22e80351eea323c7c68f2104a6551486686e100fe014c02a90fb1b1a0b4cb9f8f889b4b186c6d24de788ba51042768487273a186c2ef848d082a36943828ee50a724b24af1489f890e00342ef848d097211749ce888d0c36227c6d28f05114a35cc7b34da58bbe519244fc45d288213b42ef8ee3026214e444f87051e093676aa08d9b91b2235c87090b504ba4bb41aa96b89b27177ca6e4b51806a014491591a104e2058c15c8b510361363e29988c89ad734cc0b1897a9a67188c05184b9230a12c433e918d18ae4a6a446c45d006a0144530860125ee3f0a0fbc2af001a35ac446845d009e00d4c068d330d761afc7d181f704a6551486690f500fe014c382812b01ca36347d085d32525363687a8487010646143f0909f25a907de36486bb1f024bac0fb905c9a67121c9ce861b1b1d2236243939d0c361174a208083014634cc6c6902904a6551487c805300aa1c1413185511b1e1aec36486bf208e411487d82d30d5a0a6c446841307b1363e34289ab11be55a26c6c04f091a1b34c0441f78f3e07dcbae4d6b855e0034051845d090e4e746b58edb17825e4c6a486bf12f2417a6b5c487273a186c24685e528c9356624684150d9a4fcc680c27511b1150616e88a0855f00346808541055e37546ac89551abe00342ef848d1ad61dd409e941d24ae35d646c84ed2ee625b26b9c775007a121ca20842d1adf13b430d8699101135ae2ef8e1b301a3dd45d28d390dae3e346a98f889abf052487a4d59809e46ec6ac89551be1356602791bb0bbe60346f48ba51a721b5c6f98def1aa71e7c6a2d54103ee235a69cc48d199b1054299930d2e090abe67a8967009e55dc46b90b519de4d040b197bd269212e41578ccd1ee23d947b786d70a9e12c416f8caa999b123445e93c109f212e47dc8fc11f7e1b5c2588cb799564d4c44d42afaaee238464a86cd21ea04ac12582af094115060068d010bbe123420a8ccd0a822de4a3b88d911ae067c6ea8559196e37046dd88a505ce370a65bd0e1082a12e408a8de9257e5ed47098531096632da2a0c00d091a375469c854127e1302e14e87a08a83351487085df091a10540eb919904ba2e9483393e104e20d546dc8c0b2b7630bc70985411c71302e6f48c0b0a8237ca6a2d0e1091a10546e681d704ba419c9f083551be2561c71b4d39891a003497d85df27e62364366848d082a30046028275a1c2067c0eb86850d0e4664464825d20ce187430f876904ea14d43754ccd92ce3332697c6d31f01333625c8d2f199a04547684d3589da2022666d57711ae22f4aaa862f0bbe3b447b880f701da547414e8e190dae277c6668f6e9a430a7470c8d2121e934beabb88db032a235c45e955511b2123420a8d2f01da01bc7b28cbd0d9a21ba697d57711b243849b88d23800a43447b24d21825652941694d01801a34047b64b7f8f3e2dfc23b91c70b7613e40b193c122824bb268ac5bb2af616d229dc48d082a232429d90e1033e1b34246841528ca1a1c46493870c3a187c3a590bc9a270e441664d1180364c42686ca4d285134064b38dde99ff1e442c9492387be248a67ec4b117b2438c23e4c85aaee4ce48694979806a0352006c00d1eb11e6e35d899c879312343f6400d8792003436b8c8508ba2f043cd862b113a4e74234846d1d9e226c46b95411eb91e6e1e4800d190a1e6c4bc4ca78b9621323cdc6d71782117412996fb007212340518c4d011a20ac1b388d919fa12144ab842b09e62bf46538ecf27d64ccc4ce90210f3607da653cef3133a329a67ecc4d011a0d9c46c8cfd2a824ccc4ce901899fb12343f68efc933b12c4246808d109a20ac2e097c88e4f1b24680435b93f21c9c4f442df8f3e18244df418b917e10fa086c45d04a600e431582072902082412f899c801b33f422e83c9031612e416f800d19fe043444e835b129a3d821adc48d1e02343477e86bf19621b8477b825f16ed0436086835a9a1f5a547b0435b86b63bca686cf011dfa4e4c781410d809e123420a8d0d00664e5c419882b03ae205485a880f04ba226497680bb021a0d54298816302523cfa686c94d1fe534062ee958299ff0f240c584b905be00347448cf51c8133f61e4818b09720b7c0068da51b7a25346ff493d8e761cdc33a457182c609c42b843c987923d5241ac92b11b10f2664283c9091a105422e8cfd113a1b343f880051eba252441a893d11b133f61e486cd263e31360198f52976b12145b6842a927b04fc0a04627927a5594126862b00a64c54a1943c9801a39f41e489b31c81007601c845d0c56093449e9565003a007ca1983450fc10f261e4818b001a189c6d2492b833e12d404288c90d0a1a1c298861b0ece50b42b688d48c4f24ac0288e7d0d9a00e4626848d01461174315824d0c4e) (q (ReplayFast.packedGroup 6 0x2149b8800510de578c20986f10cfe11f4298854f2f6a3d3a437c92d1f4643447bd45a59bc658846ec40eb801a03ac16f886f0b4a259c71e8989a5d639924b3c00d0bca123425f88d7216a150c25884851cb2259c50a803908ba10ac4c48c392dee46324c4c0a31312490a193c3270642063c8c64a158962150c46b90b51b3e2efc4df980d03ae368c2f68da91b3636dc36b814d0d9209b451145a5801a179424680eb05be21bc25f88d711de22f40518085096a2d342428a150b4a00e422e939d178210ac30d86230c52285ca328c5a8b4b259c25a85e5091a12fc46b88ef117a2364870868d1b662fdc5fd84fd172210dc6d1862f0a92466429d975904e236a40b186d70b4a1e443584a15890a314c74b951d1722369c736803908ba4e742a4842b0c5228525a6c085001a179424684bf11b2067c05184851cb22d3401c845d273a2f04215861b24861a143668c5a969b259c6d04a53a5d63a5a4bcc485273a368244fc9df13c217b4373486f90de0b7c006956911ae42d496d8e6690df0b7c71e82df1cb212e473381151cb60034529942885bf03ac00682df10de227c4bc92eb2ad2259c46b90b5177e3784a478f4c92f34bac7b7489f90de25e444f845d2882542c90d8edc92f300344bc896710de36e42f2848d097e238464a88d7117a23644b380a3169a13f4929843700823ecc399868d180214ec6eb4b4d99f212d401e84890106123420a8c2f119214c423e91c909e650b4a20861b0cba1994a328d211c2525e6437800d01462d3422e94412a16486c7878d3712f12d362f2848d097e235c45e8dd52a3a3dba437c489010600340518543096221bc5a6803d05c60ab463a89672ad2235c85a88bd137e2efc976941f0bda058c27c918d0b7e15b46ae95d517ea12e48268df30ede2e8a5a6c0a3007a0b8c5fa8c751ece3754246843b197e3dca437c00d014621bc1718967169a36e45fac45d0dae094cb7d9368969b43d414e8e19007a12c436b8b4d0bda15d4a90942d0c9e5102437c48d01460b8c62785e5097e238464a886f17822fd2437c6d71b7e305470c8d2125ee21ba627c6d7091a179407684bf11b623847688195192a01bc1118d2097eb11746449368974b211487096d692f72f04768483da12a3eca16fc0eb12f633d4006883d0bca122416f483d801a25ec5d28967097220f46dc81151bad2fa62f297ca974b25ec35f800d09122e946ea939d08ba5e4c7684ba58d7e12e44a488d921c23b449b881151a4525ee006897b1ee2259c6f183e3291e3d3a1f1c3e32ad125ee0068f7112ce378c76f889f97820b8a437c18d21310b7e22e82de87c74d1c5df42dfa8825f3493742c592463e041f18f7485175fec16241f792622bda075c00d097207dc07582df10de227c145860112ce177c9758db308ba2982145c04f23760a2c4bd854f0962227c5d2879f0db635125d2c4b90c125364aa04b3799b633ba4bdc4b90dae4bacaa08e7911ae12c485a88bd113633bc9ef847704e218bc4df92990d610a2e44f84b9009e46ec2ef8269166e2884aa086010c120a2c4bd4b37b01a39ba44fc04f237612e473692eb2a823a5c46b84b10a9e42d445e89bf19de4f7c30482710c5e5862437c0eb03ee227c437496d8eea25b244fc9551ccd21be67a8e988dd71b243b694eb297915663668bf485bf03ac0fb800d0972156497595691d82235c25890b5117a2efc976941f1cee058c27c854f05be16fa2aed32719dd15660fb8e95166e03aa145c8d70f3e058c258854f117a50842df40eb83ee03ac71e4275833e0b9c87097b52e2a4664be585370a6a0a2c30e861f0dd503ae075845d001a15742ef81f7091a105425c8bc104ea4cf446c88d721c215644378ea51d1a09a40eb919916e60974138860106aa56ea437cbc11d1a4afc8cc8ea304e25e522acc48d267a23645e0841520ce39ba13ac0eb17821174006855d0bbe07dc2ac8ba5001a11742ef848d27e6235c46c92fb0d9a10545f4886f113e09d429997b497d3177c24693f311be24bc46c92fb0d9a01445e084150966153c0c38be904e24b6472c82752f9659ac34b861b0c5e1e44a40830d0b7d15662ef8bc108ba15645d2c6cd09722e922accc4f0bbe12349f988d925f61b3420a855904eb31cc63b8274989f123420a8e9916f239b244fcc6f18d609d2437ce99257e3a5a075c00d03ee03ac6cf89671c8503ae006855d03ee123420a80eb10de323c44f8da7267a23648708c85189e368a642c41520cd313e6278d8f1b65313e25a81870a9e5d6244fc29d0dae123420a957711b2235c45e9555278218bc27c86b120ce259c25c8e6d27c23a5c3cf97e090df177c24684150d9a4bec9f988d910de369c5fb8bfb04e921be2ef848d27e62364366868d082a32141478c4f10de092a075c5df0972227c15681151b6a31cc74c8c77009255dc01888d911ae236c9b690e1117a065407580e72aaa01ac10888a0913f227c647cda912ce3a3244fc5df091a4bec72c8c8517ee2fec6ac455d83ee003425c8e4d0aba36c45e08ea10d9a117444f85e5174b09a45b9962316ed227e0068ec31d2a2f04750883d8d9a533c40a972c8abb259c74a42af83ae4384c0288c883ef003415781f7113e323c68f800d090e4e7422e94411b26177c4aa81d71ae62e9469c8d6b114a05247c08d8d1efa1b4c30d804f0bbe) (ReplayFast.packedGroup 6 0x119e219846703365bb41a64467891a119c0178ae909f63dea233c03b1cb6297472c4383896a047201dc3832ed200ea1f1d13121a50e0e0448433069a00ec16fc14321e904765c48e270c56285c218403b94ee556401d83831e8500ee08e85a500765fbc16f403b87c616940cd8383023a0b7ca698f75025e534c7ba8065091a1054233853d1efa331c01d80a30912020c2198a7a87c7047424483e30b4a24b416fc19b011210cc16f43e387c616941c1811d091212346eb8ed300a249bc09581551eea179447b84bf1efa2364a42884521c2292e0b196d887c70f8c2d2481383ae204a455d2432761169608e8433108600321c1c383196600f452580a3023a12240418089086603acbc78dd10b4a18ac0248431111a490c7a64383891a1b3426088d7216a237c89588d90866292c006811d177e00f445590e1033e1b3405184330112123420a80eb29a65e3c1c18ed5199624ac2d243838866003404480eb007a1b341c14a7b8b4a18ac53d438387be589c09782230d0a0d5c30d825d23160e0a53dd243086129de2198a4b01120b7a525c84302390abe6f1899b1bc104760448433069a04741578a4b2f1e3db2525c2af21ea053c243811d010610547a58f870aca3dec5e08edb009e33d41ab8fa327363e840ff836b08ba292a2b2c1e50abb0ab450842af8aba43d40959559007a524408e848d082a3d2c6ef8f871eda01241ab81d70062119c157825d197e14c429e88bf149e3e947d093c11f4617d49bc455d823a3d2c08e848d082a3dec6ef8a5d27463db446c88d7291643847c38c9f13665984acd8cbf0a623b6c7d18fa112863e9208ec5650e0a159453b8a7b007a5244aac8089023a2f042468cb31e8a3d047668cb10aba551412986bb04e25ad253dc565007a5244aac8a77091a37446578f451e8232c435f8ce094ef123420a853911924f8a526c5df00191cae3958b848acb29342468a771e86121c29c862b2816175c9ec84ed11b246ac2b2812b296e2c7253bc08908660d342468a77182e339c7a24a778a72123420a8c9e949b0224219834d1423305ca9d44fb891a13ec7b24967985638cc9138dc8928325ec6ea48cda6663782446c48d2c9d21be0a192668e9749bc095874a903b55e4a9941ff896207fa29fc53f2745092609b82488f8b5614a6845a5891224b4a69803b001a4b7c2d2478189664cc22d2c7811bc61afca9288df225616946eb47818f021afca9288d911be438489587c52c423d0c1ab936726e11f167ba8bc526e11e067c58f4f025e3e2c7bf83df2746238464a88df225617940db80ed1bc6375c3639614869b03ac00e834c8cd71b6c85344db84d61e021c0cbc11c790d36075886f09b63684075800d10de1f1440e862b2aee235c85a88bd19de5554138862f07021b5c1238cab0ce20b4cb6f834c8703123400687c52aee235c45e93c1103a55549a0816301d621bc26d81e50c5612e42ef868d0cd62d7c30086cd070229e2335c48d117a4f0427c9555097212c43358cb6903b00343e2848d267a03ac43784db1c7a03ac006886f09b61f1431588d7117a23648d585df091a105425c84b5103a091c14e888d0c5e555446493e120ce14c46d98da3030e56ec60f802100822bec091843f0cda594a446c29d048e1b5c156862b226a19c423696df281634d4826481d801a03ac43784db0f8a23640cf848d082a20746d492fb0d9a36ac83393e122f2368c6d98db7110e561c3698391144520763e280eb10de136c34681e50a7e396a335c62b0d1a079425c86d30c120e065308a770cce19ac3058a7b14221c3c1c089408f8b03ac4378e6309b7556400684db2f1e123499e88d92356121c2ef868d03ca18ac5c284ed2bc620243e2853f1eea45147a147c58c562e142768487091a4cf446c91ab0bbe20244b3848d267a23648d585df2bc6374229fc6cd0a7d1d2e4708c9511be44ac25a8b508a7f23640cf86850d0e1dcc46b88bd11b2438440e955489b70034aac978f0d1a123420a8f7b0d9a130446c819f11921a1c342874b0e26136c29f8ddf0d9a0a3c66c87c50495136e7bd848d082a1b3426088d9033e232434386850e96377c24684c111ae22f446c90e1051e2d349e093870b0e136c48a88cc90df03ac006886f111a38f45fa8e670bbe29325faccf51d852e8eb23977510112236246800d090e18aca0584ed1746013c44685df23764cf446c91ab101233d47a78d5f1f152e8e3158487281613b4246800d1db6177c99e88d92356202424394bb1da929365269476911b33d47d1486f81d61054006886f111a2e8c2ef8e6728ee235c95f8e64974703ac4378e63111b123420a800d1746177c5fa888d0d7e2de4a3b88d7187214cc9149650987355642438f7d25f63e24132914526aa37ba446c00d17462fd400685df097222346f14bf5891a1054abb88d7117a2fd45bc951d2ab2121c7be92fb1f1245147a64bf5aaee235c45e951d1f4d165613c88c90b2a1a5a5d1cfa317465e3c6ef4ba3897204545a686c71ef52d3602496511f4121be0068b4d01d621bc733848d082a2de425c83fd0966396c72a92fb030e561c72e92373002531a5a6c0eb1cc621be243886e942b12e408a8bc11bc521be006848d0c565e3ca0584ed0bca12fc46c91ab10de377caf188091ba2259e8a28dd890df12342f284bf11b243848d584ed0966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb646d885d7267609d216cd52511b243845e0803b233209c40588da32afa30446d940f3830200ec6d0845d023610cc0c080eb04a6066c156803b0102283c079894f055e0b642eb9541166e298446c88d7038a067c45e8a59283e0fbc39a84ff2d7a31cc58642d980762fd2157c03b1c7903ce219818101d6046c04080f304a6283c15680630076121401c9545129e255c21580550c36188c88795730c92290452f8a6505b20cbc39a84ff04222c6c4338895075a08f439b8c7914d2146cbe5418183024dbc0c085e5091a12fc46b90b511b20d9c08d82af12824ccc9768bbf02c637548cf819b01461bec22e8039090a255c2158cc31ede3d047b384f3029a2bf41b191148a77006c93f4181855e14ec9a8811b086600340c08dd526663dbc129845d17d62ccc37c8c27011e05dc095895a8df312341b3934f0df1060608d82ad00c610cc00693331ede150c2f786f9011a023c0168dd5198604ac22e9545047a295c0c081cc8df312344158367216a26fc46c956b19de12c49f582711c164274825453b82360abc4bd86f8855f0abc29d8ae9153e10cc0068033176a4d44046882b216a4bb445e8367263e55ac35d892d1c65259e0db80e514191a3e2ee86c915d914ee157811b2eae00cc59283c917820ab40318033091a10cc046931f0a762974419882b1c62003440a88bd02fe12cc4b380b30d1e5c02592c033091a1fb401984331b9211745b58a5d1e6e253c006459187ea59fa16ac6d716a10abe157843316490abe16a8033091a023442695a7176a4d444158b59216a22f4976941f02c6164427c82ae976b046c12980330076123404695a710561aec85a8cef04e25a824a7c6d7055a018c12980392df6253a16ac11b05aa5d5c5e082ad00c62ed498d8fb3244e01044468c2e9823123420a85cb2d9a12fa5dacbc116d6378a5a8c29d0f42489a16ac11b2eae2d4401982d5272e2dac36484850a7620cc4158dcd1b9e372c40a90b111763f8c4c081631b765b6c6e142d596a21aec1568063007610cc129848500721174aa2895708560204b7d894f00aa295c3148623160a0b540ab83e915d609b25a8c033263d1e6e9998db2823700ec3cd8e5b0f36046c7bf879b16d63d92592c00d15d300cc52ec48d2c7527be0fd8684906b014441a479b93de1e6c52e4a9f80660f2252ec9ef023633a47b849ef8b4a046c592899d8076399a41acd9705c11b3e24685d7097e235c20a92be88cf475cacf411b82361b3c2338f65106a267401c8cc508ba331c476499d806612342199351263e14ec42686c91c2617947c0963f001920d67b2848d086626740198834933b00cc24697570fda38423f8c03908ba23b2233c6cf0236119c24684331e0a00cc9a8853b109a370478d85e30bae00e422e8f81176a3c62367c11b0fe21b3a476c485096a0214215842d09ea188c50b47f18f361fc241ac84d0bca01cc00647f1896a02143f88485106a00e4b9c845d273a10ac31486231986285a41ac48d082a1b345a88ae91292304460a802d10691fc624684330df201cc00685e5097e23641b386fba9ae3db237cd3511ba91b3e08d84670f363b422c0c48d27b2372229dc48d194d046e233803b0236396a21bc03b1cb5046e21980eb0076046c04280730b02121437c84370a762b8c17285432c7e17bc356965f00b2450c54f91da8a7700ec52e8db2886f1a3401d848d0d9e2fec5fb84fd0b964fcc46c88d7117a14ec21b46f9891a369c36693a31706235c74b88bd11da2b8a2c0c43301d6046c03985810b491b3e27e8c3080e712d4042803908ba0144be891ad2e7245240bc80b500f201ec37c86fb018e078c03945818076123420a8a5d1b622fec5fb87f0823700ec721899d1c9a046c72986cf0bc6131c46c88db033e06548698d9f08ba57e44ab411b8076267472684851c8610cc36985fb1872393c2a18b6d1fc622ec4c089ef0b0238fc1378e47023644b261cc03b09fa172c6188d9f08ba1b345e44c31891a434c8eb93c0933b00ec721848d0bae12fc46d819521a6367c22e86cd1a7626747294bff97fe1a1a5a8c48d14a300bc57447f18d9a13046588d008f3700cc3f8446788ce117401d966688cf119c5a88a5100664e5c9a59333263e1e6c7094a519c06347468d8a5096a330c4233c467007626cc6d48e8d0076316462a848d01964ccc3648ea308763e022d2c03b1cb1119e2d28b5108ce013c2468c31198a35248148033272e20ac85a88bd01524bb4138816326665a9c82e8c391f012d7e36485d115d916965af8b510b4a3d9261cc4b10da61e7c4a386b114ee18bc83785be96bf2d445af8466986312345834b5f891a34ec5af85d7091a2b9c0198f7296bf11743698b5e950345ec5404b5f8d9a00ec5adc26916ed2d4601d843301d62d4475093331d46550446c88d7033e42d445e92ed27be058c31790eb1d4e3e04364868694f722f49ef862f283e13e4258845d11361ae43c887a50fba29dc28f89bf14f6505c5654b5180763394c068e948ae3013c85a88bd015215c49764b4d9642236258ec61b186129ee22e948115fa197c68884ea94ef11ac2a58afd273926763698a66925b1234426899d283e164471848f7aa8223641b391928b4b5e5c9cb44fb891a2d6a233c467091a13ec4d98e111c0600cc1d2884d0d7617144ce8e1289f700ec6d3980d1b51) (q (ReplayFast.packedGroup 6 0x10cc00681e104ea0a24732931b1c79066613a82ad00c601ac0f08433001a00ec246823105120abc01b82450702013c0cc82970962150c2f787e905b71b2473442979d924fac36488d92742067c13891652bd63e220cccbc1023617ec36d900518e228a414b90b322165c94864814703310abe01d8433001a08c41448db30bde00ec219800d03c209d411882891b6613fc258854302360fbc3f44289a6660a22079c0f3283a235c85a88bd25da165ca0f428983c209d444680411f660aba079c58d0b1203ca118c2dd00d609d4219800d0076123429f804f0512091432482311d8a4fac36488d92742067c13891652bd63aaa118c48d007601ac219800d04ea078429f804f0512091416e86490d9e0ab4aa085d711be235c48290b5117a33bc976941f27be09c40b183bd01a213e439a862f22ca0eb43c587911aba08c4364876d142629543ef82db161908c60358275055a079424684151f1a1dd4af98a13046205bc42788668d9f3b0476486c9274232c413891651f11192613a81e10866003424686db200a09c4677883b216a230446b941f097e13e42e0890b0acf00ecaa08ec0851314fc16e81e104ea10cc006803b091a10545fd8bf71b62159c25885d72a82236446f88d71192419c48290b5117a06042988da319de4bb4a0f8db702ee0a1414484f901a21b243b685bf02de1e4442887dd0fbe0ce444b453f85ba09d40f08433001a00ec1c084ff9b3e4c6c6d943ef8d9236da16ec06b03c210cc006803b091a105499983ef0a66590a13ac27503c200ec24682dd266611049d193eb1d46046c7c0444183c210cc006803b11ae42d445e92ed283e058c27c899b1cc90b7601d8e3d05ba0124446843304ea01ac242803f03c2003401d808509fe4e8c6628c5b07050b7613a806b00760b743dc8d9e85bb01ac01d82dd2b862fe216ec1e1096a09d4219800d00d600ec2468415088249acac497d105ba316c622853d193d11060428485007e2ff41c142dd9c9e31c4ac4427584ea00ec731803b1cb60784346806b03ca14fa13ac06b0c56078401d827505ba331462d8ea11b52175caa0824d08ba4e74a40933311be235c234846d1d46241485a88bd113633bc9ef86bb0da609c43178f811d4e19d41f48a7a85bb26cc13ac1e108660034035803b091a105422083ef0d9a534446c819f05ba0fbc28e82748b2b147c534456780761e6a220ccc518b63914ac48da885bb21cc8bc906705ba393a13ac6cd0982236413a8d9e88771714b564437a68e520a1f7cc6918ce0fba13ac19f193e09d48bc8531128636da1f7ce4d2b1236c210ec5390acd078601d8e67086600340f082ad00c60874147410daa8a1174011810d01010a3e67a82ae843b087435f806b086600fc3158485076a50b4a85952511ae22f421d8bc100d6091c01d84151b66599427e8da314e202c4b1e82bf24710876035862b007e1afc1238bc1010a10dc147862f07de4d7cabe92f700422beca198299057e4d843388347043910de35f803b091a10546d8933b0d9e32c46d18db3165a36aa13acdb127c236ca0f0c433001a00ec0f0855904ea123426088d7216a356c157427599ea39120f0c27500d62274315845d086e549446b88bd03c210eea8e84fe83c301ac01f942d010a00ec219843b1b6612cc2a18ae305ca4ecc06e84410eba078433f443baa4a2364870888d0016434213ac06b0a3a00ec72d848d082a00ec2ac82750b2a1234a9288d911ae22f49e084f90966237c497843a8b2b00ec2ac8415091a09d4a9288d7117a4f042ca86cf05b1165646f892f11b2165476045a5828a0d8c0924275aa4a2364870819f1b6236a499d8d871b4636ac0b98145229609e4298827504b5147622e9678887705fc21d44ff8076123446b88bd278213e45718e6489df006ca12443b84f25ed434b85310f2216fa1dcc4f109de1c621d6c4b10b7e11dc35c41818db617d421d411b917618c40b184f901e75ddc97640eb800a0ee2066d31b1da101ae1d680cd00d619240798433030203ac0cd811b0df213fc364803b091a31ec63f8cdd1d8913fe0c0843301d6066c079806b019a192408d803b0df21aec24685f509fe10ec46b93d91cc513fe01d848d18e631dc66e8ec2887712c4be4411b8bde150c01d848d023639a49f588d7137e12c4733411b8076123421d8e66819b01ac079804918f901ae32480f3023610cc0c080eb019a13fc01d848d00d655f42d2827127b2360c46c406b807600c402482ad091a105461b8e4d0bae4f649b688d911ae236c07780e921c2065403582250a8113fe2428433055e0ed62a18085263612cc97b8ae305ca1bec23e42dd9ca63f8c71f40cd8c9203cc08d8433030203ac39b8031009200ec24684150d7e5494147949911b2237c46b88db21c224bc45e8195278201a4066851d05ba5b0427f42dd8e66066c15687b50dc2101c2fa8bad05ba440488183b50d2d1cde3248433030203ac01d85430d1a38f404284b325ee2b8c17293b30df7476c3ae93588df300c40248415051e252439988d705ba032a324c0f3030200ecbd08e648b4b0ab40318c69244e3b0a28dc5ff14f113fe72993931c990fbe01d8b831cc90eb60c085a481e700ec07981811cb10b6601d8e6484eb0d5409240f382360ab4219818101d6018c01d841501e62f045fe8bfb17ee489c6da952511b2) (ReplayFast.packedGroup 6 0x148429240d781ae1bec3e087d90f922fb23e0c6fb01ae2eec3e08bb6913f0514092422f845e464a367c6cf220e021c23e41f3810a083402c81f286f311dc1bc489b8a9a29da26dd78f09b515162a28cfa8fdf02243f747c38a862cca0b7c16f2b59038e00d80e280e7147403946a788ba253a2adc73d18ad10363e1840c8a970c6435344fb891a13ea061c54b018501ae0f2806a87571b042ad437b87560dea446cbf32ec9219e2488b788c33113c30c4421884222ca353c323160511ce23986a690ab512c5ae42a3864a0a8a428c02f1bb5213e27d9073093a3c8a283c1c100fd0a8e19082a30f41030e0618506904f495c006481d9f123e1427f90648df3003480345e982fe59522e8d1070e3d139e82785d120a5038e27380e28a2729b428997712945144e5e78bcd0f6e2f2a071c0e30a2514962928aa08b8f171c37c438187025c3c77d45c78bd2171c7cd45e98bd256942e890188b8f171c7cc47e982e6048a3efd1370ba658023eeca8515121edc54346f98df23e7a3ebc01b2bd90dc64f38a1906e2286a3e7d1711f091f36945802a8f971f343e58be70fae2ec23e5c7d10f9e1f2c5d7479b923a2d2c5a3479987aa1eba3b2c6ff0a191cde5358a690f6e29b22a9c1850aa51c8639e95a28e3f28fc523837306fa28f21e4cf852d960f2475c470d95f2282c57846fb81ae2f945f087c317591be68498cea8d9f1d9491d46c384ee3c3a21dc43b2a651ace02197bc8d070f549cf464983ae09dc390464786aa2caa30bc5b3089516ee24993d926722f5a2c6c6470165162642b8855108a42d49f44581801242da2b8c21b0895159e01386168a7f172c57644ff8b8a14cc92c948289f7123c2498f26887723648d5843a88831bfc063442789e25cda1f7c0331ed50f8e20789fe879304dc73a43bd80920f8a1c0c16b225d04ce0998f4886f311c421386b485bb07fc67e429b80664a0a0d9c3e705764aac0d9423182765eb208dc277297d0416191831100aa031c10c40f3af0a1aca075c79f0be216ea01dc0eb26a200ea075c0f3053600ec0758103929a378a079c0f312921b2416e829b01d6379408d88cc81e70a6c46b88bd283e13e446c836700d60b745c48381014200ec08280eb091a105460381031192374407982311bc10b7616e88d906ce0a6c075803b1bbe0de40468dd1011e2074002812b1b3637821c0c0eb1bae26cc14d42dd853603acaa08dde85b7376409f8dde853703ac6dc838105b6121414d80eb091a10cc16e84bf2a4a50a42e5800d076a38da16ec03b11b20d9c16e829b05b60e0450a848500d610cc12f82470c5648e41da963d070203ac6f18de1182237421c0c0eb1b720a6c03582db01d60ab40318c0703310b6e075848d05b612fca9283bd0702175c71943bd81d616021c0c2db091a12fc14d82ad00c603ac21985d71856489ca14800c85b70b6c1c088d906ce00ec16e829b01d601acb628de3272637921d6c1151bc50e0607583811b710b7604682dd011d0e060758ddf053623641b380eb0076123420a84330702535c0064381a63638640b995a911910de61b38135011d0a6e035803f01d6123414d836711b2252425f95250d9a385460c8dc100c618ac71384b5010a175c7088b8914490b7600080eb007610ccb8b86c31b72376409f8ddf2c7a03744468378853700ec14d808d00020b721a6c1351ba10b76075803b091a10546eb8db90d9a252446c82dd06990de65718de0869b03ac095803b086600340968dd1110e22346f042db81d6377a157d7a3007503ae035810d01d50a5e2fd8296851f18044f940eb80d61ee4157828f00763dec09a813f0276147476985d701d60f22157c28f00d618ac22e9481049a1ee401d86cd091a10544a482af11b218bc33a871f09ee138c16d82dd8336050216dc12b0076123420a92e322190b664fe8c46855f00ec246870c82830d9c046800521c2067c343825d06f20502147c2d900d61ee41478f7b055e550216cc06b051e147476942afa9e600ea14dc08f00750a3e27d803a84eb11dc2b841fb8ede1e620f0c62b049a2a2c26d416f827604e483640d1977a43da01dc1fb00763434068403b83c200ec0b7828f1ca105be0b781e101a2066c01d84b9022a399a0b7c03b03c21564035816f01a2066c25c81fb0f7218ac07b952511ae22f42f2827505133684a8e8e6484eb25e4076889e83f726740f0c0d10076078402781fb03c205bc0358b89007e03440cd80a3007610cc2a18e270c5650b42798b6d05b612c4027848d09824e8446b8271216a22f4976941f27be058c27c862f231a49941d641e1807638f40b7806b007603440cd80a303c1088614e84b10dae088412396bb07f20fc43d08c988463150c2428087253e490c41341fbaf7a39920f0cc4103330214242803f0705060625885430c6217b43c1873d11a905be21980d103360d32068c03b03c208c4068816f12921b240c0811b1cd1060614482d882df034411882890881034611882890332078401d848d01a2252425f85670d761b242e0816f2a823b120b7c4b116fd0346144803b1cca398c46b81e1082a123411888bd283e4f7c85a8cef25da09d4219800d030203441de821311b2067c144868d0076419c0b78851122a39a4364876d03f61a0a14bd2b9080e5a7431888bb2c0e05ec3a2829b2af6190433542318076))) (q (ReplayFast.packedGroup 6 0x22fc8d589491f3126a6a458f851c3e26a44218e28935314cc2e187750ac6548c4784457890e18aca0584ed1bba3d6c7c7951d09fa230c4748456929314cc2e187750ac5115e07685cf0a510ef6079818b00be115c6ee884312920ef47c7499380862ca222bc18b08ae017a4a4d0310dfa40ea22bcddd1eb63dac9808f8e86870d0c80a410f8936043a1a1c53309363dac087c6c1045200c40f792f081e7062c02f8a1b01e6113c31589a90e82403c1a18daf1d7a3ae4360849b0a66170c61e810f1c96264c98690f28687113c31589a90e8213b480783431bba464c415810f142a28f2087c44f171611a451d862b13521d040879194868718041a19193105620c451f90e514490d0e6fd8e29046314cc11840f39cc203cc50d844f0316017c1a19193105642d422b84851292291c36090f314463ccc0e8826e88af464c415844f1292285422b8a3c942b42d451490f31e5925268c98833125e113c624824f0c5e3e7402e84af256e559a1a1c0f31436113c0c5805f1c5e308c61083431c52121430c8a150d82252471643439c0a4e5c41588ef106624bc2e18a550686371a52ac44f232a312412784f90c5e38b4ab3849b04e2572cab140f39436062c02f80f31b5e3a0c340c0ed01ee09a44e840f3889e03cc2428681148f3e744a4c9090e824e52340c6c1129103ce22786011bba1a044fb84ad00c2522431f873d01e51a068c9882b147e20c4872903f202a421c2e780ed027654bc53c868129d128fe3608a2914f2173c8084a298d82264c95f41d18bf6054c1ff87832d320744406835101f5286e0c5805f1bba39841208f8e87b32c1c796425583220e045024241aa36464a0c5c18b142611740c594412142017c12090f510ea053c7c2950b08260f647cc8f8f0eea13f45394241831601e476c8f8f03165e3cc068f6a80f31174850978f010600e4028918700f2090412a86130fc1062e22e805f14522274315916d049a19cc3178a1b1d5e3ae424a853309fa59e4725804f22b2062a50dc45d1452286c02f4a3d86863cc251bd80d1c9528a622e9666944b4054ad09086943759e41a18ed88cc7117433197b71436442459d844908d219349ce4a1b8072545c21784690c9a45ca331c05708ba198c32b8a6f2739213e4278b0686871274583407da8060d0c03e40e38052038a50cc0f715b527fe2498b068a4f1144108851d890a149c4ab43a58072015c22891cd288a39aa055ccb11f11017e7be80ab00be210c7cd80ab00be14741d286cd007627fc3668eb31c4634f4793451d9f36017c055803b090a3e4c22795b1201e4654bb786191f521b3450a43a58d9a00ec242845d0f724e7430d851d074a11e49da8edd142a3b244819096942b2bac1378b76874b1b347598f27074a40d2509c487133902ae0558f9b142605e450a4741889e18fc25687411645285601d84fb20f23c9c4ac9540942725e4505c03b1f2525e601e844f146e4284a2091950f93188c209855a815702ac0bc8f9a88af18fc2568b2300c228ec079d76f300e03ca0bcc44f0d9a299a087d76f0c5626a426f850d06260c7c0bc92d9162d02ae7cd80ab0d9a00ec75990791c465e648c940ab9f3625e49e5916d276a115c50584930d9a02ac74b90432092175c141948681571b3450982830f9244fc9cb8903015620cc30d8223125e043c33947c989261b343e484c318d60eae46f83ab11ad284e76390910bae1f22505c6cd1e6a393c79d8f0f0922175c2a349799f361b3401d8eb30a3a13ec5838f2680bf3df45058f9b00be26cc77f405f9f36284c4bc8a0b00be285436680f713c203b46f04a15a76a12249ce861b142a1794a6e4a1597d23cea509ca0b1f3600ec4d98f269417017c7cd8a0b007a324450984af00ba113c8078c43088d284e051800d007635c43668e230496473c11488df206a44aca6981991f12588483f4a0b9f36017c5058a0d890e12bc227805d088e18f45c5803d2659282e366803b001a41e42ef8c3c93e7186cbe5405f9f36017c7fd8ea313e63c6c505803b20a63a8c242900f133a40ac709803328e9282e01d90531ff6417424995490d7e41849da96ed1c2527ce01d905300ba24244bd499da73a149e21095168757149c895892f0755266e92694d680bf3e6c3668979133600ec02f899d13e627fe2278a66933b121401c87b908ba4e7421584211339017e01d84850d9a27fc505844f121227dc00b805f261610aa505c03b001a3c9c75996ed1c4527fe3dc93b5206a00347938eb313cf00cc2f28aec93371b344cd89e7007625ec4f9d07f1d665d5471149e78f72279c01d899c93cf121422e8039273a188c3dc932c933b243c00690351d6617942a3499b810a121436680a3096a093c01d8d71144645dc81a803f023925ee227953692f33e6c1e0c6cd042318045018a7880971b04141849f120602ac86f8acf1ab64b94a6a8695042251f402583c123f1147628e8948929f0184079494984d2288a102c8410409250e3c69105170d25062a58ad0925b1b141f387ab84f227f48f2475fafc61eac3af847c923b118c9f34915826a560a2d1c2790b45242ea678e90920f13f45ee45a38b46533a482c2292631233614681f72135046e114811a916732ec26147c980662bb23e0cda10df7010c63e45a392621a5a056c49f02da168c48380ac8a4b010c14694128a43) (q (ReplayFast.packedGroup 6 0x20cc41889ab21ca1a242b4861b09da253e22e94808793155c7f1926b1f0a0f244a78f231f9a023c419881504ee470a4a7c5571fc60f249358ed904eb1e7c2fa849903a2023c0b1882b04ea25121bfc2830d8220e441f819f22564fb41bf82ba92931acc83a8b671e6124febc4945c8d6720cc4d5945c877b415c8388f2d09320ef2307c03b20f5168601d8f948ab313f4a858bc2897f00ec7cb445789265c3221dc283093e27f44ae88390b41095601d8eb683a34c4c047405f83a200f4243808301e6017c7bc88c900ba113c850860f08ad017e0e8843b01e6017c12a8ed31ef200f425f816b0ab24b7c0c880f7139a03b46eb45599426232225fc5cb091e00f425f90f525be235c0958ad51e7d095621d80f300be095401d87df0ab23fe478c8601127e1acc708493fa0a211444b286bf1791156621d805f01e609542ac87df0c02174e2278a608ab314cc01d8f15001a5e74a11425588760744079805f1fee415c78b85c90ab23e143008d5f04a91566299946b2f3a23c221dc1d101e610ec4218f7a8877017c07981d11f023de429f855712f215642e28533090e123c0cd844f17164284a20861b09da1d0421d87751eea0ffc15397cb1e3a35446aa902d27b2075c01888d711322f54a1a89b9137603a488145599426375a29fc8c91ef1149e01d902483a303cc02f853f091e07444a78e7d0ba6149c6d4803b1d3a03b425f88d7216a54c47228559127d149e01d8e9d1292149a4a7c05f0a7e03cc4a785cb1321253e02f80f30a7e07442e588c903161144b974211891e55220e8c0f31cb6253c10880f31f0207444a7853f00be03cc24789931c2227160178ca68e8f51dc3a393969353151c04649938b8a264624797bf1bad253e29f80f3129d25be01d8e9c929f043c464453f81e63de2238c46908e22baa108c0f31f02017c29f8f790422253c4b78e7d1b52174c01d8e9d091e12fc46b90b52a6239142ac920c92df25bc807844f04de28724b7c03b091e3834006802f0ba621324a7cf750076062c74e803b1fea5cec8cf4559849e1562108c94f0a7e3de4108803b1d3a17ec4b742118bf608444b7d00f089e09bc2e58b72842300ec1088e0c929f3de429f84851192555c30d93b50b965f2c7bf48c980763dda29fc96f0a7e3a8401d8e9d089e14cc24793d911b2262c464453f92de14fc7ba894f0422384229fc96f1eea00ec4a7905112ca45b49e586bf20523c64019853e92df3a7c7ba90570a66170c1af4965a76a417a4a7c5330b8a0d7a4a4d3b50ab124ae3178c48919744ac49790b50095146624a88ca86330c6c18c851891e7602448d800b2c1122fe43a8e6090a343cc9a394e28b43000486f458580aa2c12210c5a109f225921e0c9b31e490e9e256961a840b08146ad421f8b965372108ca912325036e0a583632baa4dac1d380db135d077e02e84af27ba087cb1b81de828318fc4a740f381e6017c210821102820f0442888bf10ea003401d85d30b0922fe43a800d0d9a4ff44708c950076174c24397b9291e1d2c53c8575170a186cbe59069245e3f4a428c1552f711bb6a6e8f0889ff5e3c50843c181e621441e043838dda5ffa108c14101e6017c21084ff108600342e9848f0422003436693fd11be44ac2e982e3001a028c01e84870106534c45f803b0d9a23cca38962104464d841c18f9491e700ec7c148bf80761616a6e8ed689ff10840a080f30d9a017c27f8851001a00ec2c28e212f1a40ca2c2c00d0d9a174c300858490a3017c0798141084213fc5084585938a21ca27fc62b170a13b401d8f910d9a13fc09590f48a8f001c4394421828203cc02f848f089e428430d85cb28c9084630d9464828303cc0a0821103fb00ec72f4141828203cc366805f091e00ec0fe8211001a174c1e2c5471ed10846108810f80ae11448e6810f084216120fec0f30076050410886cd00be123c0fe800d0ba62b9c00097bb1dae003436693fd11b2123c2e98ae7000e552401d80a31f220f1436693fd11b20d9c870803b0dea3e521e2d0e106ce00e41e2892b04e21e820fec0f304221b3402b8451251a3f440878a2303fa1616884955708d21112108c0f3028208446d08e570d9a25ba108c0f3028200ec366805f0b0a084430396388b0b123c00685d310a22b9a108c0f302821b341088a231322017c45f85cb14f2123c2e593f311b20d9c047812b108a2b9c00180a31ba64a9c6e8858513fa378a2c2c549090a12b413587830b0a301c2b64179b00e2dea0a0c19b01e6017c01d81791cbe1b3424785cb27fe2b9c46c800706ce050404748bf891e294244fd2c12fb91ff628f8bc28a3b11a4a8b435f827e439c37b417582ea0d7c44f43d9809e3ae45948e4a877b0f6475c4349aff60d221c0c16b11e50d0e07688d28317114428e410faa2e11a401c84512bfa10ba079c05f031603cc1de844f28820d0c3a08843089e428430d848717161ff44bc83810a66264c08747fd9c0a38b41ddc6c107761a12087cf0b021e3cc21c0d03b210e22b47964343889e4284311803d090e0d0c22b92df03220e0450044579716113c9964343889e51043a08ddd08ae113ca2084ed2142186c2438b8b12f23b6487a804302564b1c1a14457890e2e2c81d9087045228343fe8f2c877b03cc0c5805f077a115c4218f8f090e18aca0584ed08ae26a4a458f852a3a) (ReplayFast.packedGroup 6 0x1cc314865b043e1ee40a98c170d760dfc27d803b07fe0f14a6e8e4887ff00ec2e085e31af22b921e4c1530a8625cc2f784b122de53321bfc073182e0dfc1e48eae86ff01cc3dc8c1706fe28dc749437f8f7211741f789570c361aec991421f87fe1e0c57585fb100e1ce40ab40f1809a012c60b821f01e225bc74f40f1843e03c4935804d0096305c1bf803b07b33ac44328e4886ff012c10f80f124d6013460b824d0d763abc75c8e4b082a12641bf8ebf0eda45e49c6891b0a7243a473a86471b110dfe10f804b182e013475780f124d6392c24c804f1d7225246068e74843f0dfc10f804d11910dfe7bc821f81e2013410f926b1439087e0268f8f01e249ac25e40f1809a012c60b824d0d760dfc1ec84ff01e200ec759821f1c9113fe1ec804d119209341bf804d07b200ec76b89ff07b3012c126837f009a305c27f83d91d3d13fe126837f009a3de41e484bd96ce3b621bfc45d0072003c028837e81e303c474e43cf8bae2452082c32502090f264278f22877b12144c0404b807209340258051077a121422e89b727390ef6025805100720934007845d06ff01ec32f939d085e11a41c18834861b00ec75841e1823200aa025c04b009b4ed402641bf80763a7450090248097012c29f40f19c8a2bcc751404b809606fc026c4510072093400786e7009a5edc07881e10e76192c2c09557085e11a42358b3b29be44220f0c45100ae45cc224830d0a3906fe9da804a809b195432f917308d2555a025c24d03c21b9c1de89930f6a117435d803b009621d44ab861b037e00ec75a8c5d009a5a520dfc9031f29012e01d87b50d7601c422e8039001e012c87a978f2142510446e812b0cbe18a432d84ed0706104c03f850705c21e340df88070f460f3c38f881c809700ec02590691aae41941d594d0809700ec0258eb518ba3ac41d591d2809700ec383855920f6012c000808f06fe437a1deced903c20ef422e895710ea398430d89031f390ef67c2824d03c21b9c22e8039001e1aec51283bd21ea1eec85094410cbe18a432d8383082601fc28382e10f1a06fc40387a31f321dd4acb8b26877b07841de907107923aba1dec1e11f0a0ef475e893f1d710ef67c283c91afe35ec8438d5b06c20dfc04741e1849a1aec038845d0da607841de84bd10ea1ee44ab8a290c36093436986bb0076392427f8f2a897b1e2c514845d0d7612f487a90a10cbe12fc68c807f0a0e178c1f081bf176112f63458e4d1ca6175c5a684bc8d1700ec3838f24877b078412686d30d76117401d83bd10ea1ee43458f8d1d5220b4b53468b92ae186c43a803b1cbe00ec7cb84ff80761dbc34589251aee4e5c7b443bd80763e0c12686d3077a117427f8720877b00ec3838f9083c3117412681e110ea1ee44ab861b1cc23e1436986bb07de023441989ab24f61a2a0f0c3bd049a1b4c27f8eb903c2286a1dec24d01120ef47c286bb22c128a601d8f1e944f175c6454a25825643d48b84a1d807627fc76b472180761c8475b4a1b9f0a1e2c1378775144d28564a6902c93fb124478e4457891e115a485c2a704d22d4a465c03b1f21168e24994830a6629f446b4559811a012e41590b5106624bc8958d690095149e1b0808c8a371e4c2d143619066232c415427591b24384485424d88ba09d43da8361049a18acaad8679247a0fa468b43d99c963abc1ec8eba86c3284413a836113fa1b2428d85270ab24f2c7228493090a555c30d85e30d92518a2acc5e3090a00e474e8a150bde3a8c22e8558942b11745e445278a36121413a89fd06c2149c7b295570c361b24509c9ad272d149e4fe83610a4e09d44fe8361140300cc364803b272e0d9cb5388d91e2a4ffc93590528a3709d44fe83610a3628047509393276a3a92500c9fd06c209d43da98110a363d949e586c900662bb478c876d0066459a28dc9fd06c225bc4fe83610a4e27f41b082750f6a6044364803315da09d43da981100763c54935851a93fb0d847bc45598ab210aa390c03900763ac462f8c6327261c848a48eb4937700ec7b449b98926123c7274721807634ec2498e4886c3117413a86cb16b507160a98039090a10ac27989570c462b9457e94cd038a0d8417043f79366392213ac2750e42284c25f805f07ee1c824c9c03b1dad264601d8f248e43264413a805f1f0223242558cc50e411f0e4a68f7e8e43114402b84450a1245cc3e1872129be16024c8c27500be264c0fe89b924d626424dcc4ab08a2015c22285090f861c848b9926b29be26cc61a8580932709d402f926b13fe3b8402f827513fe264c25584510f86537c02b84450a121c848b9926b190216024c9c03b24d63b5a2c0c64315fe42ccbdb404b9ada012a001c135228e000c2c049919366394a4bcc493216d1c1e36691608097012c83d42759f3e09d402f83f7982e121c2fa8875006a11749ce94410e520e0c20984f7220a1c1c170831f063a0fdc3a1427584ea3de24b2c485236e50b24a4c3ff0bea25e213ace611f3e017c13a8965129125e60bb81450399259621d8f9c929349ac76c43c99f0a04fc4a4808e84eb0f2402f93b524d609d41ff8fdf0f060ef213ad26b12ca3b647c28275011d25967c28fe3026509d641590b1106620547f1827520e23f3452588ba8793017c9da83c912ca2d9c7c7496587fe3f7c3b38fe324d63bac29c8135011e)))) (q (q (ReplayFast.packedGroup 6 0x1d8c36741f5a8aa0174ad591071a061004a2580850922155c88e815f12ee07d47c492bf2cad07d64f689eb06260dc41b7837313d20d6c4fc82f503ea11043c6417182e20adc1438c171abe3b3c35f8491297a235c766853910ce48a4003937c850f05c415b803d090e026409586bf144e3b5210ec3010826156c1c184f70f1a0dac93684e30e3e184c1f984010f9905c60558433019a0adc71e40cd8d7e1244017808d22ce4e4c419882b06ce1dcc3b489ab125e205446c87312ae2130ca418bff0026106420b825904ba23ac468828712d6245ca7a86370d2102ae25c821d06ea105408a80cd182e556435f849110e602acabe827102e232c47b34171a332385c17340cd86ea012410e8063019a05c425c8115082a1afc2488873015612ccabe8271053205fca4288c506be005c011862f069e1184315824715f6082415f867126c20d1c4a0417186ea087403180cd0972045420a86bf092205c40bf94852afa00841389551069e1184315824704be2bea230d64b1cd90d3e3e2919882e3105443983fb0aae12e489f8c71098e4d0c46b85310a7222f473c955502e60514b6885a50c5e07343f4817101f60d3c1a885ff018a1b8457e867086eb033472f90f904c61afc248888b05cf121c25c82e720990d7e0bf948500424bdc259854f2b0e5c8c6ae86ff0bd10a564238e5e843b033401d8ed70d7e124414a800d043a52f214ac49100760a5472482df182e3ba408b8f1e852b00ec35f84910df60a541af955919623aa21afc03b2916397a14ace9105be305c2c08fba84434c0c4dd421da68e1492066c3752325029e053821d0442033414a43359d120b3e22781e0819b03347b0844f232a13e49bb883123ce20bc4738195005e04ec25e8d770bbe03b492f84a106be444429681b1066a0ecc278937e852b113c73381e1989201740428487007a5564a208099043607844b842218b42087605394a9014e03342ab8063001a293414a848d09aa1c1401d82cf1ce63acc2308e910a72088410e8ea888c314e414e84b5006214fc0b18461017114fe07681b10227215c42c8845032a4c240894461806203b4020937d05d21184410882503ae005451691e725e913560068a4d0aae12e40fe844b971e1804225448d8b0e12e42ab8601001a2934225c0f72e790b3e0988f46852b029c066800d149a0a740179377027604664178831032a479c07682e9285606c2066c55700c60334167848d1cce4eac14a945512e2512c257805d010a121c01e955921ea159c0158c1b02324654225864f170912367338c1705be3e5424684638c8e3d3a167c2cf0b42512c68194551f4e171429985570c56113caad82f309da3f2ca2642cf859e512c9d58271232620cc1b3881511b254cc8cc9048859f00ec81b939710660d9c40a88d92c5a55f45b2907e855f123c2e29562819b018c16a40a7855e033405382ce83d72e2c23686250c56091c227893d2ab611a412f81eb15f6104c222872d19390b3e47b8e668593006c216417989aa05e2053c8f7055e029c01d80631cbe05e6256844f147605e2053c03b0086124c16782af00c6118c26a82c92a821b2446b8eb7216a029a26ac6d70962113c591863f1476142428298070d5e224c3d2909915fa19ca164c03b18ba31840658e90814f504c053827102c60b22231c03b0a7e397a0bac5a5018a400412f854f02ea1354aa842c98db62a02066c2cf055e3b7c0318e3d019a175c01782c909f61fb2164c02f232621341b3848f11b23294b3e8a831e7905e636b844f150605e2066c02f0ab2175c0668539026a12f49f3876705923b82066c5d7005e00ec066939710620d9c42690e511b2118c37b967d1daa3b5c258844f121228ec0108a832aa23bc22acc03b0a7e3b5a25ec5dd0eda247439342cf855e12f41678f612dda399a167c4bd055e0b3c00696ed03f90b3e15784bd11ee0b3a29fc6d7089e14fa167ce570086124c2ab80630bbe0b3c2ac937d0062314c5418e9a859f010caa080ed11ae236c47090b5032a3254a09806f04e2088c36b82cf05a6097c1eb8b110941156625c87b50d92182436b8a788a7f18fc31582470ce512f60318edf00763b5c25685570972175c2278a3b097a29821afc35f08c6213225eca830c110abe03184bd21ea04ac01e949105be14fc24982af0ab2185c323c1171f15185e157849309fe045c7c14581822e40ba2accf4f09fe3d1a29fcecd1dbe3b5408b848d09fe3b5a25ec4bd00c614fc9a48f61269213fc006453f9dbe00ec76b851d80c613fe22790a10c465104243808316461d040ff855a897b12f479f84ff1d9a4c0c7a044ff80764c1c7a344bd897a123424984ff1d9e147476b44ff897a124c4528ed4897b13fc3ba84bd001a04f44138d75267912f63ba844f2142186c25e86888a3b177c2278d7289ff2294031803b1f163d5c7c18ccb15061bac7c644bd93565f5215bc043056d0ffe299979c878b4f649be8c3f11b1087610e835724590dfe4c5887286931b5c31f86170d610a2e4198815213509368e996a911ad087e35f9160837f0144145834900ed01ce3da804d8da6017a025c24d001e012c60b845d009a03c424287b912ae18a4311865b043e1b9c0398f81037e0934025804d01e2003c242845d12ae18a4311865b043e1b9c7bc8073801e121422e89570c4600e421584f30792) (q (ReplayFast.packedGroup 6 0x45440c7831d078e0cd41cd85131ec5087610e9525283a3c0210ed0a10c3623640cf8d0e82df113c8d8821d05be05ba10ecefd20361bec7f7416f889e42843148623288246c401e8083182e08747c3404782de011c1e780a700c60b5414b829d007604648f683f2823300340178119030e153c60f80210082048c174812b2559046601d811907f65c7c0b183dd00190fee2a18485010a07fc25a8c1f231a008400b9243085610c48c9864f0cba2bf441986b109d626ac2d589648233003401d802f1f9e179408c8fb487e70034017963a87bb03b42f297a6852f05bc1278047879e05bc05383c5052e00341ee96ed0bca00ec017868d23262134419882f06ce123c27d8815032a2364174967d0016011c79582590f3e17b443e8a7e87bb00ec01794751e490a5e053816f079e0f141ee802f00c60fcc98e803b0dae59f45b28f2b052e3c9a1f9c16f079e0f1424986d7007600bc8c9884d2d4e20ac2e590b51f2600ec1268f9687bb00ec79286d70076124c0179193109a5a9c41585cb20fa42d483c824d89262eac1268eac879f05bc0fe83c580c605e21dac15307f617bc9ad434fa17e5d320b7c0a7069e05bc46581fd076a003401d919306ce2364a9f8f94876b00ec017848509720ed41009755194e41fa1ded66512350dd6a8e84fd166905be1a780a702dd0dce0768e56866b1b842f690fb0e8505be19a816e86bf466474b433580c60cd42278c490c7a12bc04295b10c324ecc8ca867f0dfe2aea19ac06303d612bcad88619089e312431e8643232a142419a9755005e02149d9867f090a1d64377806306e60d7c10b95a686bf1aec364835f0bca408a1b9c02f042e21321afd0fb11190cd61af966f06690d7e25c83fd1cad07ae2278c490c7a12bc04295b10c324ecc8ca944b1a060c4c3b2867e82df0d7c017837302de2b84848416f9b2a364401780a100c6512c80d85e501da0dd4822808d106620bc4188815032a479c174800b008e011412e825903d60edc836816f10f60f740db4375a896406c6ca8d91005e02849cb8833105e20540ca82e924be011c02283bc86e75d541afc4b91d860ff4742944b28aa3b0473b853d12e2058c76086bf09220bdc9ff88df11ae24bc4778420869f0d3c1af899286df31f4748435f86e607f21a7c34f014e0dd41b7835e877b08ac450436f86ea0f14807836f129a00bca3a8f6086df0dbc0218493232620ac85a8bab04e2464c1b388d90982143c35d86c904463eac1de84072d0d0dbe249836e878b0dd4baa8fa286eb38f4731900f1cce1f0472c434f869e07f401d83732eaa3ca21b9c03b129a3e521a7c0a7069d0d7ebaa8ede869f0d3c22b835f06de3e9a1afc45713890d3e1a78e3d06be1afc733435fa01e0adc66f8e9918ee032a1a7c457069e0d7c1b7c6bf2f150d7e0178ca721210d3e72682b71d850c0e72685251d850bde2e5913e81570f2c14340a7814e02ac6eb42e7aaa20d7a055c0ab014e23220b8c547078902ae05380ab049e05c2157d00105ed05c6157844f060605c45ba42af889e465427c8c490c5e01747bf8491055e597c13882e6855f3dfc1578271069e237c497966a855f37140b1834f11ae23bc1578f7c869f087cb0e41718aae12e40b843038972155c3ef860101ee277c0a0c0ed1ea902ae05380ab028109361388163150102ae28e80aa82e3177c58f4141814e02ac22790a10c360c0c7bf40ab8972018c055834f095a396c0178141191a3bd409d84bd1f0218fcc0386d30d5e1e7c02f414189264dec7aa40ab828202ac0b8824d005e0dbc7728f1b026a12f47c085d70bea174a1b7c02f0926010c1b7863f1e8604d44bc872702c643ac7c0436f892600bc25c8fc5026a1c9c1b8424d82e212b40318ea318b6391424980430bae550446b90b5015209c42278b230c7e601c53085ab0d7105c60b885871c8a39bca0d821f086d02ae0a080ab049a00bc1b78f1d1dca1afc1e7436f849a0dbca8c8fc686df175c35f802f15d90936722824d1d490506031834f095a0dbc72d802f1da60dcc6a79807089e05043478d2e86e700bc7f1868f1f010dc60268f8086df0dbc0b8c587043e05c21b7c5330b8a123c2c384ad00c6316c7228043043e520c46b8b230c7e601c27c835ba16a23bc054859f04e258421a7ce5b0f863b4a10fc4b90d761b2402f40ab892627f2053c0a7015603320fac1351a0d033601d8dda8157029c05582cf014e02aca548063014e02ac6f180cd03c712e41fe8dd2819b378ca25945512e2340c06693ab06260a3c60d8271095e0174042850d09ca474c37f870311be19fc497847d2cd6078c49540cd9bc65154a2595a90aae447435f85d71bfa3762055c063015603320b8d48311b20d9c4d440cd82f2378a055c0ab019a305c6af86bf1ba636e45698dd0819b1afc24885d709864b446ec40ab80c6368405585570bae07ac4a687471b7d02ae6d0821f1bb1029e05380ab02e20b3c05381710156018c0fa8063015605c41a784b907fa10cc0668e56869f512c68183130d1a4eac02e828f0a1a1c0c37f897109ca269c13884af010a124433f847d03c6312431782e7acd624bcbea428f889e46520f1c311083e107401582f303c507d60fa8491051e25c49ec81630aae102424888d911ae0d9c7e48fb51ca90a3e0fa85570812058425c8971030e280c1474287a476) (ReplayFast.packedGroup 6 0x11c01d86ed04520834023803b0d9a537422588d9033e2c848c886871e560f5c3b39196891b00ec02386cd0972522c03884c111b2067c02386cd1b0e122e02389b31e3d1186023820d097200ec37c86cd08c23c942498959239d11862218a4d008e12e401d86f90d9a5e343764443949a011c25c90f50256121c01d86f90d9a18aca5d8b8500e213b497d91111e3e2104b4f43478da63e5a106c20d007610747c88a4d008e00ec25c86f90d9a587412580ed11b208a48d5819f16422e8c7cb86d31ed203dc7c182651545083620e8047055a4eec97b84b102fe48dc9af8a11091618ac5c2914307064af41069433068e1cb4b2d842189ee13842df441d83fa0fee22183fb008e00bc046836711b2022421086cd08c2150c24291cf001a011c017808d06ce236401d86cd27f6107457591a31e5511861fd8047005e02341b388d90112108436693fb089700ecb0e8f2487f70fec221c047005e02341b388d90112108436682ad097210dc2f1805f08861b4c48784c0888700ec02386cd27fe420221bd1df008d013602382ad09722dbc02690ce87f7011c017808d06ce2364044842100761b3425c8443086e02241fd862b007e0214210817f089617bc5c48ae31b3250b4b24914309be0c6c8e4444b886e0224023802f011a0d9c46c842100761b3420e84c722ce17043b396770bae468c83e44378112011c017808d06ce2364210803b0d9a12e421b8443a39e1be221bc047005e02341b388d9285e10da20fc6231c390feebaa8421008e464c1b388d90d9a107c042804702fe10dc22184850a860b9457186ad2cbe0fec02c8bb88887464c1b388d90d9a110c52182712cbe01048c14443807658748194437a3260d9c46c803b0d9a5874b3e841d01fe41ec4c090828843011c8c9836711b21b34210843688831f5433a4437855a07aa210c0ff1715107e8e7800c87470e8ca3d436186c2464a20ec4b900e25e2a20cc0f51e110d2631f98070da60d2402f4417855a0b8a204c083115500ae807802a8803017448483dc87e75ff43bd43dd808e0ab44bd43cfa5b202e21e3c0ed1ec10eb674c85bb1d850dc698c82291cb10d262588348869f588483241118dae3ec2004c35702ce2e9441c933f0016002408843498f3e1b4c357421f891215240a592df0a76160a081c48902a225cc9d885ef0a86020c258916f10a6040c5b641df8e721ffa06fc05d095e25c42c680e10ae2037a053c4b5053a01741a48dc4808f011c0538dd68207122404193990cf612b40a893b10bde25cc5b888530a0a18c2065c0f713bd029e05380cb008e040c01d8f77260e2324015c03d18a200f402e8085089e5104624919509e6086c284802b2ed2031a08cc03d010a512c0ef40a78196011c081834f014e00fc12784b5090a0214031803b1a7e0472053c4b9069e011c065824f075a00ec812939706ce23640539603043e130c2738370814f0d3c02380cb0206093c1d6803b204a4e5c1b388d9106620540538063233259f41388f812c7e04621d6c24f12dd0d3e065804712f62322065c0470196040c46482b7a01e0b8a081c047014e3dea065c0470196040c4648063044312144848b23089e005c00f873d0856490c3a041038196011c01d81031e2a39148078f1d16d63c12081c0470196040c01d8220849b054caae4221a01e3dda081c103142a010c01d81eb18fa41520f5c44f2ccd040e15b8ea48197011c0538f191d42040c065905d09723a840178b5f06e1032e0659029007641446a4806303c5032e2498d471a86464c1b388d9284e032c7fc41e38d1a113c591863f171618ac713850514ca298c305863312262434310870b0e1e1c5c3848a6914821e948ba923c8197032c8c986bb0d9220ac7c090b50499040e05380471d423c644a6905e819b0eb46ed4047808e040c06641e1869e5cca081c06302f2040c0239559089e07846f18db91baa293c84d410380c605e4081416fa48610aa081c063014e011c6ef810302de36e40f18de282df07ac6dc4103808e040c6d04047814e011c0b783c700c608841e7806313261b5c01e8083096a0a747d98e190f42008487a88ed0ade2e14327876a879f264425c82d5001a1c145c78a030895088611088ca878f0f140b74377a34a02a219ad629107105be02380a702de43e41319559119600ec7b4803d25be0cd2180c30109ea1caa19ac03b1f2a3e0c7a38a4f2e9905be02382cf008e029c0b788cb00763b5c110c843001a00f463a8487066a052c4b08220866b00ec7a38f83025e124c01d8f470bca0cd20c7c591031d05be02380a702dd0cd6076829782ce4a4494a421d80623db20b7c21d02de00f419d844f236203dc14b8377007a0cec35f84b90bca03b45624297a142186c01e833b066a3d820b7c21d00c6113c8d8816f052e3b6caf8947711ae42d4a988fa0843b018c10e4377879e0c760188f70843b08740cd831d01ee113c85084ab147651042798afd0106150c9d987570ec600f463a862923620c041e380ed07ba2ac455a8acb06ee3d9a1eec031079f51d476f43c7889e428430d83359202549218ec44f2362087414b86bf0336428431484ab288203dc27b8505088619343258bd10ffa2b1a14bcf372606411210ec16f2ed2020c25585432766113c8508a3b288213cc57e875d0eae00f4314833b043a1704a1e91c10a12))) (q (ReplayFast.packedGroup 6 0x2e8c78f41eb8922177c26188d7216a00ac248954500824e420f1c10f0076078c0f5899b1c9107ae015845d0c56271c23584692ab6094c24885df0986235c85a88df125e0a3459c86950d2e058c3178791088216fa0f1c4910bbe130c46c90e100765524724909b1d2106b624885e50d8e22ca0cec0c515f9043e087802b00ae12e4aa280f0821f0674087802a82e3175c0b8419d8056114402b84ab088a142401c8fc282e31794742404788a2015c25584450a0a4284bd294408057011c01d802b1bb5046e13b88f30d09011e200802b008e26cc6dc4071890a14342728c2c809b2aa42068aa480570fec038802b023601340fe811d96465dbc110404d87f600ac01d8e5f008e01c41fd802b023a26e408d804d27e623640cf86cd0e8257e4852411d80760fec015811b049e397a08dc02b07f607f4015811d201e113c023811b00e20fec3668171033a06b417b8850835b0dfc726419d805604748078171089e011c1fd86cd06fe3b0a0b8c11b005601c41fd80471c9e3b1c89f8850823b113c0b880470d9a0fec038802b2e52046c08e84b9055a067472c822906e2172c1258a6714c25974720419d823600ac1fd80470d9a394474c831d2a2505c602386cd07f601c401597290236047415b81711d2a2414726417180560fec02386cd0b4614cca4185471c86235c46d82292452067208ece4f1d8e3a5c0218283045252fa08dc3fb005600ec1ee8e5e81ff452c46c402b823600ac03880ff09f6011c01d86cd055a12e408e84c111b2067c0b894d3091626cc343876f00be1b4c7954171805601c407f84fb008e1b3408e84c111b2067c01d83c10886361ca45848a823b00ac03880ff09f6011c01d86cd0982236c0ca89bb17ae3b5a08dc02b00e203fc27d804700761b3408d81e50982236446f819f21c224bc4d981db1e51046e015807101fe13ec023803b0d9a107426088d7216a43cc76b40ffa60e03fc20b804681ff113ca2080710e8201c4015844f260e03fc850861b0236172cbe5411b845a046a07fc4572142186c02386cd0982236446d819f032a431479d8bd7209100ae01584b5010600ec01e8487049e03fc0b888430146333c08e417180e200ec015824f009a10dc46c91ab090e03fc315940b09da282c7c88071008e00ec15684b9136a0d1c02f40ff8056093c02382ad142212d407f8cf90146011c01d84b90df2020c03886cd239e179412580ed11b208a4113819f206a349424794650d0e186c3898b85074615b450b80f70c762b6207fc03b09721be4038804700761b341258229206a40cc2478170805703fc01d84b90056210c1fb86f881ff01c4506890f008e1b3407f84c111c2325446f892f11b243840cf848703ca00ec0d6800d182e076c20441ad808e00ec0f28071121e1b340ed803b20fe41ec20497d3228a3f4a07fc071141a011c15683d914220032038c071008e00ec36681eb01fe0794255844f1476299c00781e281ff011c36681ad00e207ac5c580ff11ae42d446f892f11b243840cf82ad041a403c0f2844f07f60a9c1818a310bae09dc17e8e5083d706b402382ad03d601c215bc3ad1ca108362008070835b01c40d68047055a0ada0d6c071041a00f424384ff089e06b4215411b808e1b34822811b1e6d08b602386cd045a00c411497d6845b011c4328f10841b01c401e844f090e10b431486230856020c2558151882613dc33f84e108f901c61fd80470076083411680711c92291475a407180e21224116820d008e1b34184841d09220d3c0a889730ece1eca184c071041a0c22038c22d041a01c422580470076106479288ad20651066023803b0d9a10642eb8850889701c420ec04700761b3479490370237010c249811a869f00ec25c83d90df101c6023803b0d9a12e41a7948b00e2130446c88d7033e42d420490f31e4a517478f4409808e1b3483d8d8720d10d3e243803b008e1b3425c86f9297601c424584c125f6237c83d912b069d08b620e822d296200ec25c86f9041a0fde18483d9808e00ec36691cf0496236446f8229033e438449790370922076a184c04700761b3425c81e529a601c426088d911be067c870892f0b42076e34286870e2643440ed95ce85fb124401d80470d9a519413c868704b2573c3b981db83b60e8a116c4b3041a011c36682ad097208b40bf935f182e5fd4abe8071142209c424380470d9a0ab4315940b054a463c187822305fa50ca116c22d008e00ec25c86f90d9a092c1148f68845b121c10681e50c56502c2768047007612e437c86cd045a566483d84c1149e434407688db000a002c910422d808e00ec25c86f90b0e1b3452689bd11b2236c8d5819f21c22c844738ba32bc61a1c342824b01da1da43b9822d0a5214bc397894b12a644ec47189110c421ba40ee850304ba0c248b4420d87f6011c01d83d907ee0f641068047055a020c2a184b1007a0c6422585ef22de1022225c03d0a8612c4244808305c64b7c193811c87b308341fd804700761b3404283d918c6317c242924303323a440188229049626c4beb800d04e2186cb2f801708610f6610694b1014600ec04283d9007a011c01d84b90df21b34bc680a3008e00ec25c86f90d9a34948e7924311b250b40cf95f887b3333c0cc420d841a0fec023803b07b2083422583c1808e00ec1e0444b841a118424685d7041a) (q (ReplayFast.packedGroup 6 0x166e006859a8b4300343ca44c9801a13222c8c00d2b89163600695be8b1700345b44583801a30822c0c00d19e115c60068f848adf00346324567801a3af22acc00d1b09151e0068d808a7f00346b2453b801a358a297c00d202914a60068cd28a4b003464d451d801a3582289c00d1a4d143e0068d048a1300346954503801a342227dc00d1d05139e0068e7489cb003475f44d5801a362a263c00d0da1130e006905a8983003482b44bf801a3ae225ec00d1af912e60069088895700348424493801a3aea248c00d2119123e0069012891b0034715448b801a335223dc00d1f3511e60068f9c88c300347cf4457801a335a225c00d19a1110e006908a888300348474437801a416220ec00d202d10660069010881b00347a44409801a3f6a201c00d1f7910060068cec87f700347ec43f7801a3f5a1fac00d1fb90f760068dec87b300347e643c1801a41d21dcc00d20e50eb60068f8e8757003470f43a9801a40c21bfc00d1d5d0dc6006907086df0034827434f801a359a1a5c00d20ed0d1e0068e28865f00347074321801a40f218ec00d204d0c360069040861300347024303801a40ea17ec00d1ed50bee0068e9285ef003481f42c7801a34a215bc00d1d3d0a560068ed8850b003477d4275801a3cba12ac00d1e15092e0068f2c845b003464b421b893e0a341ab96ff0151084643a821108be5de42fc955f2822086c3468e491c9e24e4729421b88be17e426b86e32822557cbbc88750d1a086c75b8eb31d3a1e4c2e6828317321ec45e7421b88be17e426b86e3001e5044aaf81f9274a00e4436950b0cbe196c03d807f00aa500c43a868d043607141908c5b18e20aac14184fd172d086e1378b308423003445f420d903e0a344af41fd801a37720f8d5ef08a907ae37291d483b7120c01a94932ade0b1ca5541a18902128c01e97e921e9067615485b48317390c5858da682f700347cc4171801a3de2084c00d1eb503c60068e60814717ac24084a50a8653042da817b2286476c1268b2f255d00ee25584470b16111200fc4890a92007a015d1cb1f19007e0a58582803b012c7aa400d82e200ac084818b09720074025800d003e076c01d80a301e23e4466787f08317007c0fe84b900560074025800d0d9a042424385e5005603c43a591ce821300ec0848ed6821f12d40c38cc9187504260b889b3003f00ec7bb801d805604245e080f1003a05e44c9401d805603c49da801f021e0034b7c801c803f00ac07893b5003e00ec0c58f90803f00ac07893b500763e4400e803b021e0034249801f033a1b24156802b00ca255c0f5861b011a257441982851356218c40a86891376075c4cc825d03e20cbc43493b6833b00ec015819d0d0a186c4ab89e7206506762498925135635dc46f93c5011e0684261400382ce000a0b8c0f1276a00aa00fc45d0055007601580f1003a042401d801e80d712c422e82530dae5bec01c91810cd6251c236821b273a067423d401f82f20a5200ec02b003e043c00e401f821e007c035802b021203c4243926f010600e422e82530dae4e74aa290cd00fe1c14b7d855100a61f841a8909f0cee0b4c35586a508f901ae087801f02e203c4136802b021200e40bc845d04a61b5c006830d00d65bec3ba821100763a44116820d0c3619e417d87f3162908363ba813d12da1a2442b891b041a43a4b1682cc845b1dd409e816115f108461868a4d09721e2c3048be30d920952035ce8f00d63aa2087c0f10d4e00aa00fc02b021203c422e82530dae5bec242939d0c5200e421586230d4e5514866807f003e014c3f08a17061e0d441a586770d560442078c10f0b4200ec07841eb80663da20c5c7b9005503c60c5810f01e200ac242939d0c3612e4015804b17d200320d6c08308f2015c2288485007212ac8b9844508fa086c23d97691835062e08780f10316003401584850f7221d49ce802b0c362f040d692b1129a3c220d6c02b2a8a01045e0836f1c91062e01580f1090a4e7430d8be8821f00ac0c580f081ff05341b183a881e3043c07f860f007603c40d6802b09722f040258078835b043c01580f1178203fc8288eb1097200ac02581ad001903fe01d80ff03d5076e366899a81ff00ec087802b01e22f0435f80ff092212e4025800d042255240ed4211805603c45e080ff00a243e426d826683b712e4015804b001a3a7497d8ea881ff00ec08780f1005603fc5e086bf092212e40258a4d001a551c26140ff81e2043c1088491097200ac5e0804b149a076c24390f5297605248128fbb29c614e407f41db892212e40158bc10096293474e86c729c6236446f819f21c224bc0ed4211821e03c40f284b900562f040258079097200ac0258a4d1d3a09d4a7140f1821e03c446541eb821e3e520f1c3b9102103c608785a1021e264c2eb810f03c6003401584b901e251dc46b90b5092200acaa28041015209c484e9393097d078e0f185df021e00ec0f5905529ba3ca20f5c5df03d6121c01589f3273907ae35f84910076043c0f595491c9107ae0f1810f0bbe51dc35f84912a9200ec74e8c5d27260eaa0f1c1e3021e16820f1c10f03c6084435f81ea84231afc116803b1e4e0844724422d8bbe51dc46b803b07fe253475941e38d7e078a106c3d707ea100c4b341e3821e078c0f5d0f904c612442ef803b098623648d5819f03d6) (ReplayFast.packedGroup 6 0x8142518243051622b46db86c100e908161458205115a36b2102c533082a0812145c8ad1b65090e2fe91be83df07c49d281f92ef2186c27697f703de090c14588031d650a2e24f828b0a6613f43c9859f11fe46ac4da428b85065acc48d90e906bd090e24f8ec90a664bc420a8eb683df3a8c74e8ea7082a26820d6c00703dd062e1f08e8d1d2e06b46d390f310762304a8e8e91089a3a340c5862f088d06b674b85c30a66127c0f881f91d2213b420a97792ac23a6a00ec1970342007424f81ad048606acaf7849f05160b84141841085c357bc2f984a5051600bc23f8459099e1aec5c690c11f010a2e70182ff005a18c44814243835a12942f9847f08b2133c35d8b8d2bde0a2c12180f50be612945c68459035a3e0475385d908fe27045e6875921861e1c39289868487127c6d48db722f2246c85a88fd14fa4b94567853104850a2e25285f308fe116426786bb171a57bc7468da71d3643cc3b69201107106b6af783e1035a57bc01985551c2230a46128526835b40a46988d2d06c2381a0d0c1ad032e00740d041c59016481440641a188fe0684371845903725a240e280332d12127c4c58a67051614cc165c89910e10a2e35e8fa8838b299c35e8f72834311fc0d086e308b254a4b4481c514ce0a2c35e907c85172d644159192838b5bd471a41ad832e0f840d0847f0dc61164a9496a51b42397c37e8e6483431a34040c1f108b607e401c96890102432c371825307d216120cbc10901e2065c02582fd02e207f4bd890f2832f03c400e82ad00c60bf40d0817b08ae127c129819708ba00e47e88beb05c20eb47ea828d03ae1054b64840c832f0a2c0069730803b06b400e80a3038a15540cb423daa3a3dda0cbc02f032d07166ea8c051802375c0198526835b00740e286e308b207840d68f5283c317e426b41c5803a07f403fc55505f9007605181e1003a01fc6268f55197232d429341979eca330465e852680ff117c2fc84d7001e120435b9779032e4e940fc861b0cbe542c03f94031206065c6638f771f023df40e284fd0b9a09bc5c0401d87de007402585030a1e149a0f0c0a30d1a0ab403183630422042422b8253007211742429545085608f40408beb14ae500c0e2826d0ae20b2c0f083d1279e1032108c25308be120437185d304210d8e7a982fd0bf2117ca86421180fe135c10885f92bf50bfe7018c13181e149a0d6c5551ba506862aa81fc832f557c02540dba886055422f94112a0612240cd939d03f2175ca8584d70dbe196c162840f1741002605683e100aa0022054c0ed03f900260cd800901ee02a200fc14b2b161164a2084f3007a1c043118cf915fa53341b1801f2ba617ac0cb82ff01b502a622c9441007a1c040d094110bc5002601e868d001243d496f81550ae205c414183df054e06b42064009807a4b7c01e8c750ae2127c17e828d2332205441f80090152010c1ee41ad86da066c0b389fb162628ba02ac48903361a3422e939d288206b4a819443292656cc02a85d702aa542c26b86df0cb60b14a6d8ba0835b014c0d68489273a186c08dc6c1093e046a18ec16b07f506b618e8955252e0dbc0b581ad086d014e22e9441006a1224041819b24de094c4239545219a523c46e857b00fe014c2b845d183fa185423d405380a61f8484f830f0ba118ce0768db887c30f8473144478946111cbbe8017235d18c630d870087c303c443683e08c2f3adc9598ec88a5b17dcb4043e181e202b41f0852d03361a046d0460f889a0322106c20d24f9002609780088a5b066c3078e431b3e03b42ff8e4f0b9e14b40cd86168a5b393c6cf80310d1a392427e80492a3a230c46386e311d220a4296806d0e7e088c22c8b0501ee0c8c2888ac28c4b03b4a2f460f8c1e066c6d080ed0c2f1134942460f8bfe182c37194070336116407b8da101da01a60188069158e5c2440f8b591d65182e5298e908bff1b8caa743e181e20f8471e8e5b08be0a0c346890a8bd317ac58c43e181e21204056819b0d1a117c2e986e304a601fcafd8211960a0d4438e40ad81463d74051821102f60f8476d886d015a3db47bd88ad1bbd02b622f97c309061a7ca8197791f223dec7d08f4b1f4a0a0c02785cd01590f86051821102f60f8476d45078dc6510c22f82530a0e135a1f0c6e32f3e51bc22c96891eda3e947d086bd1199084673180a38146395c1f082108bcb17ac2af885316310f86767810908a6128c91995030bca1224041868d0bfe1d7c30585e929a61b041f0460b81ee37d47c08141159a3fea2ffd23301921aec7aa85e929a60f8614183e121e620e40cf8f632d463d5a1f0ce011bee0f8493b96a28bd33d4c4568dd2835b5e3c0d645e58212177e25184530dc64f52108c5df1d9e042422c94110421178e2eb950b09ae196c56442119eaa3d641088f5e8bbf395c08485dd8dc6116426b85d7a88215d487a40558dc600d412980552195174e371956e8b97116412986e32a8a015603f805500a6354a2e2c5cd1701028e42180a28513598420640a3814603c20cec19d0b6d0846b468d5a814708442e28e3d01463684bbf8e5f1cb60a248a090f281473684bbf84a52a9e205c35d80a30f22010c5b08e5a855317e4b5882a90fca07322e2c5f90dc6116426b400d801a1f3a099c00d02650fbe00683ee8b7700345e945a5801a49ca2d1c00d2e39))))) (q (q (q (ReplayFast.packedGroup 6 0x21b4008804702de036c0d494b30032018c05081d1296607e423f84a70daa0294151856c83a307e427694b3276a07440ddc5db03750746814829b20a106ee0968539289906a6a598f4283471b6430140478022036c023816e814b117c9244047a74a07e439494b3094e018c04380a1008e15249d984f323921b541514047808e52cc7bd4047a74a07e4394861b2966116c23f8063010e155c09d83830de248c402382b7243a02920b7c0db002205bc0008f7f04223e8a0b7c01103f213b49d2861b000204ecbb6844b20c22e34052c0a51765036e06d97df0021046e0a08dd681b700041a18de281b3448c04740578de24b3a027c3c71bc500460278005002205c40d4840d183a0eb2008c04f000a00443dc817a808f114402b84ad088a545c26f92e68023013c002806302e2000422b847929ae20ac41883ff23ce439423d854f0022011c1d640118962091409d85db006e114402b91732f6e1114008864501ca03642828571036203e412f816305e60d14157862d0fae233a027c17100c6013c1f7800101b60eb4941840c809f0014031804e80d7075c17e404f810e00e422e825300d6046c07986d72df60fbc046882b216a0eb4027928708f605ec242816e8237000406d406b84a611741f780010aae4dd44158831216a4394008857101b603cc36b96fb075a4bb4677816304e2046c258889b0376008406e806b034506ee091812919ee344a08dc557055503ce000847881b705e423c40478276155c25894d703a220ac0b188bd137e507c9658608802304e42ed97eb163a2022002c1fd0152234a000c0a1008e001400080ac800b0a3406d978f0022001402380db051a03cca2994432926099c0a48f3f1eaa0a0c29c84830d1a028415380830aae127c9d281f90c36188c3148151094a06449788415134605b480540f3808e150206dc047052e00446e940558276396a023c28d008e00f4380861b02360f840fc84ed051a510c00280db051a121c01e8005093e3dec2ed85190a4e3dd40a48f42808f03cc10d81bb051a121cbc7939d00aa186c02383ad0d821d3c6ad41bb85060014008820c81e7086c0dd868d05060a342438083000a0044050978f08ba4e7402a94410e52188c30084f709be03cc25b8150855711ec3ed817a81e71174223866308922b2432582ab01e6179c5cd41bb851a0a5c00880a101ee02a424690f50b9e05ac4ef81bb13990ade7be92eb1eed0a3615b886d000a1a34050828d06ed0f8614b80051bad0836050868d01ee02a410642ababf60aac18f9162856f001414b82b703fa0a0c05080110d1a11743138376856f001400082b6863b059c18e4377854e1662181c4a521b10a5e14b886d06ee0c0c00888ad1ea50dde1818297000a00442aa886d1fd10c0e14b845901da00440329284803b005c00e42978022042410d90f3107220ec8708195178a49f210dc00502e1083615389d283b71b7cb7e406981da176c92740098bce176c25c40058012000624f828d2d2600140008376803b113423f91af0f9210b2004c01d00d243e413190f50256121c0ed821b0c2a00242ed86e308b2134c6b984a51f1100260ed821b28de0284004821d0086127c106421ba1f2098c00880a1015a3d5c87a812b007a1dd437184590e02510426b861b09da1704619407f8eea04f42ed803124fa20848d5807592da5dd42b5406983b61504076801d00ca004407b807500fe01a46af85710eea09842ab862b170a104c8828aa680d3127c07685db00d210320cbcaa1154e18243fa8aa280eb076c243807512c2065c0a5817a832f065ca69817a832f010c2b8821b081901d60ed80430142002403a8302803b065c00e406982620a5a00ec01103b6019407b80a1003a03c437186250142007407683e10bb6004403280f70ac201a435e8e6880d311645c680a1003a03b402180690c1515864f0854b93b613344ef454180220422293c13102ce5c2caf145198eea11749ce8d6f0855076e0ed886d03b60dbeaac80f083b7076c1b785190022368487c826308b2177c37193d5094a374c6ec8ddb2bbe378228cc0110d1a112e23f899d0b950dbe0ed81fd002203c4423857102120d8e2ed845d1ae5076e00880a107c200240bd8ddf0d1a04360ed85ca802302840cd810d011202b41b1836f007a305c87a97af0256116438094410c3613b4b47849f08964d748c4801111f223c44d590b12d7a453c7a8444b9f121dd4344892121ca15ac2b485d90a723f9a223c6bb0d9603ca21dc44f07550fa6311815087a314e4206436f821a0d8c22c97c286c70d8c60b810c86c704342b880a10336022405682df093e045c206410d83360284086435b893a0d6a1b0c4a50bc9037e04280de837f0e5c0df42e7a88e0b9a1afc03f12850bfe20a851885c300ccbc1428b8f42229a117c49525fd082e226844681ff1df407f40f3855a03ca071c3110a95009601280e2840f43a42a0420589ea285a0ddc1bb0ac10436086886d003907be3ac87868343081c904820a821b068424f810d009607bc2dd841083df10ec19741ab809607f2086c1a1003a04340f2844b091608bc0fe41a1803a065e43680f082eb153c0ba955080eb127c86e401d803a127c03a81ab1ea5062e22c847f2e8501d672b801d832e068400e80750876065c0d0801d00ea1de47b2407587c2062c0f78e5b0506) (q (ReplayFast.packedGroup 6 0x12c246411d82d6059c00184ad036a05e408e844f16461d0451d976f214a186c0f48437091a12ac8c98833135646741a4849083d31d04852861b16465dbc256844f1476601caad8909008213e431f811d02f2000c0da849d03d21044138828b0d764c920f4c347061214cc2e1939706b620aa0dac1f1009505e631f820a80ff28cc03f4167afbe05ac00186a7055a018c0bc8166835700cc20a8533093a0b2a0c8cfc9240d05aebef80f082cf07f40a5c47b04820eb208dc3ad19e6103203fc485010e4e0c008867b040900160d5800380065f7c0024003800600047b04011810e152423e40058212000e001811b00fe08cc002801100023e8c6f1812f8bb604f4a5c807510ad000e00881e90466000c1568c4b292501fe0028003029606d40008c090022001403f814b000606d41ef8001009e04bc7a7821702ce263494a412f800237c40b3812f035e58a442b414b83d208cc24180830006052c0b58b8d06c105ae03f80050022000408d83df1f4e05ac6f1411b800200140018f8a80ff07a4ad98011000a07a40018233291e000405081910422046c03f41b580023e2a0b5c0ed0b9e05aca98928f0369067610b8b068237173c7d3407f855a28142fb892307c5000e03f81e9000a0044000811b00063e8c10b8f4f0bb6059c29c81310b1206c4027949328a609947ca980d1ee1000e00280011f46085c73380031e9d046e0f4800500220004119848302924514a21804f1ee2046c6f1407f83d208cc0aa94430106120400280a1043609dc25285430bd617a42af83270f061df40ce84df04c200f4b4d807f15f909de10d81e904660554a2180f70002001402780a1032208444e6421b83d208cc0aa944301ee0004002804f29a60044156820d05060f9c2f382770bd62b0459e821a84ef07a4106823302aa004415680a104ee2cf44d795d50f1e0e2400d941484ef004400080050466534c0f481552886013c106828307ce03dc13b4283a096046c71d4277855a02841538277155509862a185eb094a067400f924b228508ce00280110002085c5838e66843708340a68549295a021c24084a50bd60c0c2f4855f22de06743c2838d09be450c5248127089a1844164421182ce05ac7f2420d890214b20f4c001000a11e20d1d1390d61046e021811a80eb46ac3ba8074823708a493a9748808f179c08d4005afbe001200ccf93093a0062002c0110a52001402384b103d205ec2ed81a301ee07f405490f513be04ac304879f09fe0eb424c820d190e0cf40b1840d08ee16fc06e975b224d068e9da83ad2f1e068a0f4c4b1010614a422b82ad14720b8a023c005002211ec0f4817b05560e041d68571276a357c07b80a9008d07a623d8005007a07a407b80a925be011a0f4d3b525d60eb20d1d80d05f9001600880f116ce0eb41d2800482371b2c2b040978c02277c2e785db095501fe007860f0631014e242822117160b1c2c1856f0c92464a023c0a1063a06444e6401f8bd6150c92394c080332c1c72f4011800200447bf804700a6004466280a10032150c2589769064e05c422c936880330044029807f008e006404b80a1032203dc08d81a31efa05ac00f85f7058a103c547409782aa43d200fc5cf02d62a4a00cc01100fe014c0d184a7008e028400c94d30daa0a8c00f401982960064662809704ce2e2466384890a9211f433d82050a8a47220d1c211086d01fe02987f7002205c2029c07f0023011c02980110bfe03ca008c01100a6011c00080a1034603dcbb48191000243d409581e90c2a086c0b38fe483d300046f141a3afde0274a47810d0187110c17b857110921022008c0530022027a029c0470346098402980c2831f0bf4206884908f5014ebf78052818709840d18047007a31d42b880c32ed216942e840c3808e018c04180a10a8612c4bb4832724862e149b4848903fe00f463a836b01ee1b5c51c8afd0c9e1984332830105fa030c0f485ed031e22ea0f4c5710b4a02a4391840d02ce0d5cb148abd155e2afc54a8ab9104207a4175876f24fa08ca130c0470bba068a10dc0ed1399068e00880f10022011c0d186dd2a9e26220d1c3c51cbd011e0d180471ef5068e02381a302e1084619797ab21e9068e0238211043600041308f7f08b6120c25390b90346418a130c1f9274a13b430d845b288604ac24184a520c6134c2f886bb1f021a148ab85e08437011c10d821084a72484872974a8437000410d82531efd097e3ac835e84a7331427f8f77093233347be421b80023dfc00c848303fe00f422c8b8d0e0218a43c38f810eda03dc08d8aca8423011c03fc0111cb5011e008807f008e05ec00080db29663b0a023c07f008e086c1084245875a578423d421b908e0d8c2b8421180fe011c00880f0841b4a4497640dba966043203fc07f00225f7c06d41d19cca4c0472f40db81b6027c0d4c47f010600f404c90ab04c6056c181805702df1164a2040db88fe000404f803d013204ac7d386151bc5027e0008e6680ff03cc06d801103fa05ec0788487007a01fc095809e80ff176c07680f700fe216c206407f8106121c0ff80ed114a01fc2b8877505fa09841af8aa681b700441e2847b01b60d1c3ed83aa81b71854a98812b10762304a8e837f06e2121c01e809f813e04f4131857080ff229403f8570814b1204bc38210808f52cc22540118022) (ReplayFast.packedGroup 6 0x5b4009800d059e04c460b8571081a11e412483ac82db066c382414589f60ff42b3400d801a004a066c3fd08f1003600680cd01e22f040fe8bc1028a02a409d85db095e01749bb883123ce54b40d84145801a0422066c131019a04cc2b3811506fd03365e080cc826700bc9bb882f26e60eb2098cc6d0a5d025e247844304760ee2026c0ed012d010e2ed925a801b2f04006804328aa0514443804d03f9010e5e08043289603c40fe802f020211e420683ad0a7202446bb823e808703c45e081fd0086013623d86fd0759010e017897102c611ec0808479081a126c0c8400d809a515403a80f1178207f4006802f012220ac45e804308f5040609a840c80eb55f49af829900420b9a026c57101e22f04026957d04e207f401794fb08190136026820103ea1032026cbc128964eac13881fd005e01d4017804d081a126c0fa4075a9f61022026d4fb07f5004e0bd8171020201d4026813100260524bdc401388f2040403a804d021204c401c86c101e204ec0478279242e20cc41590ed05fa26ac40a82230d0a43449dc861b0026074c1aa92bf17e25d4c23d4131809a01e423c804d0212176c03080f102da1032026c07501ee04240548131090e01348a284790d820bf407a81fc809b11e403a81090d82018407b80a9026200f42ed804d04ca04ca026caa11546065c304860110021fac3fd8587009a2a6a098c3f3012e221c09889d082eb1b0415d94fd0d2d05b629c93d7289a20cc27689ab218a186c4a741338bb604cc18483dd0d82533c29c90e910ee47d411f843a826705b407685db02ce100c1d48539026609e420a8049092e208457a911e82db03b42ed86c102ce144c28484030a7204cc13c885711062394a6a943b094206c415c83db02ca089c227889528822c9c8ca894b09da1dcc27c95070a55059e36080f4826746ac0cf95e32eea4312098c3912b0e056208ec4b328e501d60b8811d021203c403c857101520f7c09e85db00ea2c0208ec5710b1a05c42b8808f106626aca2e8478822f02a4084410182f6045c0808c1701e1046e29c8415092e5912080c117009607f40b8847902360794017836d023a0404360919322ce20cc3b9876913562054862827904b21eac9dc81dd075e45a431088b1114504768c9882b023a0eb41e8962e823b10342199193106626ac862883121ca24bc895802f0d82459c3b9811b03ca059c08e817f275617d413882b9044e0e8c5c58cff0d250476079847a823705c423c8279232620cc89586c10572046611482fc822f046c0bd8571023a04c426185671a16102408c80b7022d04c608e81710ae2517448d90e90512342c078411d88f205c42b8804b03fa1acc8c9411b82362844078411b82f611e4044800d07de15c40488833135651740b841038d825174aeb962081e700bc24d853324a2023400992148143153c0c4409fabce178203fc14928850186098840c800b1db45d940038b2a297a000c07f007a0014001800100c22d3cbd78843013d01fe0308003014217cc22c950d020601fa050c06100fe02840798103800a00040ce8f7e81e711fc3719529000a00047d382411f29028603f80a1000a000471b849d01e62c1c70a40f380fe018443680a1000200147058e3708b211fc00186e303c254a471981ab1c490286001800500c207c4af781f92a16116c0008fa7000a000490d8f94813f3e8c10b846280ff001404f4061800a03ca00cd23d04690016bef800500c2000c2ae80050006006403f8063020605ec03f8003000a0b7c2b884ff081a045c24c83ac80ff001460b800280c300140418019090e12c4001948b1086097c0bd80610006522c041848703fe0dac2b891d908190186a4584b1028605dc0d3854f0a46256c6ae85bf09fe0372029c3570819010ea8e83ac8033001400c800305be305c87a8571025611ec206816d066a506a00cc1fd000a121c00188750d3e4ed40bd847b0b86046a002c003003200142f9802788fe5e02002c02701e200140b88b67075900160788019004e000c0508043000a113c31f806100a601fc0bd9193106243940b3840c80ff1b4c3cf81a321d5014e484802102ee153c7f19551025215c48c9878b001a0d5441988af00a61dd42654053898207ec25c40438006012c25885430bde010c029821b2325014e110805300c5010e025821100a6010a013c019055a0f140ba80f1004e01fc08e82ad078a10341d691930a7207a4415411d804e05ea03fc02f0962000c0bb854f1fc6463403f8571001a0244415882f106222f40ca90e502f61dd423083ad0bb2126442e856a80ff000c08e8b2b23260d54419881500d60972013c02f055a0f1400180630962150c2f7916f00fe009c2b881330122086e41589bf0759009e25885ef0a8645bc242824d09ea490c27991c9004e107c1e441e98932105444c417580061a9c0fe416b8de65ada0b3d76708c104760bb82ad00c605d2021cb6707550066050816702d6047400c81e90086086c4368f7d232620ac41790b5032a08cc67784bb0d8508ce25d9034843700041dc84370ab2151c24c919311a61044419882b105e03bc074827f04f626ac45e819506164f7c2bc8917056227ba0f4c0032fbe07a200cc11d02d6059c10d8233232620ac45e951d003108ce8c9882b117a08f210dc49d02d6059c58380032fbe0846025832e83d3))) (q (ReplayFast.packedGroup 6 0x204056819b00fe155c34681a901b60c7418485c92bc235cc22682c8800302b403f80d501fe1b04056819b00fe00ac07b800081ff155c0cd808101b7229438240d5815a066c03f85570d1a036c43682b1058e04f43ba81a9047e14cc06a40db815a01fc081886d056102b6056803d2f5e0c2a056c02b00fe02b418c855701fe036c60b803d27b604ac29c8f75056e03543b68f8d0dca24dcaba8f8900260a5207fc7050545036e03f81370eea14e406ac03d08b21c0407f94410c361aec27696e101a902b6360807f10da02b406d81050eea0c6429c813701fd0416360802b056e08a401e84590e02186c0d681ba81ff116459340db85c60ac409b853908b221aa056c86d0d8200ac60b82ab049600f438082290062186cbeb407f8056095404480ad00fe21b406d82c708b203b4360819b005603dc2b08ac70bce1b7c12440db80fe00ac12a8167010101fe2ee81e880571a3410d810d04360414bc780db0d8201fc10d845b2142186ca2084ed288604ac2418089218a2484872802b03a60a3203fc21b2886540c07f806504ca01fc0a78155161e036c01b826105463cfc08d824a821b141c086420989364d7206dc19b0436510ca8180ff00ca116ca2090a101b600dc2ba84f32b6605542ee84d70a16041436f865b29b6248c5d040db8436116c06d855728824284394861b09da120c3468083082613dc0cb820881b7066c10d80db0101082610d94430256431448d892121d243948f594cf047d074e05687750ad646242e09431050500ae10d94430256120c0448c172f861a7c056977900561dd459385390a660b2a0dfd791141d06ee14697af2f86431417983bd1f1100062ed80010ac103fea49821a81ab1a642b14079aed65682019c1fd0436021406a8079006612d4b9c80ff0376115c03e41bb8436014407f8553033600e4b9c84b501aa13b437884130706168c0bd85db011e513c11888330a6211ec40a8187021e1e0426f855b04e25d6427b82fd0e5a06fa07fc45701fe0354276817b0376103207fc21b276a5ce404280d52486066c0448233011e20ac477840d075a2e4423d407d840a121433d80108067074c0b68209271201e404481fd043601445e080d5006615c401c848509e6115c3dc845d273a2bf4134807d01fd08260fe821b178205c40fe807908ba066c044823302da255c30d820883a7074c22e81fc83a707f403c812b02da074c4ab4209811e20cc4d590c508f1074e30d816d0f72086c5e083ef05fa05c404895e9106501e60fe819b01e201e410d41bf84b609641aa81d32bb608e4104403383fa00cc17e821b00a22f041b684da827356c41a7403386da066c0f2803303fa05b410d80d51782014425a841316aa44141338d9721f248ec1c081610e1900ce0cd81fd043603545e08033291e088c01a84890af6026c0df836d03ca03545aa821b0e3e0d94a7397f2806703c409c84850066024441989ab10c620543fc803304410e0609c813d097d0dde6c385392fb106ce2f386cb03650006000863286d70004a4b42078002081a1b1c0011c790d7e0008ca086b700047784349800237321a3c00119450d0e000852485270004149433d80023c6219ac0011b810cbe0008ee0864f0004640431d80023b7218cc0011d990c2e0008ece8613000476a43018002320a179c0011dcd0bae0008ee485c7000477142cb80023bba164c0011dad0b1e0008f04858b00046e442b78002370a158c0011e0d0abe0008ed0855700046de42a780023c0a151c0011de90a6e0008f38852f000476f429580023c7a146c0011ded0a2e0008efc850b0004142428980023c6a141c0011dfd09d6000827484ff00046e5427b80023cf213bc0011e2909860008ef884bf00047954255800236e2128c00104a9092e0008ef284930004789424580023c32120c0011b9d08fe0008f0e847b0004656422d800208b211dc001195108d624d86c50a3505b6000816c81ab000411a821b2e7200e4028816d096a1174215842f08da035403d865f17b108d601c848508ba10aa0c9c7832aa6585c0c94233821203c4096840c84471224937422183ae137210dc0010529085e204811507b1010e9bb883123ce010a10ac11508f108461fe83c08403123c1fe844283f702d4259829d0db64e0491b82d304a24aea030c06102f507d601b81050d76135c36280010bee3b82082c1bd010300047694037806e3dec6ef868d00022f041258081089503e647f89292e6a49c40c44077899a2f1a01bc0010d1a377c0b681fb00a207d401b82ad0d1a12a4a4a8d9725b20a9404280510952365ca4a83250622086410a807701f25f4423f81050dfe1c0c27496ce83f7000412582ad0d1a0a9c13c871083eb000436082ad0d1a07ec12581f5054e19a4a49944304f23bf41338397146a28bc36f83e71e7107ee02881f10952117c01c93a508fe553403d41f58002092c7868e4d272e20cc4d591f7218907c6000868d02d907a60008eda835706ac23e41dd8b661d8488a41ab972a06742da41a38dfe15340ce8ba70b6906762a697b2832f1c0c33f8880832323c448d96b3124e26d20a1c14327a221ba0c4c6bd15ed05de3998735087e14fa015c02b1f110026004841c827f04fc329416d852a0036006817a802714f417f400d80260034167816d1a1604c44528b8f048a15c20b6c013001a) (q (ReplayFast.packedGroup 6 0x175422696851bc9021e6f181fd0952003c04d886d08b2375c6f08dd5246608d46f2401f83fa5dec6e9804f0136007c04389251aee5bcc047408789021a14343861b0ece502c2148a7504de1334511404f83fa11640078de1027a12040bf8023009e1aec36086cb069238ec2fb97c0809f003c0708433027a542c0118087069204dc27e80f7009e2772043c13d010e065c6e9408780fe05fc043861b0d0a246c49290e91aee1bd2043c07f001e0384219813d2a16120404d801f243210b4016808d105659cc6e8808704de13f450f408782fe01fc09e8023041a021a070cddb01c207f20cbc13704a903862518023001e026c0cb827f00ba11348ca84df01c1065e0cb81a30c5e126c0bf807f0d820b62070c50d01c20f3a0d1c00f041504f600f8da1004604f401bc0370276374c1a6812b03fa026c12a82db095216c40b9802100b6532209ec19702fe068c01180371ba6003c2768231027a06ae43681fc834705fc0cb8023006e07f427681a3012220c487291890d82454c3b6800f04fe38e425482428347065c0118037001e001c6f084ed0411065e0118de282870c5419282572df5046e36595c8801f01fc00c8dd30066116400c8dd30066076c00c8dd30066026c00783350482504495182c4801f00646e9803308fe065c6f2817f0032374c01986d5001e1aec04284a5254600dc2f585430356046c0a18833106226ac89591e70d0e1d9c9578b19228604ac02e81b2828700646e9803327ae023c6e8812b02860d820cbc0191ba600cc0648de51bbe00646e9809b2546375a0bfc09b1bad050e00c8dd30066535c0478037025617ac1068255187607741e6411b86260c7c191869b1a29026e12a812103f9024e0428934810f37944968de280ff007c6d04075850e06141e59236803f09540fe8121003d008ebef81fc803f375c0fe886d1baa007c0f28416803f377c2b28dd3003e43d40a48dd10046046c6f2402383fa095422c86df00fd007e0f282ad2a75006603a801900460d8c87a812b2f3e1aec60b847f0286007c18481050631008e03a85f3004e006414b8093003e00640bf80230d824584184807508fe021c18184a50be64f3400f85572aa2015c00d91af01b9008e011809a82ff05fc03a801f0be611fc22697c5005e1aec8b3876d00322e34197417f805e007c03a801902fe1b048b3876d032e2e3412f4197803e00bc36091670eda464c4158075003258bc29c8b8d06b505fe00f802300ea006417582770a7258bc4788b8d12e9008e03a847f004502b60b5941715fa2e1204dc0190101024e03a80192bde095200fc01f171a01d200fc01903d2006400f884306c5007e03a801f0902008a00fc075282212949d7801f011217bc2a1819b12fa263c135826906da054c0f296b10cce0e4c1cf8399132a260c4bf898506720bc41d787d92235007e2f7801f004e01d200fc075090217bc35b844d090212942a181ab0346065c00f40758032086a00fd1db003e0c7c3d640238dc606e200cc07525ee17cca258023003205fc259885508d6164c04985b680eb512c00c816d00ea2b8c011801909664bdc049d0a3015901d600c82e502d9008e0118063055a0c5c03a40238136008c259801902da150ca6f8075803205fc25997f50125008e2fa817f0966006404d816d23821e748e88543004601d4b2480852896101c1da8b6326b64bdca2c91db0ae20e1ca5787030cfe09b423e857d1231057e0af8baf067e2b020afc33706722b7205bc4670af1026e2fa86df08fe2df203ac17f0bea592425980850046026ca25895126be506497b957d0042005c5dc8405039a47748f794df03be02dc56b81eb0dca5a2c03a815e816f55f40bf941900320a9204dc023013605fc2fa9649096600fc05b91c117121e74a2584df010a03748a1831b00b216b205bc01902d9026e0bf85f5003200fc259808502da150c8e0942d27661e748de40238136008c9af409b8bea05fc25985b708d64e1400c8b9302d9008e2fa817f0b721e8c00c94b52af900660bf931b26be017402c8221090e28449ab914303a6008c11081ad26be0174243931b14224d5c1c1979b0de201648a1957d02fe12cc042801915ae2d5c35082dd0e521cb4a1940238442121c0dd935f00ba02da00cc22121ea07040e1935f00b2017400b8487263628449ab9143035a0e0c9dd957d0136008c010817f09665e6c8d881f30c5600641a9965b05ea1082110c1ad26be008498d926b044608e40fe822127760b9a110c17b02e203c4080802f0442118211cc47f10a9088e9af805900ba05fc4a291dd03a50886365967483a717d499b41bb904621520d6cae30bde150c9af805900ba05fc24291db22861bcc12686390afd069e38d8786820303c4080817a816f14ec20a81a70802018ca588c17097a15c42cd80b72c6506a623f875e833b0f0c1c58286831b2ea41b1415589520cba0a7c4a9010a11dc239819d0b7d04f690b8e08826f12a42ce411b84a645e2086c18d2b69035615f826301a902ae24184a9030e561ca6180ab246d03ae254854f030e03aa056c7ad031a02b203fc4a927a9012e03f804a820b0d5c1bb410380ca03da068c31101a103fe421810881b70f4c3d740d5aa9e056a056c3d3246d00de01b8e328107020c042836280ff2f0410d402b8436000622c80010c364282000c0010776) (ReplayFast.packedGroup 6 0x120c2d4809302de5f7c02b406993c2276415a89ce808b0064022807f00ea0dcc034407f809e03da03ac019003a0fca022c01d008a01a6027800e808b00640228f5d0032011479f910d00323ed441890e5171a5d9c7b1404f837a0002022c01d000200640de80f7001e03b4044910d0ef5010e000854f0126061c2598c3b0b7e053c2f887612b6d00760048011023a0002004c00908fe0004004801d008a010c15093ef0966153c0c380190126053c06e975102520a1c1c880f713a203b40074045a88e0002021c001003a0a8400493ef01d600442a781870966006423f80930d3a053c06e975102520a1c1c8845901ee003c54e8b7702821b2c7b1401d8002061c2599236801300042598009090a561c443814d00e9002600080190a9e061c259810f0012121c01e824f01ba5d440948149050e357418f82a10142450c30494410da6007201bc033021100260008019030e37ac2a7810f096646341df824f01ba5d440948037008618241e6866d02f628842ec8008808700043a292f7257900de0008019030e37ac2a7810f049e0374ba88129008600dc1e686090da6201467b816080870e5491240378002001c00c854f021e093c06e9751030e04a46f5829f0b5619b435186ad0d5200dc337867708461094315861301a6148201bc45d083603dc290401d8d6a1ac4236864f08610046000801d0022003425981871ce10046000801d0022016401084b30a9e061c8c683bf0032043405586e321325c8200ec0012b0e221c08f801c803f00040668108803b0004ba8814d030e153c09484b300ea35742bb8592802356440004007810a00060038011001e000400c830b043612945c681f9274a062c19784ed0c360204021818d013d0046000801906160c9c180803704360194076801f01ee0044164945b01060d8c24181ff004e2e3422c80ad19c60cba008c00100ca007c19380370436114ca77801d13ed001e01b81e8800300dc0f48001000e003c18e853300220bfc164401182f2086a003c21b08fe5e1a000c31d052e170c299821b002207e401b93a50e5213dc27184e108aa00041b18007025604d416483192f6a048c47f8163045d001e10d800106c6126c00881f909da46249ae88fb000e47a2021d2a3061500de021821b08b2009c2fc84a724661b54436803702f20c04193831d05920c2c19782af09fa4c0400794b303f20204a85856d0d96270a021c21b006e011422a804301ee013c312800e809f010c185404580860c2c022804301ee003c10d8459059203b401b831d09fa5f3c1b18ac32a165102022c21b274a186c22d8065052e155c43680a5055e07d40008a1306c5010e14b8043009e086a021c21b0bf2120402180450592113425184cf0d7606d400780f50101011610d8459006e0c7414b819b0146010c10d84fd008a003c05b80810452013e43682ae808b0a5c0cd80a30866010c10d803703f2542c10d85f909a241ac27e8089008a21b4b47826f0b8a0552022c5f902a611c41548bdb02a9010e10d86e3043611640f04037806e086c2f58026806f086cad9801e8047480c2c7401f843600640088297001e007c011833d05162e34436829b048a000436083e704520d8c3b8919280471164a08401f802217fc0f44011852e00441b1801f004600dc17080868047008c01bc55702da007c01b886d009d00de14b86bd0eda003c00891a706c5008e14b801106c60b84011801f001e00441b1802f006e4dd441989ab011e01fc86a861d011e00dc01793751062439441781950276176c021925f05d201a409f88090766089411580450a6e078a047c22d06be2e3411d407f801e00441b1801f004600dc0348363005e00dc9ba8833135601fc431808f060e0c1411281d507d60d740f6408f86c600dc09d802b0766010a03fc7730c3e1a22015c02f26ea20c48f3882f032a20cc431813b0056002c033822b07d622dc45a88970bb606c4067807f0ed214dc9f3407fa6ea20ac5f7813b00fe109ca27407f88ca14d440781d903ce1c643b98bb2806f00dc13a827b05060a2422c9688806f00641428b8d054d002e005803704560cb40f6403794120faa015c33701ce43fa011c01f052e00441b1800f005e464c360916122ce20cc417876d135644ac43181950d0a00dc011913d299608a415c8281010e00ac0f6800b00ce03b48c9883322561b04a658229105e06540178067066e0ae41408863227a00dc8b3876d22c20fb445b80e9112d00ae017832d00fe00ac40c408786860d1c5c6823c80ff0cb41f688b7111e0bba011c2970d8200441b1800f232620cc4d58685102a008c30690d0809f094411f8b8d0491008e14b86c100220d8c0079193106626ac342802f22ce1dcc1998022806f09f411382b88047007c14b86c100220d8c0079193106626ac342892f225600bc8b38969122609e4011402b81ce5312011c6c102ea0aec15c84972cf5007e14b801f00220d8c079800e803f003c040853305fe155c0b682c908fe5baa008c02b052d003e12a807f001e026c01180371bae378c0d592171ba9003e6038c030136021c0fe848100fe12a4027800f01c2374c0478dd1002219ec0bf801f145604f20bfc09b1bae07f436588171bc904f6aa9814d299a1d4c06292c10f1d038604391f303f9023e0078de10136375c0fe93d7105620c4b3991e71bb6)))) (q (q (ReplayFast.packedGroup 6 0x44a548077000200f406f4077afde0032014c02900a7014c0008215075901c60008011042d014e16780008053000425980e301020ab4031810d25ee0ca414e84750f5215c400881fb1c32058c7d984610ede005c014811107ae014c1c288a9216243a412e96d903ae100a014c12b0b16122404c402586264aa2011c19900010086230847b239605ea00fc089003d004600082ad00d2018c00882d502da000400881730ea256347f0963d0162051c234801b0052030414c80710042091cb4593570c56068427796e5071e071a010c001002201a468580f1000201c400880b104e2515400c963d004a02ec0118fe1134a0d540b982ad00d2018c16a8bc1001e00bc03b84150092008403f807d10260c8203fc813061901f63c986bd03122c245ee89290b2e5ed203bc3c106960ee41d4818912624662038c001002202c4b1e801b02e6051c16181c7018207345e080fb062a0ab403180c52b1a11a47f08071000202c415f82c12c7a00a400d8173028e0b0c0e380c1178203ec1a2820306a2039401180191fc226941bd40718ae61d6c57e84308043204c17b4011800201dc0388069026200840118bc1001e00443038097011e01f4be7814480e3000414780010042008c03480110c0e25c40c1850d23e21bcc37f807f0f120534038407f804601a40088607090a29d203bc00100460a7436b807700ba18fc6e283a719261ac203bc001000e0ab40348063053a1b5c3d084b5010a008441e854900462f04007801100fe021c35886b50c8211b4049809500ee0da42888607010603dc1fc88530a29025600080930dae0a7401180210a92004403f8087107a01a45e0800f106e020e30380d70105024e00086d7053a12d401180210a92004403f80870d6a19f423686b10f420ab4031871b0cae47243c480c5029a22243f1899f0599021e4d2868300ed020e20e8fa909ca5f3c1a5407f80021b5c14e80230022008403487a10c0e000400384b50a920ab403188d480ef56e4000402180220004034800d0002008403b80690046171c30282ad00c612d414e86d70f4202141bc807f0d621ad4320846d01060c3c1fc83410f1615c414388908107008c156806306520fc40b0840a80ff00041568063053a1b5c3d08023300601fc1fc8001053a1b5c3d08797098a09b2010c001000e01dc01182ad00d2018c04184b5053a1b5c3d08fb3052202d4042815d06f2008400b826328f259a42b88087134a1ebc04a8126810f000425a85c70c0a1ad42368099033a2242041c00100d2003203cc02f00f101fe000875d055a018c25a8a5b0f4e1904041407d800201a402bc057026101de00080690046171c30282ad00c62f040b6868d096a0a7436b87a1010a01fc91e807d010e4ef403b40878002008c034816d053a1b5c03f807d178218142e382ad00c61e8425a8085247a021c346800f01da03a42878503083210743b68b9f17620dac10782131692195c5ef407795b62ab45608ab300ee2b7a03ec001096a069c3aa807c80ef0ec41be87d100ed021e007832b01de03f4560832d156501fe00082ad00d2018c0b686d7053a1e8425a80850046171c3028bc1001e021c20e80ed012601fc19580fd02bd024e00086d717822862043c7cb01ae05ac9cf87550a1a27c43c387250a2901fe000806902da0a7434680230b8e18145e0800f055a12e420e8fa9098e14cc076893310f201fc264877309e2158c47888bd2a3a52a41a5407f80022f041568add175e2e742de83b1168e083c149407d8cfa1ad203bc4c7126624ec43c88b905260c14159402380020ab40348063004605b436d829d0f4212d40428fb31c32021c0c2909880475da403480930046007a02bc2110001008e04980690212001c00084b50a924ecc33d84851782024c03480f7055a018c36d829d0f4201f4042883d00461704008800f0152015c03b8511033204f43a9826d0ae216448e494670efe20c455391e7036e0f5c1be82cd291a2a6203bc00100ba37142a98163032615c42c881b12242519a02bc00100d220f40784023811e024c00880690046053402b8001178203dc08480011782003c07689df0b9e080202bc001055a018c25a829d0db602d402b87a1246e43ec0c2807e8047000415680630046060c0c28077053a1b6c7d987a12132021a03bc001004606140c18011055a018c04d84af2b624eac07190fb0dc201da04dc00100d2024c0088bc1001e04c404b80ed0b9e032a011c0010a92024c008806912e21e3c0928021004a3ecc0118096812700040348173080e386400681470bf60732047c09d043d021eba38000810b0004189831f03062c5a041c00106d22c5a040c0010272045460584d480ff0b4c168823704d901de0e2969d13e901d63c984fd00ee2f6a034c1210001015e0008059030602ca00ec019003a0562022c001008a12cc02b923700320074059801721564f6c06a815b0662020c03f800f12e209c403a8397073a0e841c880f70102176c0428f650a9601a2042c9d713c627544ec89cf0ee61db4114863481075f6cbef923e810308747c88f6d05f2466203fc00100320074022800f00ae25c4259923704e202cc00b90ab27b6056c06a8075066201047aa8f53045200c44cb919880eb0cc40768f3f1eba3d647a98539082a075c88f84972fbe0f1a02bc001008a120c3f38001008a) (q (ReplayFast.packedGroup 6 0x13c00780130c361d24436800303360f1ca748f70800b00340008029002621b422c8003009e11fc25480051f0248cc36f91bf171a17047bd800d0002066c07b800f0282050c02a801f005e4dd4927883123ce06c40b183b3001600b4276842b002e02e4006801b001a001c017937510624394415805503360504662952f0ed200ac0318269151a2a8c0ac85a10aa21ab4554402b801a14ccb178f7680170004006924f005e4dd441891e703620ecc0b190e5105623bc1eb861b2fd63e0466286290c46093c62491950c9a13e44d3800b0a6654bc0b48767100a1e44901859f2d22126c7e3400b801a00bc9ba882f032a20cc431902b1a963534005802b044a5d22016c00d00f2006ea2d9052800b006c02087b50052004c001819b0c3600140138603009e006c0224005801a3a9482f813b0009006e000800d008200a443684590006013c00780130036032432586d5189240b4752974520a9006e00680411efe0004006800708b21ed46628029002618a4311886d0006066c027861b08fe12a436a94890286055c102847d08564724134801b005a396c04684eb106614444d58313063e2cf4344839b0f5e1d9c5034041801a00a472d86bd0026186c43689ad001a4e5c7b240298002001c87a8459002612a423f93d30c5251042ba97df07d1000e021800310da00ea012c5390051000ebef8007000212a423f8043003211649e985fd004a004c86d865b026e013c007800310da18a432f864b03de312444f8041001a1aec02b805d04523a8c7c080531d49017674c8e9700ea3a6a02bc00d23fe3a72020c0411d6a3acc7588eb700ae0642020cb41168a2d0c59f87b70081010e000800708fe11649e984a92fbe004c3148623008651042eb8150808700040068459002612a423f84d30c96312432d886d009e197cbef800f000639ec73e8e811d1200c411480491682010c48d891f117a0654acf851f00d9010e006804f001e000c73e80132fbe549c7444003800e0004009847f0952010c02e801908b221b4314824327a6436c09b865b004a07bc2e086bb0c96312444f8003037e297c53487370452145c7d48375207101764368f530026010c8c98833005e186caf44043afbe0174000800d1ffa00bc009861b08fe12a422c84d30d76192c36f8c491f021a147fa891b124a067c0248497117a35dc07c843901223fec27c941100861fba02ec05d00c700347bf405d800e000400680190026186c23f84a908b218a412184d3026e3e04012864b03de312444f805d20a201d482e405d801a0064b59891b1efa015e3b692bf0f262722009c001095211fc22c898709a61b7c380801709b25f7c02b8001001a365c91f801280af000400680d11095010627e8fa8807700345084025800e00043cc80db246d004e009867480430034134401f801a396a009cd9722d500463df800d80d2004c006801908f500360008069004a004437c824f00d2007c0064011800201a40128139002600345e0800f005e02241fe8011025a022c4198815008205b41008021090a00ec138919917160bda01dc00100d205b402e8bc1001e03b4006802f025a022c41891e701120ff415680631b8a058c0d885e70882113c01d4041800e0004034800d17820a74007802f002204b4045883123ce20bc0ca8833102a02241fe80250272004c156806301da00f41dc853f0a3a015c1b881990752075c8cc929d06ae15c40c0834b0bce03640db816302ca0f9460f836b0082083c0334057800201a40068bc10266003a01ec24f00010046000800d011201a41fe8025002600441fd8409014e0f62012c001055a01a4031800d00222f040078433004a160479f807128b65d141fb819908050096034810900022f04007800d005e00f2009c001004a015c0348bc1001e004c1d6402580020094156806900c6340c18994a902da161c00080072b6212bc2278619232a31249d9850d0c7a2ada012c06900ae0424012800080af0044034840c80a71e4c03a8906807b04b495a4025801a04b45e0800f005e14f492e81690225008602b8000801b01a4006802500421b5c029402186de0bf4012800d0042210c00086bb002243d487c8c1702560afc2b893ab06e204141ec4021804a210c0f8800d004a006435d8011004201dc1fd4021801a009435d8021007a01de87a8c17108604ac2b8810502f500f600884090db60fd2010c495001a009435d87b5007a01dc478801921ea210c095802080ef00040eb8bc1001e0ab487488bd233209741db924104264e1c43f8292807b1a1448d8d41000212545e0800f009210542198031055a246c48f88bd10c205dc9208439266a084c280822b040d0096000800d00222f0400784e7004a159c0a28019092614f437084e5007a0b5c1bf403d8002003437084e5004a051400c84930ace0dbc17d86bb275609c40fb9198804b1b5c006c00101e200941568063007a466c16a800c80531dd41ab81a5124a23ec34497750ad10096014802500ee01f404e81090ae200440c7407d80020094a54800c80ef0004a548076804b5564000807d00520044012813121f2098c2b880c3022a01fa012c0010052020415680630022009203fc6f907b221241d4407d800200a404082ad00c6004403e8097004b0a7470c8fb3016a009402c83292fe20f5416986b10ca21964850407d8002) (ReplayFast.packedGroup 5 0x210c001800f0032052c0784011800600640178843001e0044078847b05fa464c11490f1105609c445e951d00020eb2007c035090a00e4216800f0cbe00e400b8019113a000c00a802f00422dda00bc003006d005600b833a8017000c00580150076042200ac00b000603fc001800b0212000c16f8c170ae2121c237812b02f60094206400b8006012c02c804f090e00cc022819b08ae14a40058103001a002420693570da6008c276817b00c204bc2ed95e30ae223d447d8265032a325421a8aa280170bf4035800d00660114114803109160024206803d075a1054024843d10422094005885f21c200548f3861d0c3e07b48cc825d017e02f40858273020e0d6419681ae80b3016400184870066011423c86c1171605b41d694d3009215c4b108883110a43840ca971121a101660018033008a0bf40b3847880af0464022404f81da00ca025c003008a012c1f384608097066c87c90f500ae00cc0cd810325110106188830f008100a603280fa801f00a4007403988ba003a01ac039001d005e01a800e801708a40054005800a0112009c017002500a6014807a805f111c022402780ca045a009c5a70b5e0164013401180060112005c0310976431c99a40058096003c0178019088e459a001c04f001e004c30d8011000a1d24005800301da53a4a2d886d1ed200f47b8400d801a01ca02fc00d2c610176006805e800f001cbfc405b801a4b6202cc0070d5900069d5800080af0034a6d4055800e0862029c8870001014602d8000808f01640004045801a05c2021c00d0dcd010600682a4805b02bc000402b801a09aa014c0510001009e91b8000803f05cc000401b82fa000200bc4b300010046000804f0016155c00984590006066c23f84a9002e0044624864b099e011430140118016155c02780450002001c23f80130c5212a40058557002e07bc00185db000a013c0078011045200c401484590336180c30b97c1004e196c32f81a90f35005e00084590022005c6248b8d0006013c007802903a1005e009865108b2013c00780050452000c027800f01da066c07b8a96802300a44368e5880170004002802910da1164001819b009e003c254800b00223a54076923301ee011c74d4011801600a4731800100060014027800f0452004c30d802901da005c08d803108b212a491980110daa5224064861680230004254845924660014014801b0d96004200dc0010952116491980130c36013c00780050452005c018802900060af41f38aef1d95005e0188883110a217c911400b8002001443684590006013c00780130c36464c417819500165224076802f29d210f47b4400b800a))) (q (ReplayFast.packedGroup 3 0x1c543a682ed1036258c3bb87b50d961ef43e989e113ca277c02180130c0d001e000800f0016009c003806f10420d9c0789193001d001e0008109001e00040058103004e272c02b823300a603c423d97cf201e0eb2000c011090a4d5c00b800f0006005422b8001002200fc27980070aea051c020805b0052031c3e38054800f000c00a8019005e000400385fb0ae6010c02e87b10082212c3ee400789e6005c0078003002a115c0008011007e010402d8029003e031c02a80070036072a00fc01f0391005e242801126ae00040168051008e0054007805f008200a40e78575038d005600180110a52115c01140018002) (q (ReplayFast.packedGroup 2 0x1c00e80090202272a003c001000a066c001803302060132002c00300020014003801902da0034230400780060422002c003000205ec00580450eda03c49518005021100060018001001e040c01389d1001e002c0008027090a040c0228557000e00840f2802b06da0e841cb8391073a278c4ec89d713aa) (ReplayFast.packedGroup 0 0x16000400280030066066c0b680ed0206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39698 : (runProg 6 (evenMask 217) (s39698,get4 s39698 0) p39698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h54 h72 h74 h85 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,Z7438,(R u1 Z3 1)⟩,⟨Z927,(R (R (R Z4774 u8 8) u36 36) u72 72),Z927,Z927⟩,⟨Z1649,(R (R Z5961 u10 10) u74 74),Z1649,Z1649⟩,⟨(R Z2483 u108 108),Z6792,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3545,Z7790,(R Z193 u72 72)⟩,⟨Z1157,(R (R Z4894 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1933 101),(R (R Z6102 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u54 Z2764 54),Z6937,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z618,Z3753,Z618,Z618⟩,⟨(R Z1358 u74 74),Z5146,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2188,Z6308,Z2188,Z2188⟩,⟨(R u121 Z2941 121),Z7080,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z760,(R (R Z3999 u8 8) u72 72),Z760,Z760⟩,⟨Z1519,(R Z5481 u22 22),Z1519,Z1519⟩,⟨Z2377,Z6609,Z2377,Z2377⟩,⟨Z3197,(R (R Z7237 u10 10) u74 74),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,Z7482,(R u65 Z25 65)⟩,⟨Z985,(R (R (R Z4806 u8 8) u22 22) u72 72),Z985,Z985⟩,⟨(R u98 Z1752 98),Z5998,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2565 u34 34) u52 52),Z6850,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨Z300,Z3591,Z300,Z300⟩,⟨Z1194,(R Z4959 u22 22),Z1194,Z1194⟩,⟨Z1983,Z6149,Z1983,Z1983⟩,⟨Z2840,Z6976,Z2840,Z2840⟩⟩,⟨⟨Z665,Z3814,Z665,Z665⟩,⟨(R u91 Z1389 91),Z5340,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2235 44),Z6358,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),Z7126,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z781,Z4183,Z781,Z781⟩,⟨Z1546,(R Z5709 u36 36),Z1546,Z1546⟩,⟨Z2404,(R (R Z6714 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3246,(R (R Z7278 u10 10) u74 74),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z7545,Z88⟩,⟨(R u116 Z1025 116),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1800,(R (R Z6036 u10 10) u74 74),Z1800,Z1800⟩,⟨(R u116 Z2627 116),Z6886,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,Z5005,Z1234,Z1234⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6179 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u54 Z2863 54),Z7022,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R Z694 u10 10),Z3837,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1421 91),(R Z5379 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2299,Z6462,Z2299,Z2299⟩,⟨(R Z3074 u52 52),(R (R Z7174 u10 10) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z816,(R Z4562 u36 36),Z816,Z816⟩,⟨(R u27 Z1572 27),(R Z5761 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,Z6736,Z2435,Z2435⟩,⟨Z3270,Z7318,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7680,(R u65 Z130 65)⟩,⟨Z1133,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1878 37),Z6067,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2687 116),(R (R Z6909 u10 10) u74 74),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3696,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5051,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),(R (R Z6226 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2903 116),(R (R Z7052 u10 10) u74 74),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z723 u74 74),Z3876,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1477,(R (R Z5444 u22 22) u36 36),Z1477,Z1477⟩,⟨Z2345,Z6569,Z2345,Z2345⟩,⟨(R u121 Z3144 121),(R (R Z7200 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4747 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1621,Z5847,Z1621,Z1621⟩,⟨Z2451,(R (R Z6759 u10 10) u74 74),Z2451,Z2451⟩,⟨Z3292,Z7386,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3314,Z7455,(R u1 Z9 1)⟩,⟨Z933,(R (R (R Z4784 u8 8) u22 22) u72 72),Z933,Z933⟩,⟨Z1653,Z5966,Z1653,Z1653⟩,⟨(R Z2487 u108 108),Z6801,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z247,Z3551,Z7807,Z247⟩,⟨(R u21 Z1162 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1940 101),Z6116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z6944,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z628,Z3763,Z628,Z628⟩,⟨(R u27 Z1372 27),Z5309,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2214,Z6319,Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7086,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z766,(R (R (R Z4010 u8 8) u36 36) u72 72),Z766,Z766⟩,⟨Z1528,(R Z5504 u22 22),Z1528,Z1528⟩,⟨Z2383,Z6622,Z2383,Z2383⟩,⟨(R Z3206 u118 118),(R (R Z7243 u10 10) u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z7506,(R u65 Z31 65)⟩,⟨Z1001,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1001,Z1001⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6007,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6857,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3598,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),(R Z4965 u22 22),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1988 101),Z6165,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2850,Z6983,Z2850,Z2850⟩⟩,⟨⟨Z670,Z3820,Z670,Z670⟩,⟨(R u91 Z1393 91),Z5350,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6370,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7143,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,Z4242,Z789,Z789⟩,⟨Z1551,(R Z5716 u36 36),Z1551,Z1551⟩,⟨Z2412,Z6719,Z2412,Z2412⟩,⟨Z3257,(R (R Z7286 u10 10) u74 74),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3447,Z7559,(R u1 Z92 1)⟩,⟨Z1029,(R (R Z4838 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1815 u97 97),Z6042,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2646,Z6892,Z2646,Z2646⟩⟩,⟨⟨(R u27 Z515 27),Z3661,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1242,(R Z5018 u36 36),Z1242,Z1242⟩,⟨Z2042,(R (R Z6190 u10 10) u74 74),Z2042,Z2042⟩,⟨(R u54 Z2873 54),Z7030,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨Z705,Z3854,Z705,Z705⟩,⟨(R u91 Z1425 91),Z5401,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),Z6472,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),(R (R Z7180 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4731,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5770 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z6742,Z2439,Z2439⟩,⟨Z3274,Z7347,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3510,Z7703,(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u101 Z1889 101),Z6080,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2691 116),(R (R Z6916 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u44 Z574 44),Z3729,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u121 Z2109 121),Z6250,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2926 57),Z7059,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z728,Z3882,Z728,Z728⟩,⟨Z1496,(R Z5460 u22 22),Z1496,Z1496⟩,⟨(R Z2354 u38 38),Z6577,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u54 Z3166 54),(R (R Z7206 u10 10) u74 74),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z897,(R (R Z4755 u8 8) u72 72),Z897,Z897⟩,⟨Z1627,Z5851,Z1627,Z1627⟩,⟨Z2455,Z6767,Z2455,Z2455⟩,⟨Z3297,Z7399,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,Z7462,(R u1 Z16 1)⟩,⟨(R u27 Z945 27),(R (R Z4792 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1657,Z5974,Z1657,Z1657⟩,⟨(R u121 Z2519 121),Z6823,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3568,Z7835,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1168,(R Z4927 u36 36),Z1168,Z1168⟩,⟨(R u37 Z1961 37),Z6134,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u53 53),Z6950,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R Z639 u5 5),Z3780,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1380 91),(R Z5316 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2221 u108 108),Z6341,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),Z7093,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z772,(R (R Z4034 u8 8) u72 72),Z772,Z772⟩,⟨Z1534,Z5519,Z1534,Z1534⟩,⟨Z2389,Z6665,Z2389,Z2389⟩,⟨Z3211,(R (R Z7259 u10 10) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,Z7531,(R u1 Z38 1)⟩,⟨(R Z1012 u52 52),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6022,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2606,Z6869,Z2606,Z2606⟩⟩,⟨⟨(R Z347 u72 72),Z3613,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1208,(R Z4981 u36 36),Z1208,Z1208⟩,⟨(R u101 Z1998 101),(R (R Z6170 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,Z7003,Z2854,Z2854⟩⟩,⟨⟨Z675,Z3825,Z675,Z675⟩,⟨(R u27 Z1397 27),Z5360,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,Z6379,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7150,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4271,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z5736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2421,Z6725,Z2421,Z2421⟩,⟨Z3262,Z7299,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7654,(R u65 Z115 65)⟩,⟨(R u116 Z1033 116),(R (R Z4844 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u98 Z1848 98),Z6046,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2677 116),Z6899,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3668,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u72 72),Z5022,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2059 u72 72),(R (R Z6201 u10 10) u74 74),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R Z2884 u52 52),(R (R Z7039 u10 10) u74 74),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z712,Z3861,Z712,Z712⟩,⟨(R u91 Z1430 91),Z5417,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z6485,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R (R Z7187 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5783 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R (R Z6748 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3279,Z7365,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3521,Z7770,(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,(R (R Z4879 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z6084,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2695 116),Z6921,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z596,Z3742,Z596,Z596⟩,⟨(R Z1331 u10 10),(R Z5090 u22 22),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2129 44),Z6264,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2932 121),Z7067,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z751,Z3891,Z751,Z751⟩,⟨Z1503,(R (R Z5465 u22 22) u36 36),Z1503,Z1503⟩,⟨Z2366,Z6584,Z2366,Z2366⟩,⟨Z3174,(R (R Z7213 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4760 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1634,Z5872,Z1634,Z1634⟩,⟨Z2469,Z6777,Z2469,Z2469⟩,⟨Z3301,Z7406,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,Z7474,(R u65 Z20 65)⟩,⟨(R u91 Z973 91),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5984,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2537 u97 97),Z6833,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z295 u72 72),Z3575,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1182,(R Z4953 u22 22),Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z6138,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2833,Z6957,Z2833,Z2833⟩⟩,⟨⟨Z645,Z3792,Z645,Z645⟩,⟨(R u91 Z1384 91),Z5327,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2227 44),Z6348,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2956 57),Z7112,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z776,(R (R Z4046 u8 8) u72 72),Z776,Z776⟩,⟨Z1541,(R Z5544 u36 36),Z1541,Z1541⟩,⟨Z2398,Z6670,Z2398,Z2398⟩,⟨Z3236,(R (R Z7266 u10 10) u74 74),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3384,Z7538,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1018,(R (R Z4824 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1787 u36 36),Z6032,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2619 u52 52),Z6877,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z352,Z3619,Z352,Z352⟩,⟨(R (R Z1224 u8 8) u22 22),Z4997,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2011,(R (R Z6175 u10 10) u74 74),Z2011,Z2011⟩,⟨Z2858,Z7010,Z2858,Z2858⟩⟩,⟨⟨Z685,Z3830,Z685,Z685⟩,⟨(R u27 Z1401 27),Z5370,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),Z6394,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7162,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z806,(R Z4383 u36 36),Z806,Z806⟩,⟨(R u27 Z1565 27),Z5748,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R (R Z6731 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3266,Z7308,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3471,Z7662,(R u65 Z125 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6055,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2683 116),(R (R Z6903 u10 10) u74 74),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3690,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5037,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2063 u72 72),(R (R Z6209 u10 10) u74 74),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2893,(R (R Z7045 u10 10) u74 74),Z2893,Z2893⟩⟩,⟨⟨(R Z719 u74 74),Z3868,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u21 Z1461 21),(R (R Z5433 u22 22) u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2332,Z6498,Z2332,Z2332⟩,⟨(R u121 Z3137 121),(R (R Z7193 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4740 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1608,Z5820,Z1608,Z1608⟩,⟨(R u44 Z2447 44),(R (R Z6753 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3283,Z7372,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3536,Z7782,(R Z189 u72 72)⟩,⟨(R u21 Z1152 21),(R (R Z4885 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1902 101),Z6096,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2699 116),Z6927,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3747,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),(R Z5100 u22 22),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2170,Z6288,Z2170,Z2170⟩,⟨(R u121 Z2936 121),Z7073,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z755,(R (R Z3982 u8 8) u72 72),Z755,Z755⟩,⟨Z1510,(R (R Z5470 u22 22) u36 36),Z1510,Z1510⟩,⟨Z2371,Z6600,Z2371,Z2371⟩,⟨Z3187,(R (R Z7230 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨Z920,(R (R Z4766 u8 8) u72 72),Z920,Z920⟩,⟨Z1643,Z5954,Z1643,Z1643⟩,⟨Z2476,Z6784,Z2476,Z2476⟩,⟨Z3306,Z7428,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3311,Z7442,(R u1 Z5 1)⟩,⟨Z930,(R (R Z4776 u8 8) u72 72),Z930,Z930⟩,⟨Z1650,(R (R Z5962 u10 10) u74 74),Z1650,Z1650⟩,⟨(R Z2484 u108 108),Z6794,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3546,Z7796,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1158,(R (R Z4896 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1935 101),(R (R Z6104 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z6938,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨Z621,Z3754,Z621,Z621⟩,⟨(R u27 Z1363 27),Z5161,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2196,Z6314,Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z7081,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z761,(R (R Z4002 u8 8) u72 72),Z761,Z761⟩,⟨(R Z1521 u22 22),(R Z5488 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2379,Z6610,Z2379,Z2379⟩,⟨Z3200,(R (R Z7239 u10 10) u74 74),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,Z7488,(R u65 Z26 65)⟩,⟨Z989,(R (R (R Z4809 u8 8) u22 22) u72 72),Z989,Z989⟩,⟨(R u98 Z1755 98),Z6000,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6851,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨Z317,Z3593,Z317,Z317⟩,⟨(R Z1195 u85 85),(R Z4962 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1985 101),Z6151,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2841,Z6977,Z2841,Z2841⟩⟩,⟨⟨Z666,Z3816,Z666,Z666⟩,⟨(R u91 Z1390 91),Z5341,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2236 44),Z6366,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),Z7137,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z783,Z4199,Z783,Z783⟩,⟨Z1547,(R Z5710 u36 36),Z1547,Z1547⟩,⟨Z2406,Z6715,Z2406,Z2406⟩,⟨Z3247,(R (R Z7281 u10 10) u74 74),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3441,Z7552,(R u1 Z89 1)⟩,⟨Z1026,(R (R Z4831 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1812 u97 97),Z6038,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2630 116),Z6887,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3647,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1236,(R Z5013 u36 36),Z1236,Z1236⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6180 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2867,Z7025,Z2867,Z2867⟩⟩,⟨⟨Z699,Z3839,Z699,Z699⟩,⟨(R u91 Z1422 91),(R Z5380 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2304 101),Z6469,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u116 Z3089 116),(R (R Z7176 u10 10) u74 74),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z819,Z4634,Z819,Z819⟩,⟨(R u91 Z1580 91),(R Z5764 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2436 44),Z6737,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3271,Z7337,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z7697,Z139⟩,⟨Z1135,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1879 37),Z6068,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2688 116),(R (R Z6911 u10 10) u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3716,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5058 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),(R (R Z6227 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u116 Z2904 116),Z7054,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z724,Z3879,Z724,Z724⟩,⟨Z1483,(R Z5450 u22 22),Z1483,Z1483⟩,⟨(R Z2350 u38 38),Z6570,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),(R (R Z7201 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4749 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1622,Z5848,Z1622,Z1622⟩,⟨(R u44 Z2452 44),(R (R Z6762 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3293,Z7387,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3315,Z7456,(R u1 Z10 1)⟩,⟨Z934,(R (R Z4785 u8 8) u72 72),Z934,Z934⟩,⟨Z1654,Z5968,Z1654,Z1654⟩,⟨(R u57 Z2490 57),Z6804,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3563,Z7810,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1958,Z6122,Z1958,Z1958⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z6945,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨Z630,Z3775,Z630,Z630⟩,⟨(R u27 Z1377 27),(R Z5313 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2217 u108 108),Z6320,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨Z768,(R (R (R Z4011 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1529,(R Z5506 u22 22),Z1529,Z1529⟩,⟨Z2385,Z6624,Z2385,Z2385⟩,⟨(R Z3208 u118 118),(R (R Z7246 u10 10) u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3372,Z7507,(R (R u65 Z34 65) u97 97)⟩,⟨Z1003,(R (R Z4813 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6008,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z6858,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3599,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1199,Z4968,Z1199,Z1199⟩,⟨(R u101 Z1995 101),Z6166,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2851,Z6986,Z2851,Z2851⟩⟩,⟨⟨Z671,Z3821,Z671,Z671⟩,⟨Z1394,Z5351,Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z6371,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2981 121),Z7144,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z793,Z4246,Z793,Z793⟩,⟨Z1552,Z5730,Z1552,Z1552⟩,⟨Z2414,Z6720,Z2414,Z2414⟩,⟨Z3258,(R (R Z7292 u10 10) u74 74),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3449,Z7566,(R u1 Z99 1)⟩,⟨(R u116 Z1030 116),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1817 u97 97),Z6043,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2674 116),Z6893,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3663,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),(R Z5019 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2049,(R (R Z6192 u10 10) u74 74),Z2049,Z2049⟩,⟨(R u54 Z2874 54),Z7036,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨Z706,Z3858,Z706,Z706⟩,⟨(R u91 Z1426 91),Z5402,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),Z6473,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),(R (R Z7182 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z826,(R (R Z4733 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1590 91),(R Z5771 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2440 44),Z6743,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3275,Z7351,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3515,Z7704,(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1891 101),Z6081,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2692 116),Z6917,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z582,Z3737,Z582,Z582⟩,⟨Z1325,Z5085,Z1325,Z1325⟩,⟨(R Z2112 u97 97),Z6258,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2929 57),Z7060,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z733,Z3883,Z733,Z733⟩,⟨(R Z1498 u85 85),(R Z5461 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2355 u38 38),Z6578,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u54 Z3167 54),(R (R Z7207 u10 10) u74 74),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z898,(R (R Z4756 u8 8) u72 72),Z898,Z898⟩,⟨Z1628,Z5869,Z1628,Z1628⟩,⟨Z2463,Z6770,Z2463,Z2463⟩,⟨Z3298,Z7400,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,Z7463,(R u1 Z17 1)⟩,⟨(R u27 Z954 27),(R (R Z4797 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1658,Z5975,Z1658,Z1658⟩,⟨(R u121 Z2523 121),Z6824,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z290,Z3570,Z7836,Z290⟩,⟨Z1173,Z4930,Z1173,Z1173⟩,⟨(R u37 Z1962 37),Z6135,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2828 u53 53),Z6951,(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨(R Z640 u5 5),Z3786,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z5317 u22 22) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z6343,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7094,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z773,(R (R Z4035 u8 8) u72 72),Z773,Z773⟩,⟨Z1535,Z5530,Z1535,Z1535⟩,⟨Z2392,Z6666,Z2392,Z2392⟩,⟨Z3219,(R (R Z7260 u10 10) u74 74),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,Z7533,(R u1 Z41 1)⟩,⟨(R Z1014 u52 52),(R (R Z4819 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨(R Z2615 u52 52),Z6872,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3614,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1210,Z4984,Z1210,Z1210⟩,⟨(R u101 Z1999 101),(R (R Z6172 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2855,Z7004,Z2855,Z2855⟩⟩,⟨⟨Z679,Z3826,Z679,Z679⟩,⟨(R u27 Z1398 27),Z5361,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),Z6380,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7151,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4303,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z5737,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z6726,Z2427,Z2427⟩,⟨Z3263,Z7301,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7655,(R u65 Z116 65)⟩,⟨(R u116 Z1034 116),(R (R Z4845 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1850 116),Z6048,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2678 116),Z6900,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3670,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u72 72),Z5026,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2060 u72 72),(R (R Z6202 u10 10) u74 74),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u116 Z2890 116),(R (R Z7041 u10 10) u74 74),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z713,Z3862,Z713,Z713⟩,⟨Z1446,(R (R Z5421 u22 22) u36 36),Z1446,Z1446⟩,⟨(R u101 Z2322 101),Z6486,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3124 57),(R (R Z7188 u10 10) u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z830,(R (R Z4737 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1597 91),Z5789,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2444,(R (R Z6749 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3280,Z7368,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z175,Z3522,Z7771,Z175⟩,⟨(R u21 Z1149 21),(R (R Z4881 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1896 101),Z6093,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2696 116),Z6923,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z608,Z3743,Z608,Z608⟩,⟨Z1344,(R Z5091 u22 22),Z1344,Z1344⟩,⟨(R u98 Z2148 98),Z6270,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2933 121),Z7068,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z752,(R (R Z3974 u8 8) u72 72),Z752,Z752⟩,⟨Z1504,(R (R Z5466 u22 22) u36 36),Z1504,Z1504⟩,⟨Z2367,Z6594,Z2367,Z2367⟩,⟨(R u54 Z3175 54),(R (R Z7214 u10 10) u74 74),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z910,(R (R Z4761 u8 8) u72 72),Z910,Z910⟩,⟨Z1640,Z5879,Z1640,Z1640⟩,⟨Z2470,Z6778,Z2470,Z2470⟩,⟨Z3302,Z7409,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z7477,(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1749 98),Z5986,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2541,Z6837,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u72 72),Z3577,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1183,(R Z4955 u22 22),Z1183,Z1183⟩,⟨(R u37 Z1972 37),Z6139,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,Z6958,Z2834,Z2834⟩⟩,⟨⟨Z647,Z3810,Z647,Z647⟩,⟨(R u91 Z1385 91),Z5328,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2229 44),Z6353,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),Z7113,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z777,Z4114,Z777,Z777⟩,⟨Z1542,Z5568,Z1542,Z1542⟩,⟨Z2401,Z6682,Z2401,Z2401⟩,⟨Z3239,(R (R Z7267 u10 10) u74 74),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7540,(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),(R (R Z4825 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1788 u36 36),(R (R Z6033 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2621 116),Z6883,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z406,Z3620,Z406,Z406⟩,⟨(R (R Z1225 u8 8) u22 22),Z4998,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2019,(R (R Z6176 u10 10) u74 74),Z2019,Z2019⟩,⟨Z2859,Z7011,Z2859,Z2859⟩⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,⟨(R u27 Z1402 27),Z5371,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2287 37),Z6398,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7165,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z807,(R Z4515 u36 36),Z807,Z807⟩,⟨(R u27 Z1566 27),Z5749,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,Z6732,Z2432,Z2432⟩,⟨Z3267,Z7311,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,Z7665,(R u65 Z126 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R Z4855 u8 8) u72 72),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u98 Z1857 98),Z6056,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2684 116),(R (R Z6905 u10 10) u74 74),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3691,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5038,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),(R (R Z6210 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2894,(R (R Z7047 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨(R Z720 u74 74),Z3873,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u21 Z1467 21),(R Z5436 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2333,Z6510,Z2333,Z2333⟩,⟨(R u121 Z3138 121),(R (R Z7194 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1614,Z5822,Z1614,Z1614⟩,⟨(R u44 Z2448 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3284,Z7375,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3539,Z7785,(R Z190 u72 72)⟩,⟨Z1154,(R (R Z4886 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1903 101),Z6097,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2738 101),Z6932,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3749,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1355,Z5140,Z1355,Z1355⟩,⟨(R u44 Z2172 44),Z6290,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),Z7074,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z757,(R (R Z3983 u8 8) u72 72),Z757,Z757⟩,⟨Z1512,(R (R Z5472 u22 22) u36 36),Z1512,Z1512⟩,⟨Z2374,Z6605,Z2374,Z2374⟩,⟨Z3188,(R (R Z7232 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨Z921,(R (R Z4770 u8 8) u72 72),Z921,Z921⟩,⟨Z1646,Z5955,Z1646,Z1646⟩,⟨Z2477,Z6785,Z2477,Z2477⟩,⟨Z3307,Z7429,Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3312,Z7443,(R u1 Z6 1)⟩,⟨Z931,(R (R Z4777 u8 8) u72 72),Z931,Z931⟩,⟨Z1651,(R (R Z5963 u10 10) u74 74),Z1651,Z1651⟩,⟨Z2485,Z6798,Z2485,Z2485⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3547,Z7803,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1160 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6106,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z6940,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,⟨(R u27 Z1364 27),Z5174,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2207,Z6317,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z7083,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z764,(R (R Z4006 u8 8) u72 72),Z764,Z764⟩,⟨(R Z1524 u22 22),(R Z5491 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2380,Z6611,Z2380,Z2380⟩,⟨Z3203,(R (R Z7240 u10 10) u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7503,(R u65 Z28 65)⟩,⟨Z992,(R (R (R Z4810 u8 8) u22 22) u72 72),Z992,Z992⟩,⟨(R u98 Z1757 98),Z6005,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u116 Z2571 116),Z6854,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3595,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),(R Z4963 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1986 101),Z6152,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2845,Z6980,Z2845,Z2845⟩⟩,⟨⟨Z668,Z3817,Z668,Z668⟩,⟨(R u91 Z1391 91),Z5345,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2239 44),Z6368,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7139,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z784,Z4210,Z784,Z784⟩,⟨Z1548,(R Z5714 u36 36),Z1548,Z1548⟩,⟨Z2407,Z6716,Z2407,Z2407⟩,⟨Z3251,(R (R Z7282 u10 10) u74 74),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3443,Z7555,(R u1 Z90 1)⟩,⟨Z1027,(R (R Z4834 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1813 u97 97),Z6040,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2632,Z6889,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3649,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,(R Z5014 u36 36),Z1238,Z1238⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z6186 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2868,Z7026,Z2868,Z2868⟩⟩,⟨⟨Z700,Z3840,Z700,Z700⟩,⟨(R u91 Z1423 91),(R Z5381 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),Z6470,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 Z3096 116),(R (R Z7177 u10 10) u74 74),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z822,Z4659,Z822,Z822⟩,⟨(R u91 Z1584 91),(R Z5765 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z6739,Z2437,Z2437⟩,⟨Z3272,Z7338,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z7699,Z141⟩,⟨Z1138,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1882 37),Z6070,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u116 Z2689 116),(R (R Z6912 u10 10) u74 74),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z565,Z3726,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5075,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),(R (R Z6230 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2905,Z7056,Z2905,Z2905⟩⟩,⟨⟨Z725,Z3880,Z725,Z725⟩,⟨(R Z1494 u85 85),(R Z5452 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2351 u38 38),Z6571,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7203 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z883,(R (R Z4750 u8 8) u72 72),Z883,Z883⟩,⟨Z1625,Z5849,Z1625,Z1625⟩,⟨(R u44 Z2453 44),(R (R Z6763 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3294,Z7390,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3316,Z7459,(R u1 Z11 1)⟩,⟨Z935,(R (R Z4787 u8 8) u72 72),Z935,Z935⟩,⟨Z1655,Z5970,Z1655,Z1655⟩,⟨(R u57 Z2497 57),Z6820,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3564,Z7811,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1164 21),(R Z4906 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1959 37),Z6124,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,Z6947,Z2806,Z2806⟩⟩,⟨⟨Z631,Z3776,Z631,Z631⟩,⟨(R u91 Z1378 91),(R Z5314 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2219 u108 108),Z6330,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7089,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z770,(R (R Z4018 u8 8) u72 72),Z770,Z770⟩,⟨Z1530,(R Z5507 u22 22),Z1530,Z1530⟩,⟨Z2386,Z6626,Z2386,Z2386⟩,⟨(R Z3209 u118 118),(R (R Z7247 u10 10) u74 74),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z7510,Z35⟩,⟨Z1006,(R (R Z4814 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6010,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u98 Z2587 98),Z6861,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R Z326 u5 5),Z3602,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z4972,Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z6167,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2852,Z6990,Z2852,Z2852⟩⟩,⟨⟨Z673,Z3823,Z673,Z673⟩,⟨(R u27 Z1395 27),Z5352,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6377,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7146,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z796,Z4250,Z796,Z796⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨Z2415,Z6722,Z2415,Z2415⟩,⟨Z3259,Z7296,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z7634,(R u1 Z100 1)⟩,⟨(R u116 Z1031 116),(R (R Z4842 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1845 98),Z6044,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2675 116),Z6895,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3665,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1249,(R Z5020 u36 36),Z1249,Z1249⟩,⟨Z2054,(R (R Z6198 u10 10) u74 74),Z2054,Z2054⟩,⟨(R u54 Z2875 54),(R (R Z7037 u10 10) u74 74),(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z707,Z3859,Z707,Z707⟩,⟨(R u91 Z1427 91),Z5415,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),Z6475,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R Z7183 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4734 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),(R Z5772 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2441 44),Z6746,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3277,Z7362,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3517,Z7721,(R Z165 u36 36)⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1892 101),Z6082,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2693 116),Z6918,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u44 Z583 44),Z3739,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1329,Z5086,Z1329,Z1329⟩,⟨Z2117,Z6262,Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z7062,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z739,Z3884,Z739,Z739⟩,⟨Z1500,(R Z5462 u22 22),Z1500,Z1500⟩,⟨Z2356,Z6579,Z2356,Z2356⟩,⟨(R u54 Z3172 54),(R (R Z7209 u10 10) u74 74),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4757 u8 8) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1629,Z5870,Z1629,Z1629⟩,⟨Z2464,Z6771,Z2464,Z2464⟩,⟨Z3299,Z7402,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3326,Z7466,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z967 91),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5976,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2529 121),Z6827,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z293,Z3572,Z7842,Z293⟩,⟨Z1180,Z4940,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z6136,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2829 u53 53),Z6953,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R Z642 u5 5),Z3787,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1382 91),(R Z5320 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2224 44),Z6345,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),Z7109,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z774,(R (R Z4038 u8 8) u72 72),Z774,Z774⟩,⟨Z1536,Z5540,Z1536,Z1536⟩,⟨Z2394,Z6667,Z2394,Z2394⟩,⟨Z3233,(R (R Z7263 u10 10) u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,Z7534,(R u65 Z62 65)⟩,⟨(R Z1015 u52 52),(R (R Z4822 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨(R Z2616 u52 52),Z6873,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3615,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1219,(R Z4992 u36 36),Z1219,Z1219⟩,⟨(R u101 Z2000 101),(R (R Z6173 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2856,Z7007,Z2856,Z2856⟩⟩,⟨⟨Z680,Z3828,Z680,Z680⟩,⟨(R u27 Z1399 27),Z5362,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2281 37),Z6382,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7158,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4307,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1560 27),Z5745,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,Z6729,Z2429,Z2429⟩,⟨Z3264,Z7305,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3469,Z7658,(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),(R (R Z4847 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1851,Z6053,Z1851,Z1851⟩,⟨(R u116 Z2680 116),(R (R Z6901 u10 10) u74 74),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3683,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),Z5029,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2061 u72 72),(R (R Z6203 u10 10) u74 74),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u116 Z2891 116),(R (R Z7042 u10 10) u74 74),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z717,Z3864,Z717,Z717⟩,⟨Z1447,(R Z5431 u22 22),Z1447,Z1447⟩,⟨Z2325,Z6487,Z2325,Z2325⟩,⟨(R u121 Z3132 121),(R (R Z7190 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4738 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1598 91),Z5793,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2445,(R (R Z6750 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3281,Z7369,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z181,Z3524,Z7774,Z181⟩,⟨(R u21 Z1150 21),(R (R Z4882 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1897 101),Z6094,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u116 Z2697 116),Z6924,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z612 u74 74),Z3745,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1348,(R Z5095 u22 22),Z1348,Z1348⟩,⟨(R u98 Z2160 98),Z6274,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2934 121),Z7070,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z753,(R (R Z3978 u8 8) u72 72),Z753,Z753⟩,⟨Z1506,(R (R Z5467 u22 22) u36 36),Z1506,Z1506⟩,⟨Z2368,Z6598,Z2368,Z2368⟩,⟨(R u54 Z3178 54),(R (R Z7227 u10 10) u74 74),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z914,(R (R Z4764 u8 8) u72 72),Z914,Z914⟩,⟨Z1641,Z5919,Z1641,Z1641⟩,⟨Z2471,Z6781,Z2471,Z2471⟩,⟨Z3304,Z7425,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z7478,(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1750 98),Z5994,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u54 Z2548 54),Z6838,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R Z297 u72 72),Z3579,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1184,(R (R Z4956 u22 22) u36 36),Z1184,Z1184⟩,⟨(R u37 Z1973 37),Z6140,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2836,Z6973,Z2836,Z2836⟩⟩,⟨⟨Z648,Z3811,Z648,Z648⟩,⟨(R u91 Z1387 91),Z5329,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2230 44),Z6355,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),Z7116,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,⟨Z1543,Z5569,Z1543,Z1543⟩,⟨Z2402,Z6710,Z2402,Z2402⟩,⟨Z3240,(R (R Z7270 u10 10) u74 74),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3386,Z7541,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1021,(R (R Z4826 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1789 u36 36),(R (R Z6034 u10 10) u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2623 116),(R (R Z6884 u10 10) u74 74),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3642,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4999,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6177 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u54 Z2861 54),Z7014,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨Z687,Z3833,Z687,Z687⟩,⟨(R u27 Z1403 27),Z5372,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6458,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7166,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z810,Z4526,Z810,Z810⟩,⟨(R u27 Z1570 27),Z5750,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,Z6733,Z2433,Z2433⟩,⟨Z3268,Z7312,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,Z7673,(R u65 Z127 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R Z4857 u8 8) u72 72),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6065,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2685 116),(R (R Z6906 u10 10) u74 74),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3692,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5039,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2083 57),(R (R Z6214 u10 10) u74 74),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2895,(R (R Z7048 u10 10) u74 74),Z2895,Z2895⟩⟩,⟨⟨Z721,Z3874,Z721,Z721⟩,⟨Z1470,(R Z5441 u22 22),Z1470,Z1470⟩,⟨Z2339,Z6512,Z2339,Z2339⟩,⟨(R u121 Z3142 121),(R (R Z7196 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4743 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1618,Z5834,Z1618,Z1618⟩,⟨Z2449,(R (R Z6756 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3285,Z7376,Z3285,Z3285⟩⟩⟩,⟨⟨⟨Z191,Z3540,Z7786,Z191⟩,⟨Z1155,(R (R Z4887 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6098,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u101 Z2740 101),Z6934,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3750,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1356 u74 74),Z5143,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2175 44),Z6301,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),Z7076,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,(R (R (R Z3990 u8 8) u22 22) u72 72),Z758,Z758⟩,⟨Z1513,(R Z5474 u22 22),Z1513,Z1513⟩,⟨Z2375,Z6606,Z2375,Z2375⟩,⟨Z3194,(R (R Z7233 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z922,(R (R Z4772 u8 8) u72 72),Z922,Z922⟩,⟨Z1647,Z5956,Z1647,Z1647⟩,⟨Z2481,Z6787,Z2481,Z2481⟩,⟨Z3308,Z7432,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3313,Z7453,(R u1 Z7 1)⟩,⟨Z932,(R (R Z4783 u8 8) u72 72),Z932,Z932⟩,⟨Z1652,(R (R Z5964 u10 10) u74 74),Z1652,Z1652⟩,⟨(R Z2486 u108 108),Z6800,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3550,Z7806,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1161 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6110,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z6941,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z624,Z3757,Z624,Z624⟩,⟨(R u27 Z1371 27),Z5206,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2209,Z6318,Z2209,Z2209⟩,⟨(R u121 Z2944 121),Z7084,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z765,(R (R Z4007 u8 8) u72 72),Z765,Z765⟩,⟨(R Z1526 u22 22),(R Z5492 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2382,Z6612,Z2382,Z2382⟩,⟨(R Z3205 u118 118),(R (R Z7242 u10 10) u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7504,(R u65 Z29 65)⟩,⟨Z995,(R (R (R Z4811 u8 8) u22 22) u72 72),Z995,Z995⟩,⟨(R u98 Z1758 98),Z6006,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u98 Z2577 98),Z6855,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3596,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),(R Z4964 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1987 101),Z6162,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2847,Z6981,Z2847,Z2847⟩⟩,⟨⟨Z669,Z3818,Z669,Z669⟩,⟨(R u91 Z1392 91),Z5349,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2242 44),Z6369,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),Z7140,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z787,Z4226,Z787,Z787⟩,⟨Z1549,(R Z5715 u36 36),Z1549,Z1549⟩,⟨Z2411,Z6717,Z2411,Z2411⟩,⟨Z3252,(R (R Z7285 u10 10) u74 74),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3446,Z7556,(R u1 Z91 1)⟩,⟨(R u116 Z1028 116),(R (R Z4836 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1814 u97 97),Z6041,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2639,Z6890,Z2639,Z2639⟩⟩,⟨⟨(R Z455 u74 74),Z3651,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1240,(R Z5017 u36 36),Z1240,Z1240⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6188 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2869,Z7029,Z2869,Z2869⟩⟩,⟨⟨Z701,Z3841,Z701,Z701⟩,⟨(R u91 Z1424 91),Z5400,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2310 101),Z6471,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),(R (R Z7179 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z824 u72 72),Z4666,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),(R Z5767 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z6740,Z2438,Z2438⟩,⟨Z3273,Z7341,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3508,Z7700,(R Z162 u8 8)⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6078,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u116 Z2690 116),(R (R Z6915 u10 10) u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z570,Z3727,Z570,Z570⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5076,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z6238,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2909 u118 118),Z7057,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z726,Z3881,Z726,Z726⟩,⟨(R Z1495 u85 85),(R (R Z5454 u22 22) u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2353 u38 38),Z6572,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,(R (R Z7204 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z887,(R (R (R Z4753 u8 8) u22 22) u72 72),Z887,Z887⟩,⟨Z1626,Z5850,Z1626,Z1626⟩,⟨(R u44 Z2454 44),Z6764,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3295,Z7391,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z7460,(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1656,Z5973,Z1656,Z1656⟩,⟨(R u121 Z2516 121),Z6821,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3566,Z7817,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1167,Z4926,Z1167,Z1167⟩,⟨(R u37 Z1960 37),Z6128,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2813,Z6948,Z2813,Z2813⟩⟩,⟨⟨Z637,Z3778,Z637,Z637⟩,⟨(R u91 Z1379 91),(R Z5315 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2220 u108 108),Z6332,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z7090,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z771,(R (R Z4022 u8 8) u72 72),Z771,Z771⟩,⟨Z1531,(R Z5508 u22 22),Z1531,Z1531⟩,⟨Z2388,Z6654,Z2388,Z2388⟩,⟨(R Z3210 u118 118),(R (R Z7257 u10 10) u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z7513,(R u1 Z36 1)⟩,⟨(R Z1011 u52 52),(R (R Z4815 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6012,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2594,Z6862,Z2594,Z2594⟩⟩,⟨⟨Z343,Z3603,Z343,Z343⟩,⟨Z1206,Z4979,Z1206,Z1206⟩,⟨(R u101 Z1997 101),(R (R Z6169 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2853,Z7001,Z2853,Z2853⟩⟩,⟨⟨Z674,Z3824,Z674,Z674⟩,⟨(R u27 Z1396 27),Z5356,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6378,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7147,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4267,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z5735,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,Z6723,Z2418,Z2418⟩,⟨Z3260,Z7298,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,Z7652,(R u1 Z101 1)⟩,⟨Z1032,(R (R Z4843 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6045,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2676 116),Z6896,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3666,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1250 u72 72),Z5021,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2058,(R (R Z6200 u10 10) u74 74),Z2058,Z2058⟩,⟨Z2879,(R (R Z7038 u10 10) u74 74),Z2879,Z2879⟩⟩,⟨⟨Z711,Z3860,Z711,Z711⟩,⟨(R u91 Z1428 91),Z5416,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),Z6476,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3117 57),(R (R Z7186 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4735 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5773 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2442 44),Z6747,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3278,Z7364,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3519,Z7732,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1147 u118 118),(R (R Z4876 u8 8) u72 72),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1893 101),Z6083,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2694 116),Z6920,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u44 Z585 44),Z3741,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1330 u10 10),(R Z5089 u22 22),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2118 44),Z6263,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2931 121),Z7063,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z747,Z3888,Z747,Z747⟩,⟨Z1501,(R Z5463 u22 22),Z1501,Z1501⟩,⟨Z2362,Z6582,Z2362,Z2362⟩,⟨(R u54 Z3173 54),(R (R Z7210 u10 10) u74 74),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4759 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1631,Z5871,Z1631,Z1631⟩,⟨Z2465,Z6774,Z2465,Z2465⟩,⟨Z3300,Z7405,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z7467,(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5982,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2532 121),Z6830,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3574,Z7848,(R Z294 u72 72)⟩,⟨Z1181,(R Z4942 u36 36),Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z6137,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2830 u53 53),Z6954,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨(R Z643 u5 5),Z3789,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),(R Z5326 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2226 44),Z6346,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),Z7110,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z775,(R (R Z4042 u8 8) u72 72),Z775,Z775⟩,⟨Z1540,(R Z5543 u36 36),Z1540,Z1540⟩,⟨Z2395,Z6668,Z2395,Z2395⟩,⟨Z3234,(R (R Z7264 u10 10) u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,Z7537,(R u65 Z64 65)⟩,⟨Z1016,(R (R Z4823 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1786 u36 36),Z6031,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2618 u52 52),Z6876,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3616,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1223 u22 22),Z4996,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2009,(R (R Z6174 u10 10) u74 74),Z2009,Z2009⟩,⟨Z2857,Z7008,Z2857,Z2857⟩⟩,⟨⟨Z681,Z3829,Z681,Z681⟩,⟨(R u27 Z1400 27),Z5366,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2284 37),Z6384,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7161,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4363 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1564 27),Z5747,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,Z6730,Z2430,Z2430⟩,⟨Z3265,Z7306,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3470,Z7661,(R u65 Z118 65)⟩,⟨Z1036,(R (R Z4848 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u116 Z1854 116),Z6054,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2682 116),(R (R Z6902 u10 10) u74 74),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3689,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,Z5033,Z1254,Z1254⟩,⟨(R Z2062 u72 72),(R (R Z6204 u10 10) u74 74),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u116 Z2892 116),(R (R Z7044 u10 10) u74 74),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z718 u74 74),Z3866,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u21 Z1455 21),(R Z5432 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2329,Z6497,Z2329,Z2329⟩,⟨(R u121 Z3136 121),(R (R Z7191 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4739 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,Z5799,Z1606,Z1606⟩,⟨(R u44 Z2446 44),(R (R Z6752 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3282,Z7371,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3525,Z7775,(R Z188 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z4883 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1901 101),Z6095,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2698 116),Z6926,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3746,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1351,(R Z5098 u22 22),Z1351,Z1351⟩,⟨(R (R Z2166 u74 74) u108 108),Z6286,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2935 121),Z7071,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z754,(R (R Z3979 u8 8) u72 72),Z754,Z754⟩,⟨Z1507,(R (R Z5469 u22 22) u36 36),Z1507,Z1507⟩,⟨Z2370,Z6599,Z2370,Z2370⟩,⟨Z3181,(R (R Z7229 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z916,(R (R Z4765 u8 8) u72 72),Z916,Z916⟩,⟨Z1642,Z5953,Z1642,Z1642⟩,⟨Z2475,Z6782,Z2475,Z2475⟩,⟨Z3305,Z7426,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7481,(R u65 Z24 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1751 98),Z5996,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u54 Z2559 54),Z6848,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨Z298,Z3589,Z298,Z298⟩,⟨Z1193,(R Z4957 u22 22),Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z6146,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2839,Z6974,Z2839,Z2839⟩⟩,⟨⟨Z650,Z3813,Z650,Z650⟩,⟨(R u91 Z1388 91),Z5338,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2233 44),Z6356,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),Z7119,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z780,Z4182,Z780,Z780⟩,⟨Z1544,Z5570,Z1544,Z1544⟩,⟨Z2403,Z6713,Z2403,Z2403⟩,⟨Z3245,(R (R Z7271 u10 10) u74 74),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3388,Z7544,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u116 Z1022 116),(R (R Z4827 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1791,(R (R Z6035 u10 10) u74 74),Z1791,Z1791⟩,⟨(R u116 Z2626 116),Z6885,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1231,Z5000,Z1231,Z1231⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6178 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u54 Z2862 54),Z7015,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z691,Z3835,Z691,Z691⟩,⟨(R u27 Z1404 27),(R Z5374 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),Z6460,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,(R (R Z7173 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z815,Z4546,Z815,Z815⟩,⟨(R u27 Z1571 27),Z5751,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,Z6734,Z2434,Z2434⟩,⟨Z3269,Z7315,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,Z7676,(R u65 Z129 65)⟩,⟨Z1132,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1132,Z1132⟩,⟨(R u116 Z1863 116),Z6066,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2686 116),(R (R Z6908 u10 10) u74 74),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3694,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5040,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),(R (R Z6225 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2902 116),(R (R Z7051 u10 10) u74 74),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z722 u74 74),Z3875,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1476,(R Z5443 u22 22),Z1476,Z1476⟩,⟨Z2341,Z6526,Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R (R Z7197 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4744 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1620,Z5845,Z1620,Z1620⟩,⟨Z2450,(R (R Z6758 u10 10) u74 74),Z2450,Z2450⟩,⟨Z3288,Z7383,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3543,Z7789,(R Z192 u72 72)⟩,⟨Z1156,(R (R Z4888 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6099,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R (R Z2748 u85 85) u118 118),Z6935,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3752,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),Z5144,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2179 44),Z6303,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),Z7077,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z759,(R (R Z3998 u8 8) u72 72),Z759,Z759⟩,⟨Z1516,(R Z5478 u22 22),Z1516,Z1516⟩,⟨Z2376,Z6607,Z2376,Z2376⟩,⟨Z3196,(R (R Z7236 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨Z926,(R (R Z4773 u8 8) u72 72),Z926,Z926⟩,⟨Z1648,Z5958,Z1648,Z1648⟩,⟨(R Z2482 u108 108),Z6791,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3309,Z7435,Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39698 ok39698)
