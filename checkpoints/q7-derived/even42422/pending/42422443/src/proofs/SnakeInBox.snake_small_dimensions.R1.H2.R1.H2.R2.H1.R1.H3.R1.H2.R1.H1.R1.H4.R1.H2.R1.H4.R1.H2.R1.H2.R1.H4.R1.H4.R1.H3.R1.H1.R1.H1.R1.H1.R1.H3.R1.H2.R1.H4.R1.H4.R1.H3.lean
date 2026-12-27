import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s23707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135023667417153620) (lf 57349) (lf 57349)) (node (lf 12953526425) (lf 103358119804942) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 8707908141265799938108) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)) (node (node (lf 10268893331) (lf 8265006121918684200988) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 7231862351899992031258) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8707863122861712195676) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 15235063971) (lf 9150548947436481200212) (lf 15235063971) (lf 15235063971)) (node (lf 1679557) (lf 1153024867290284064) (lf 1679557) (lf 1679557)) (lf 909417) (lf 3285391)) (node (node (lf 12752117926) (lf 135805524607018) (lf 12752117926) (lf 12752117926)) (node (lf 8120868889) (lf 8560280132286187012132) (lf 8120868889) (lf 8120868889)) (lf 141303956185273) (lf 1008913530189774888))) (node (node (node (lf 106663500726406) (lf 1144039662764933220) (lf 106663500726406) (lf 106663500726406)) (node (lf 35738222026805) (lf 5369053198) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 1071964470836330564) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 85232590957988797898440714) (lf 8265006123018195828766) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 8191237158922709663770) (lf 581699) (lf 581699)) (lf 128108474212521) (lf 3244349)) (node (node (lf 125906229502117) (lf 135805256138766) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714439) (lf 122052099571744) (lf 16040714439) (lf 16040714439)) (lf 2023669) (lf 3441021)) (node (node (lf 483379) (lf 1153024867290767420) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 107757508788266) (lf 16846151899) (lf 16846151899)) (lf 16846250171) (lf 878300895061114926))) (node (node (node (lf 1646745) (lf 8412471985918548705304) (lf 1646745) (lf 1646745)) (node (lf 106115557187757) (lf 990900775847247886) (lf 106115557187757) (lf 106115557187757)) (node (lf 125909316706469) (lf 990900775847329862) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 6241394717) (lf 6862999537914772619308) (lf 6241394717) (lf 6241394717)) (node (lf 127008023060679) (lf 8707863086577828479002) (lf 127008023060679) (lf 127008023060679)) (lf 16846282987) (lf 3293515)) (node (node (lf 10920940896786378440740) (lf 98417296834592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 761941) (lf 1153049056546455584) (lf 761941) (lf 761941)) (lf 8389599349) (lf 1026927927625547800)) (node (node (lf 466983) (lf 1112516664597741638) (lf 466983) (lf 466983)) (node (lf 139103053717661) (lf 140746078945322) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768221) (lf 1035935128759353396))) (node (node (node (lf 221203) (lf 9150593950447406153752) (lf 221203) (lf 221203)) (node (lf 9298023808194401697948) (lf 1071978764487606286) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003074085041038983332) (lf 9445795924111591833670) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277083)) (node (node (lf 999903581552459926) (lf 1026930677881012270) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 876611) (lf 108856349114400) (lf 876611) (lf 876611)) (lf 1135037413527748780) (lf 3342685)) (node (node (lf 59926403964965) (lf 135800692539428) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839052823) (lf 882795692287361060) (lf 5839052823) (lf 5839052823)) (lf 16443547829) (lf 1144021518205829148)) (node (node (lf 2023591) (lf 1062970470351863900) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 8191246184813662093372) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345000124) (lf 1135014321366990912)))) (node (node (node (node (lf 286727) (lf 1035945575126450262) (lf 286727) (lf 286727)) (node (lf 16711622809) (lf 120952453333006) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313249) (lf 9445795918614033694780) (lf 70925010313249) (lf 70925010313249)) (lf 70927023611969)) (node (node (lf 10671546515) (lf 1008916278163537948) (lf 10671546515) (lf 10671546515)) (node (lf 4362575905) (lf 84667764391962) (lf 4362575905) (lf 4362575905)) (node (lf 7047274537) (lf 8781713149551467921500) (lf 7047274537) (lf 7047274537)) (lf 3178801)) (node (node (lf 55528357437477) (lf 12012748814) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 1044942872669356064) (lf 1695823) (lf 1695823)) (lf 7315726417) (lf 3391859)) (node (node (lf 130854635823270) (lf 882808893070671932) (lf 130854635823270) (lf 130854635823270)) (node (lf 12691900407449786155032) (lf 8707908128071660404772) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1121531563521933496) (lf 1135014319756378152))) (node (node (node (lf 1105927) (lf 1135043458626453624) (lf 1105927) (lf 1105927)) (node (lf 33539064504349) (lf 999902477677985806) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139264581) (lf 8707854102468317904964) (lf 57731139264581) (lf 57731139264581)) (lf 141304224751841)) (node (node (lf 981871590655615122) (lf 900815594260381736) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1859779) (lf 891797393983979546) (lf 1859779) (lf 1859779)) (lf 1117020816129196200) (lf 3178821)) (node (node (lf 1026919682631049378) (lf 84665818152986) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5704933395) (lf 140746078945312) (lf 5704933395) (lf 5704933395)) (lf 2007219) (lf 3441023)) (node (node (lf 1532083) (lf 999906881429028932) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 1062957271447273514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727731888189) (lf 954870335063883822))) (node (node (node (lf 122891) (lf 7822203197156533583896) (lf 122891) (lf 122891)) (node (lf 106115557138605) (lf 1071965570347876366) (lf 106115557138605) (lf 106115557138605)) (node (lf 134705812644037) (lf 1071965570347958342) (lf 134705812644037) (lf 134705812644037)) (lf 3244303)) (node (node (lf 14832345243) (lf 7084387488397454164012) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 846766893925957664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315693613) (lf 3244369)) (node (node (lf 15637749925) (lf 12013142048) (lf 15637749925) (lf 15637749925)) (node (lf 7852433477) (lf 846766893926006820) (lf 7852433477) (lf 7852433477)) (lf 8389566565) (lf 1144021517937393688)) (node (node (lf 1515699) (lf 120958292295760) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 1062977062656868394) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067049149) (lf 878307492936286266))) (node (node (node (lf 945853788618670227) (lf 7084306414808068325404) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8523358271) (lf 1153051255569743886) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 1071977664975962192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211553)) (node (node (lf 53328528793629) (lf 8265006135112823734324) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679555) (lf 127550328487968) (lf 1679555) (lf 1679555)) (lf 8523735087) (lf 3277151)) (node (node (lf 7315365933) (lf 1112518861339328548) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553951382) (lf 8707745998485074772004) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974951) (lf 963877533244899358)) (node (node (lf 4362543157) (lf 1071984262045827123) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 990895278289190972) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087) (lf 123158724870211)))) (node (node (node (node (lf 548899) (lf 1026943873429831776) (lf 548899) (lf 548899)) (node (lf 94905178124558541550665770) (lf 130849265942542) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490653) (lf 8191246189211708604484) (lf 141302345490653) (lf 141302345490653)) (lf 8658067521)) (node (node (lf 1253401) (lf 6420241643651337650206) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268288241696) (lf 7231970438291049119770) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032745) (lf 8781695136252470034526) (lf 8121032745) (lf 8121032745)) (lf 3375413)) (node (node (lf 88255274378863047984037892) (lf 103366105989134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465167) (lf 108857020432416) (lf 5436465167) (lf 5436465167)) (lf 893009) (lf 3408249)) (node (node (lf 385065) (lf 103366106153020) (lf 385065) (lf 385065)) (node (lf 8255152219) (lf 9445804912619148918820) (lf 8255152219) (lf 8255152219)) (lf 8389615675) (lf 878304193461829676))) (node (node (node (lf 1368199) (lf 6420169582758764707864) (lf 1368199) (lf 1368199)) (node (lf 35738221977645) (lf 891820483057057806) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162274341) (lf 8707863109667572662340) (lf 59930162274341) (lf 59930162274341)) (lf 1157564759124410592)) (node (node (lf 1286173) (lf 1008916278968844328) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 999883785980477466) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742763) (lf 3293509)) (node (node (lf 11342766243) (lf 846775146571595802) (lf 11342766243) (lf 11342766243)) (node (lf 14698602707) (lf 1071977664975962144) (lf 14698602707) (lf 14698602707)) (lf 2056419) (lf 878296495538143256)) (node (node (lf 4094074917) (lf 1062957276212330564) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441861204) (lf 1044943972181000234) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727329235005) (lf 1144021519413788718))) (node (node (node (lf 13691617436) (lf 954873082366558232) (lf 13691617436) (lf 13691617436)) (node (lf 139101174472877) (lf 129749620490254) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079461) (lf 8707854103567829532742) (lf 134706081079461) (lf 134706081079461)) (lf 3178773)) (node (node (lf 18144022454287) (lf 1008916279237279788) (lf 18144022454287) (lf 18144022454287)) (node (lf 13490512069) (lf 990882084149297184) (lf 13490512069) (lf 13490512069)) (lf 139104127639725) (lf 3211609)) (node (node (lf 90068884532267570048622602) (lf 129754385448992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120960574963908) (lf 1044925280483098660) (lf 120960574963908) (lf 120960574963908)) (lf 16980582645) (lf 878307490923020316)) (node (node (lf 2023609) (lf 135804584968272) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 7305793462074738245692) (lf 53332690001951) (lf 53332690001951)) (lf 141304224653501) (lf 1144021520219095098))) (node (node (node (lf 5704687641) (lf 900815593455075356) (lf 5704687641) (lf 5704687641)) (node (lf 12953575611) (lf 882790193923620890) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 1071978764487606352) (lf 131407277777063) (lf 131407277777063)) (lf 3326241)) (node (node (lf 10625612834976808796184) (lf 1008916280579457088) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1794255) (lf 882808885621522464) (lf 1794255) (lf 1794255)) (lf 1144045712696983758) (lf 3375461)) (node (node (lf 15906349229) (lf 135802839924778) (lf 15906349229) (lf 15906349229)) (node (lf 6510272597) (lf 8560181053094384680996) (lf 6510272597) (lf 6510272597)) (lf 2023655) (lf 878296496611885096)) (node (node (lf 8120705081) (lf 84664543035406) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051153) (lf 1071960072789819452) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985951) (lf 136352865214584)))) (node (node (node (node (lf 1597575) (lf 1144037463741677664) (lf 1597575) (lf 1597575)) (node (lf 9224227824150620029082) (lf 90165322481678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17181712604) (lf 990899676335702084) (lf 17181712604) (lf 17181712604)) (lf 70926620958785)) (node (node (lf 32437539397651) (lf 6862972508620426952734) (lf 32437539397651) (lf 32437539397651)) (node (lf 140750441922748) (lf 9445579727140221845530) (lf 140750441922748) (lf 140750441922748)) (node (lf 136904835915977) (lf 9445804952201567518828) (lf 136904835915977) (lf 136904835915977)) (lf 3408183)) (node (node (lf 125906229436579) (lf 12013142030) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 1062958370958917664) (lf 7449862223) (lf 7449862223)) (lf 13577380159482921549904) (lf 3187075)) (node (node (lf 532525) (lf 1062952878165819452) (lf 532525) (lf 532525)) (node (lf 14832853203) (lf 999902477677985834) (lf 14832853203) (lf 14832853203)) (lf 16980599019) (lf 1026927928967725100))) (node (node (node (lf 1253511) (lf 7822122132363240767512) (lf 1253511) (lf 1253511)) (node (lf 68723570810925) (lf 1062957271447273486) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132963) (lf 9445777908613570691140) (lf 130307766132963) (lf 130307766132963)) (lf 1157563659344150720)) (node (node (lf 4093878299) (lf 6641611587432091074604) (lf 4093878299) (lf 4093878299)) (node (lf 1026937276964839618) (lf 1153006175592775706) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040960235) (lf 3342663)) (node (node (lf 15503515811) (lf 990890334647713818) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 1071978764487606304) (lf 1744981) (lf 1744981)) (lf 1859763) (lf 109964250251288)) (node (node (lf 9002857885867424759972) (lf 1112519962998456388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441811996) (lf 122052099571754) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658288700) (lf 954870335466537012))) (node (node (node (lf 9961593105864873598986) (lf 8265096191712208519192) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 139100905971869) (lf 1062970465587003406) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074085041039229092) (lf 8707908146763358076998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326229)) (node (node (lf 52229017165839) (lf 900825490267832366) (lf 52229017165839) (lf 52229017165839)) (node (lf 745551) (lf 1071946878649925664) (lf 745551) (lf 745551)) (lf 1135037413930598572) (lf 3195229)) (node (node (lf 3020251173) (lf 846775147242684452) (lf 3020251173) (lf 3020251173)) (node (lf 134155184283844) (lf 846766895268331556) (lf 134155184283844) (lf 134155184283844)) (lf 16980549861) (lf 1008913529384468508)) (node (node (lf 1564839) (lf 130849266335795) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 8707746011679214305340) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664395965) (lf 1008913531800387648))) (node (node (node (lf 10182981059645553180690) (lf 7822230220953321111580) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12819325103) (lf 1044919782924877850) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 1071986461069115472) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309861)) (node (node (lf 10625756967207516209176) (lf 1135024767264325718) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925339) (lf 999902477677985824) (lf 1925339) (lf 1925339)) (lf 1144045712428351662) (lf 3359079)) (node (node (lf 7449468971) (lf 120958292295722) (lf 7449468971) (lf 7449468971)) (node (lf 6510272537) (lf 1044925280483409956) (lf 6510272537) (lf 6510272537)) (lf 8658034793) (lf 878307491728326696)) (node (node (lf 12416622761) (lf 1062934181702746126) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 8560289152679581302844) (lf 6510338081) (lf 6510338081)) (lf 2105473) (lf 1008922877850550356))))) (node (node (node (node (node (lf 155653) (lf 1144030866671910996) (lf 155653) (lf 155653)) (node (lf 16711688377) (lf 107756703186958) (lf 16711688377) (lf 16711688377)) (node (lf 6510321697) (lf 8781695117560772362300) (lf 6510321697) (lf 6510321697)) (lf 70927023808577)) (node (node (lf 10671562903) (lf 9298023790048298139676) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 7305649328194964455450) (lf 17114325151) (lf 17114325151)) (node (lf 7047274597) (lf 8707908158857985982556) (lf 7047274597) (lf 7047274597)) (lf 3260715)) (node (node (lf 1017911383462019235) (lf 9150593983432754987092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15906611405) (lf 891820483057057824) (lf 15906611405) (lf 15906611405)) (lf 8657952849) (lf 3441009)) (node (node (lf 130854635823270) (lf 130849266098218) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967193) (lf 8560289139485441769508) (lf 8120967193) (lf 8120967193)) (lf 1153058410315284712) (lf 1026927928699289640))) (node (node (node (lf 303109) (lf 1117019164512288870) (lf 303109) (lf 303109)) (node (lf 35738222026797) (lf 127550328487950) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 1153029265336959044) (lf 15504007331) (lf 15504007331)) (lf 141304358969569)) (node (node (lf 85232590957989897410068490) (lf 8265096195010743402526) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1614019) (lf 8560172040397571784730) (lf 1614019) (lf 1614019)) (lf 136904835670185) (lf 3350935)) (node (node (lf 810742502202319010) (lf 129754385448974) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 16040845519) (lf 127550328799264) (lf 16040845519) (lf 16040845519)) (lf 2056437) (lf 3359103)) (node (node (lf 417827) (lf 891820490371940420) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 990899676335603754) (lf 14967070875) (lf 14967070875)) (lf 16846119099) (lf 878307492130979886))) (node (node (node (lf 1646761) (lf 6420241640352802766872) (lf 1646761) (lf 1646761)) (node (lf 106115557187741) (lf 999907975236206606) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 999907975236288582) (lf 134706081112293) (lf 134706081112293)) (lf 3547567)) (node (node (lf 51131384602653) (lf 7084360466799689891884) (lf 51131384602653) (lf 51131384602653)) (node (lf 127008023044231) (lf 8707908122574102265882) (lf 127008023044231) (lf 127008023044231)) (lf 1126030764565946594) (lf 3342667)) (node (node (lf 11342766245) (lf 12012830752) (lf 11342766245) (lf 11342766245)) (node (lf 7852433477) (lf 1071986461069115424) (lf 7852433477) (lf 7852433477)) (lf 8121131109) (lf 1035935126880305176)) (node (node (lf 417831) (lf 1062958375723958342) (lf 417831) (lf 417831)) (node (lf 9298167940976811344076) (lf 1062970465587003434) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768189) (lf 1116999922052169780))) (node (node (node (lf 679955) (lf 6420178592157042720796) (lf 679955) (lf 679955)) (node (lf 9298010295745849426076) (lf 1062977062656868366) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 999920069864292432) (lf 1892455) (lf 1892455)) (lf 3293467)) (node (node (lf 122058542669978) (lf 1117002670428586030) (lf 122058542669978) (lf 122058542669978)) (node (lf 876635) (lf 5369053216) (lf 876635) (lf 876635)) (lf 1957999) (lf 3162463)) (node (node (lf 59927477723179) (lf 990890335318802468) (lf 59927477723179) (lf 59927477723179)) (node (lf 103367511432038389123694614) (lf 8117450188125295378468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16443416757) (lf 878294296917508126)) (node (node (lf 2023575) (lf 1071977664975962163) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 8560181066288524214332) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513899808129212) (lf 1144021520621748288)))) (node (node (node (node (lf 548871) (lf 1117010368419266646) (lf 548871) (lf 548871)) (node (lf 9150449853405299277976) (lf 122052099178510) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510223393) (lf 9445804925813288452156) (lf 6510223393) (lf 6510223393)) (lf 8658067577)) (node (node (lf 14429642899) (lf 6420223629252828135454) (lf 14429642899) (lf 14429642899)) (node (lf 8657575997) (lf 1044919782924959770) (lf 8657575997) (lf 8657575997)) (node (lf 8121032805) (lf 9445795936206219739228) (lf 8121032805) (lf 8121032805)) (lf 3211569)) (node (node (lf 55528894308389) (lf 16576151566) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 1062957271447273504) (lf 5436465223) (lf 5436465223)) (lf 893033) (lf 3424627)) (node (node (lf 3154485289) (lf 1112496872717058108) (lf 3154485289) (lf 3154485289)) (node (lf 1549304248956256280) (lf 8781695104366632828964) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1153058410315186360) (lf 1144021519011135528))) (node (node (node (lf 1543626759) (lf 1144050657881211000) (lf 1543626759) (lf 1543626759)) (node (lf 68723570860085) (lf 1044938474622779406) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971973) (lf 8781641078763290329156) (lf 59930430971973) (lf 59930430971973)) (lf 141304224751809)) (node (node (lf 981886983952629915) (lf 7084360464600666636328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 8560181047596826542106) (lf 1613893) (lf 1613893)) (lf 1117020815994978472) (lf 3195205)) (node (node (lf 1026919682631073957) (lf 98416625713178) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14430150867) (lf 999920069864292384) (lf 14430150867) (lf 14430150867)) (lf 2056439) (lf 3473791)) (node (node (lf 1466531) (lf 1112511166905303108) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 1071964470836232234) (lf 1810525) (lf 1810525)) (lf 70926889492573) (lf 1035935128356700206))) (node (node (node (lf 221195) (lf 8264925054926368129048) (lf 221195) (lf 221195)) (node (lf 106115557138589) (lf 120952453726222) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705812644005) (lf 1153030364848586822) (lf 134705812644005) (lf 134705812644005)) (lf 3260687)) (node (node (lf 14832607389) (lf 9297996777246626889772) (lf 14832607389) (lf 14832607389)) (node (lf 8486466154191170060422) (lf 882795691481792544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389500973) (lf 3260753)) (node (node (lf 1044936279962468516) (lf 16576544800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510330785989) (lf 882795691481841700) (lf 121510330785989) (lf 121510330785989)) (lf 8389566549) (lf 878294296783290396)) (node (node (lf 1564857) (lf 135804450734160) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1071984262045827114) (lf 1826911) (lf 1826911)) (lf 141304224719085) (lf 109964250529850))) (node (node (node (lf 3556974611) (lf 6420241642551826022428) (lf 3556974611) (lf 3556974611)) (node (lf 8523341883) (lf 738675003700281370) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777123) (lf 1153042459476590672) (lf 131407277777123) (lf 131407277777123)) (lf 3244321)) (node (node (lf 35736342749209) (lf 963880283500363828) (lf 35736342749209) (lf 35736342749209)) (node (lf 1794253) (lf 129749620178976) (lf 1794253) (lf 1794253)) (lf 69826438291503) (lf 3318163)) (node (node (lf 12684992677) (lf 1071946878650048548) (lf 12684992677) (lf 12684992677)) (node (lf 1108003719927611542) (lf 8781532974780047196196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974935) (lf 1008913529518686238)) (node (node (lf 3825639465) (lf 1071986461069115443) (lf 3825639465) (lf 3825639465)) (node (lf 9371950412022486253726) (lf 999902477678149692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747966) (lf 123158725681248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951072684589152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94905178124558541550665754) (lf 140746078552078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101313244) (lf 8560181070686570725444) (lf 15101313244) (lf 15101313244)) (lf 70926889394241)) (node (node (lf 270361) (lf 6862963501421172195358) (lf 270361) (lf 270361)) (node (lf 106115624304824) (lf 846761397710192666) (lf 106115624304824) (lf 106115624304824)) (node (lf 136904835916005) (lf 8781713150650979549278) (lf 136904835916005) (lf 136904835916005)) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 107764152565774) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989319) (lf 990900775847247904) (lf 6375989319) (lf 6375989319)) (lf 1056873) (lf 3449251)) (node (node (lf 532527) (lf 103362079621180) (lf 532527) (lf 532527)) (node (lf 6241869851) (lf 882808885621522474) (lf 6241869851) (lf 6241869851)) (lf 8523833451) (lf 878307491996762156))) (node (node (node (lf 1630343) (lf 6641530511643681980440) (lf 1630343) (lf 1630343)) (node (lf 35738221977629) (lf 107757508788238) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328208785445) (lf 8781650085962545086532) (lf 64328208785445) (lf 64328208785445)) (lf 1157564759124410560)) (node (node (lf 2214830107) (lf 1026930677478359080) (lf 2214830107) (lf 2214830107)) (node (lf 8412670172896167502018) (lf 1044919782925271066) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960491) (lf 3162439)) (node (node (lf 11745435815) (lf 882803943590625306) (lf 11745435815) (lf 11745435815)) (node (lf 14430134419) (lf 1153042459476590624) (lf 14430134419) (lf 14430134419)) (lf 2056403) (lf 878297595049787416)) (node (node (lf 93091568025198314593337380) (lf 1112518863486812228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 1062958370958917674) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68726792364093) (lf 878304193998700596))) (node (node (node (lf 9961448981879698046982) (lf 963880281621315608) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 139101174472861) (lf 130849266335758) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497435301) (lf 8560289158177139441734) (lf 130307497435301) (lf 130307497435301)) (lf 3195157)) (node (node (lf 52229017165851) (lf 7084360467899201519662) (lf 52229017165851) (lf 52229017165851)) (node (lf 15638012103) (lf 999889283538255904) (lf 15638012103) (lf 15638012103)) (lf 139104127590605) (lf 3227993)) (node (node (lf 90068884532266470469812234) (lf 130849266098208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134155184283858) (lf 1062939679261016100) (lf 134155184283858) (lf 134155184283858)) (lf 16712114405) (lf 109964250284060)) (node (node (lf 1564851) (lf 135805256138832) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 882808886426894396) (lf 69825498701855) (lf 69825498701855)) (lf 141304224522429) (lf 109964250579008))) (node (node (node (lf 5704687645) (lf 7822203199355556839452) (lf 5704687645) (lf 5704687645)) (node (lf 12953575599) (lf 891797393312579610) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 1062977062656868432) (lf 128108608413863) (lf 128108608413863)) (lf 3178789)) (node (node (lf 10625756950164884652056) (lf 1008922878186094676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925327) (lf 891816085010481184) (lf 1925327) (lf 1925327)) (lf 1144045712696983726) (lf 3391845)) (node (node (lf 129754989961380) (lf 108863664209962) (lf 129754989961380) (lf 129754989961380)) (node (lf 8120885333) (lf 8707755005684329529380) (lf 8120885333) (lf 8120885333)) (lf 2023639) (lf 878297596123529256)) (node (node (lf 8120639529) (lf 891797393312530446) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 1153024867290447932) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647) (lf 138551888470140)))) (node (node (node (node (lf 1335443) (lf 1035953271707844708) (lf 1335443) (lf 1335443)) (node (lf 1126003273486450842) (lf 1044925280483049486) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 999906875724660804) (lf 6913040483) (lf 6913040483)) (lf 8657838145)) (node (node (lf 85231410240267290920763402) (lf 7084333437505344225310) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441922744) (lf 7305793443383040573466) (lf 140750441922744) (lf 140750441922744)) (lf 136904835915945) (lf 3424567)) (node (node (lf 99517413531813) (lf 16576544782) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989263) (lf 1071965570347876384) (lf 6375989263) (lf 6375989263)) (lf 1007733) (lf 3219847)) (node (node (lf 532521) (lf 1112518862949941308) (lf 532521) (lf 532521)) (node (lf 16846135515) (lf 1062952873400696874) (lf 16846135515) (lf 16846135515)) (lf 16980599003) (lf 1116999921515298860))) (node (node (node (lf 1384583) (lf 8264843990133075312664) (lf 1384583) (lf 1384583)) (node (lf 68723570810909) (lf 1071964470836232206) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474425541) (lf 8781713136357328388164) (lf 128108474425541) (lf 128108474425541)) (lf 3162371)) (node (node (lf 6241361947) (lf 7084333445201925619756) (lf 6241361947) (lf 6241361947)) (node (lf 1630279) (lf 8560280126788628873242) (lf 1630279) (lf 1630279)) (lf 15906726115) (lf 3162443)) (node (node (lf 15503581351) (lf 1112516661644951578) (lf 15503581351) (lf 15503581351)) (node (lf 5704933445) (lf 1153043558988234784) (lf 5704933445) (lf 5704933445)) (lf 1728691) (lf 954870333587488792)) (node (node (lf 1098981675520925874) (lf 108863664291910) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218709) (lf 127550328799274) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672121417788) (lf 963877534721294388))) (node (node (node (lf 81605370723245044522893318) (lf 9150539907251877609496) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 139100905906333) (lf 1071977664975962126) (lf 139100905906333) (lf 139100905906333)) (node (lf 8707908163813707907236) (lf 8781695123058330501190) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162395)) (node (node (lf 52228882915343) (lf 8412580084404233699374) (lf 52228882915343) (lf 52228882915343)) (node (lf 876623) (lf 1153011673150554144) (lf 876623) (lf 876623)) (lf 1067481769849749676) (lf 3244381)) (node (node (lf 4094009387) (lf 882803944261713956) (lf 4094009387) (lf 4094009387)) (node (lf 1761367) (lf 8560136017098110894116) (lf 1761367) (lf 1761367)) (lf 16980549845) (lf 1026927927893983260)) (node (node (lf 1564823) (lf 135805658841168) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 8781532987974186729532) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104127525053) (lf 1026927930309902400))) (node (node (node (lf 10182981059645284696068) (lf 7896017197248293535772) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12819325087) (lf 1062934181702795290) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 1153051255569743952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457321)) (node (node (lf 2885984291) (lf 1117018065336205412) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398220994) (lf 1044938474622779424) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9372022478413690945710) (lf 3408231)) (node (node (lf 3154436111) (lf 122057803939882) (lf 3154436111) (lf 3154436111)) (node (lf 8120885273) (lf 1062939679261327396) (lf 8120885273) (lf 8120885273)) (lf 8121032761) (lf 109964250382376)) (node (node (lf 12416622745) (lf 1071941381091704846) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 8707863105269526151228) (lf 70925010329681) (lf 70925010329681)) (lf 8658083965) (lf 1026937276360065108))))) (node (node (node (node (node (lf 286725) (lf 1008923977362178134) (lf 286725) (lf 286725)) (node (lf 12416524441) (lf 108856349032462) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 9445777904215524180028) (lf 70925010313297) (lf 70925010313297)) (lf 8658083937)) (node (node (lf 10268893319) (lf 954873082634993692) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 738675006653104154) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 8781695135152958406748) (lf 57731273498665) (lf 57731273498665)) (lf 3309867)) (node (node (lf 1351717) (lf 9150593984532266614870) (lf 1351717) (lf 1351717)) (node (lf 1810637) (lf 107757508788256) (lf 1810637) (lf 1810637)) (lf 1056879) (lf 3457393)) (node (node (lf 15973343398) (lf 130853897093162) (lf 15973343398) (lf 15973343398)) (node (lf 1549304248956272724) (lf 8707863092075386617892) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9445854497302812360888) (lf 1035935127954047016))) (node (node (node (lf 565253) (lf 1135033563021803622) (lf 565253) (lf 565253)) (node (lf 68723839311931) (lf 882808885621522446) (lf 68723839311931) (lf 68723839311931)) (node (lf 8634112179769926238370) (lf 8191345268403510935620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969537)) (node (node (lf 102815008792731) (lf 8265105202209998159902) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 8707745992987516633114) (lf 1630403) (lf 1630403)) (lf 1117020816129425608) (lf 3375425)) (node (node (lf 1026915284316102818) (lf 135805524606990) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 184724396580942) (lf 129749620490272) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 3383707)) (node (node (lf 417811) (lf 107764152664132) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 999906875724562474) (lf 14698569883) (lf 14698569883)) (lf 9372081034554964132026) (lf 109964250431534))) (node (node (node (lf 13490266265) (lf 9371720692151699734552) (lf 13490266265) (lf 13490266265)) (node (lf 139101174472891) (lf 1044943972181000206) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132933) (lf 1044943972181082182) (lf 130307766132933) (lf 130307766132933)) (lf 3162383)) (node (node (lf 6241624093) (lf 900818893063749676) (lf 6241624093) (lf 6241624093)) (node (lf 8486466157489772093634) (lf 8781695098869074690074) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1941613) (lf 3178833)) (node (node (lf 12416524453) (lf 107764152565792) (lf 12416524453) (lf 12416524453)) (node (lf 696389) (lf 1153051255569743904) (lf 696389) (lf 696389)) (lf 8121131093) (lf 1116999920173121560)) (node (node (lf 516135) (lf 1112518863621029958) (lf 516135) (lf 516135)) (node (lf 8265136760400524181660) (lf 1071977664975962154) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253) (lf 1135014320561684532))) (node (node (node (lf 10403111059) (lf 6641539521041959993372) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 1071984262045827086) (lf 4362592315) (lf 4362592315)) (node (lf 57731273482311) (lf 1044956066809086032) (lf 57731273482311) (lf 57731273482311)) (lf 3326235)) (node (node (lf 122058542669974) (lf 8265096203806836424750) (lf 122058542669974) (lf 122058542669974)) (node (lf 12175328519692063621130) (lf 120952453414944) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8523735143) (lf 3211615)) (node (node (lf 4094009381) (lf 1044933530847346724) (lf 4094009381) (lf 4094009381)) (node (lf 122609976631495) (lf 8191237164420267802660) (lf 122609976631495) (lf 122609976631495)) (lf 991351) (lf 878300893987373086)) (node (node (lf 9076653869361316282518) (lf 1112518865231642718) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 8707755018878469062716) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9335178535360133824700) (lf 116561655914580)))) (node (node (node (node (lf 286739) (lf 1135024766928781398) (lf 286739) (lf 286739)) (node (lf 1531963) (lf 127550328406030) (lf 1531963) (lf 1531963)) (node (lf 8657838113) (lf 891820483728162884) (lf 8657838113) (lf 8657838113)) (lf 70926889590849)) (node (node (lf 14429708439) (lf 6862945487022662680606) (lf 14429708439) (lf 14429708439)) (node (lf 4362543137) (lf 1062934181702877210) (lf 4362543137) (lf 4362543137)) (node (lf 7047258153) (lf 9445804943405474496604) (lf 7047258153) (lf 7047258153)) (lf 3244337)) (node (node (lf 55528894341157) (lf 98417296834574) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 1071964470836232224) (lf 6376005711) (lf 6376005711)) (lf 8657936465) (lf 3252619)) (node (node (lf 385069) (lf 891816092325429308) (lf 385069) (lf 385069)) (node (lf 1794139) (lf 9445777891021384646692) (lf 1794139) (lf 1794139)) (lf 2056315) (lf 878297596391964716))) (node (node (node (lf 2617368583) (lf 1144052856904466556) (lf 2617368583) (lf 2617368583)) (node (lf 68723570860077) (lf 1062952873400696846) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971941) (lf 9445723865418042146884) (lf 59930430971941) (lf 59930430971941)) (lf 141304224555201)) (node (node (lf 981886983818403986) (lf 7084387486198430908456) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1459212463387459588) (lf 8707755000186771390490) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1925227) (lf 3227973)) (node (node (lf 6912548903) (lf 806234503587856410) (lf 6912548903) (lf 6912548903)) (node (lf 14698586323) (lf 1044956066809085984) (lf 14698586323) (lf 14698586323)) (lf 2023651) (lf 878287699444989976)) (node (node (lf 1466515) (lf 1044942877702815812) (lf 1466515) (lf 1466515)) (node (lf 53332555817045) (lf 108857020432426) (lf 53332555817045) (lf 53332555817045)) (lf 70926889492541) (lf 1116999921649516590))) (node (node (node (lf 352267) (lf 7084360455804573614104) (lf 352267) (lf 352267)) (node (lf 139101174472885) (lf 122052099571726) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474179749) (lf 8191345269503022563398) (lf 128108474179749) (lf 128108474179749)) (lf 3293455)) (node (node (lf 120958896808090) (lf 900825490133614636) (lf 120958896808090) (lf 120958896808090)) (node (lf 8486466157489704943750) (lf 891802890870751264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13429788191944845590572) (lf 3342673)) (node (node (lf 90067113590792198824411146) (lf 127555362160672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 134705007206597) (lf 891802890870800420) (lf 134705007206597) (lf 134705007206597)) (lf 8389566517) (lf 878296495806578716)) (node (node (lf 1515687) (lf 122052099571763) (lf 1515687) (lf 1515687)) (node (lf 53332690034775) (lf 1071986461069115434) (lf 53332690034775) (lf 53332690034775)) (lf 141304224719037) (lf 1008913531397734458))) (node (node (node (lf 3557007385) (lf 6641611578635998052380) (lf 3557007385) (lf 3557007385)) (node (lf 8523341871) (lf 84665214173210) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 1044957166320730192) (lf 128108608643271) (lf 128108608643271)) (lf 3277089)) (node (node (lf 53328528793625) (lf 8265006138411358617658) (lf 53328528793625) (lf 53328528793625)) (node (lf 1925325) (lf 130849266024480) (lf 1925325) (lf 1925325)) (lf 131407411994799) (lf 3342687)) (node (node (lf 130304812884133) (lf 103366105989162) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553853078) (lf 891802891542118436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2040055) (lf 1135014319085289502)) (node (node (lf 8120639541) (lf 1112519965682810988) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 1044938474622943292) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894) (lf 125357748936804)))) (node (node (node (node (lf 1204359) (lf 1117015865977405536) (lf 1204359) (lf 1204359)) (node (lf 138001394393243) (lf 882795691481792526) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668572) (lf 8707755023276515573828) (lf 140752589668572) (lf 140752589668572)) (lf 8658034785)) (node (node (lf 12349284502) (lf 7084324430306089467934) (lf 12349284502) (lf 12349284502)) (node (lf 1153027620231151800) (lf 8560136011600552755226) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659657) (lf 8781713156148537688168) (lf 128108608659657) (lf 128108608659657)) (lf 3473717)) (node (node (lf 125905424130211) (lf 108863664209934) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449731143) (lf 999907975236206624) (lf 7449731143) (lf 7449731143)) (lf 860241) (lf 3473785)) (node (node (lf 4362444841) (lf 135802303152188) (lf 4362444841) (lf 4362444841)) (node (lf 6376087579) (lf 891816085010481194) (lf 6376087579) (lf 6376087579)) (lf 8523833403) (lf 109964250415148))) (node (node (node (lf 13355901063) (lf 7084252369413516525592) (lf 13355901063) (lf 13355901063)) (node (lf 68723839311925) (lf 990899676335603726) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280644) (lf 8707908145663846449220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 1157564759124213952)) (node (node (lf 33537319477275) (lf 1035937876733116456) (lf 33537319477275) (lf 33537319477275)) (node (lf 954875284611965122) (lf 1062934181703188506) (lf 954875284611965122) (lf 954875284611965122)) (lf 7181459499) (lf 3227975)) (node (node (lf 11342766215) (lf 891811142845382682) (lf 11342766215) (lf 11342766215)) (node (lf 14698569875) (lf 1044957166320730144) (lf 14698569875) (lf 14698569875)) (lf 2056371) (lf 878300893584719896)) (node (node (lf 103916265447589) (lf 1071964470836232243) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 1153030364848504874) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672658419804) (lf 878307492533633076))) (node (node (node (lf 9961593097067773902854) (lf 1008916277895102488) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915996946589) (lf 140746078945294) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705543946405) (lf 8707863110767084290118) (lf 134705543946405) (lf 134705543946405)) (lf 3227925)) (node (node (lf 18144022421519) (lf 900818893197967406) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638012101) (lf 1044925280483049504) (lf 15638012101) (lf 15638012101)) (lf 139104127590573) (lf 3277145)) (node (node (lf 90068884532267569981440010) (lf 135805658841120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134154714497220) (lf 7231970443788607258660) (lf 134154714497220) (lf 134154714497220)) (lf 16712114389) (lf 954870333855924252)) (node (node (lf 1466535) (lf 129754385449040) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 8117450201319434911804) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069) (lf 954870336271843392))) (node (node (node (lf 10182836931263069306884) (lf 7084360458003596869660) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12953575583) (lf 84667764310042) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 1071984262045827152) (lf 131407143526599) (lf 131407143526599)) (lf 3195173)) (node (node (lf 10625756967207516225564) (lf 1008923977697722454) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794243) (lf 103359462211616) (lf 1794243) (lf 1794243)) (lf 1076488969238724782) (lf 3424613)) (node (node (lf 1433647) (lf 12013142058) (lf 1433647) (lf 1433647)) (node (lf 5839167513) (lf 990882084149657636) (lf 5839167513) (lf 5839167513)) (lf 2039929) (lf 878300894658461736)) (node (node (lf 8120639513) (lf 84667764260878) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 8707854098070271393852) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106302) (lf 139651400097918)))) (node (node (node (node (lf 1597587) (lf 1117018065000661092) (lf 1597587) (lf 1597587)) (node (lf 1126004372998078618) (lf 1062939679260966926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106993846205060452603936802) (lf 1044942872669454404) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304359002361)) (node (node (lf 85232590831888008332066826) (lf 7084387480700872769566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441906360) (lf 882790194729222170) (lf 140750441906360) (lf 140750441906360)) (lf 136904835899593) (lf 3359035)) (node (node (lf 125905692598437) (lf 120958292295694) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449731087) (lf 1153030364848504864) (lf 7449731087) (lf 7449731087)) (lf 1007715) (lf 3391869)) (node (node (lf 1369129474180087848) (lf 1071960072789655603) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14832853147) (lf 1153024867290284074) (lf 14832853147) (lf 14832853147)) (lf 16980598971) (lf 1135014320024813612))) (node (node (node (lf 1646727) (lf 8412417942723020161048) (lf 1646727) (lf 1646727)) (node (lf 95507501207548606221221916) (lf 1153029265336860686) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 130307497681093) (lf 9445795923012080205892) (lf 130307497681093) (lf 130307497681093)) (lf 3195139)) (node (node (lf 51131384569883) (lf 900815594528817196) (lf 51131384569883) (lf 51131384569883)) (node (lf 12027664488512300269574) (lf 9445723842328297963546) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16846266603) (lf 3195211)) (node (node (lf 1384489) (lf 1062947928685772826) (lf 1384489) (lf 1384489)) (node (lf 6241820741) (lf 1062977062656868384) (lf 6241820741) (lf 6241820741)) (lf 9224480056518695862450) (lf 963877532842246168)) (node (node (lf 1098979476296319140) (lf 135802974240838) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 129749620490282) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792886373586534460) (lf 1008913530995081268))) (node (node (node (lf 1204243) (lf 8265105198911463276568) (lf 1204243) (lf 1204243)) (node (lf 7084401006900703232156) (lf 1044957166320730126) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003056068993060733092) (lf 9445777909713082318918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195163)) (node (node (lf 104464276209814) (lf 954873083842953262) (lf 104464276209814) (lf 104464276209814)) (node (lf 647179) (lf 103358119886880) (lf 647179) (lf 647179)) (lf 1135037413930401964) (lf 3277149)) (node (node (lf 7315234859) (lf 1112496871106445348) (lf 7315234859) (lf 7315234859)) (node (lf 5839151175) (lf 9445579732637779984420) (lf 5839151175) (lf 5839151175)) (lf 16980549813) (lf 1116999920441557020)) (node (node (lf 2023615) (lf 140749501890640) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 9445615774628938547260) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131228) (lf 1035935129564659776))) (node (node (node (lf 10182981059645553131524) (lf 7084387479601361141788) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 17114325179) (lf 1071941381091754010) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 1153052355081388112) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162411)) (node (node (lf 2886000675) (lf 1117019164847833190) (lf 2886000675) (lf 2886000675)) (node (lf 14832738501) (lf 1062952873400696864) (lf 14832738501) (lf 14832738501)) (lf 7449976913) (lf 3424615)) (node (node (lf 7449468943) (lf 127555362160682) (lf 7449468943) (lf 7449468943)) (node (lf 8120967253) (lf 1071946878650286116) (lf 8120967253) (lf 8120967253)) (lf 113643749955258445950943288) (lf 954870334661230632)) (node (node (lf 16711622837) (lf 90162369658894) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 8781650081564498575420) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841345) (lf 1035944475614822484))))) (node (node (node (node (node (lf 155655) (lf 1026938375871692886) (lf 155655) (lf 155655)) (node (lf 16711622825) (lf 5368971278) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 8781713131959281877052) (lf 53332555735073) (lf 53332555735073)) (lf 8658083905)) (node (node (lf 14429659287) (lf 963880281889751068) (lf 14429659287) (lf 14429659287)) (node (lf 4362592289) (lf 8560027925209495666714) (lf 4362592289) (lf 4362592289)) (node (lf 8121032807) (lf 9445777921807710224476) (lf 8121032807) (lf 8121032807)) (lf 3326251)) (node (node (lf 29140078370853) (lf 98416625664014) (lf 29140078370853) (lf 29140078370853)) (node (lf 1941709) (lf 990899676335603744) (lf 1941709) (lf 1941709)) (lf 909393) (lf 3482023)) (node (node (lf 15973466287) (lf 140749501890602) (lf 15973466287) (lf 15973466287)) (node (lf 1549291054145634328) (lf 8781650068370359042084) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153058410315284664) (lf 1116999921246863400))) (node (node (node (lf 4630814725) (lf 1144040762276560998) (lf 4630814725) (lf 4630814725)) (node (lf 33539064504365) (lf 103359462211598) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 8560280149878373056580) (lf 1876069) (lf 1876069)) (lf 141304358772929)) (node (node (lf 837756402579759250) (lf 7084324435803647606824) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1728707) (lf 8781532969282489057306) (lf 1728707) (lf 1728707)) (lf 1117020816129425576) (lf 3522881)) (node (node (lf 1026919682362613922) (lf 130849266098190) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5839167571) (lf 130849266335776) (lf 5839167571) (lf 5839167571)) (lf 2007251) (lf 3408255)) (node (node (lf 1482931) (lf 990899682174271556) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 1044942872669356074) (lf 16846119067) (lf 16846119067)) (lf 2072701) (lf 954858784151855150))) (node (node (node (lf 109962438312070) (lf 7084333434206809341976) (lf 109962438312070) (lf 109962438312070)) (node (lf 139100906021037) (lf 1062958370958917646) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132901) (lf 1062958370958999622) (lf 130307766132901) (lf 130307766132901)) (lf 3211535)) (node (node (lf 12684861595) (lf 9297969755648862617644) (lf 12684861595) (lf 12684861595)) (node (lf 7896134315035445444742) (lf 8781713113267584204826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501029) (lf 3211601)) (node (node (lf 128105521160357) (lf 108863664209952) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241820741) (lf 1153052355081388064) (lf 6241820741) (lf 6241820741)) (lf 8121131061) (lf 1135014318682636312)) (node (node (lf 93696104730989123072213014) (lf 1071965570347876403) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 1062971565098647594) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067180221) (lf 1144021519816441908))) (node (node (node (lf 14161240211) (lf 7084261378811794538524) (lf 14161240211) (lf 14161240211)) (node (lf 4362592287) (lf 1071986461069115406) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 1062970465587003472) (lf 61029942616135) (lf 61029942616135)) (lf 3178785)) (node (node (lf 35736342749213) (lf 7822284277342989189172) (lf 35736342749213) (lf 35736342749213)) (node (lf 1695949) (lf 122052099260448) (lf 1695949) (lf 1695949)) (lf 7449927727) (lf 3244383)) (node (node (lf 7315234853) (lf 1112516662316040228) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553951430) (lf 8560172045895129923620) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040503) (lf 109964250300446)) (node (node (lf 1515577) (lf 1112518865902731368) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 9445624781828193304636) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872510601273245884) (lf 117661167542358)))) (node (node (node (node (lf 548883) (lf 1144031966183538774) (lf 548883) (lf 548883)) (node (lf 33539064422427) (lf 129749620097038) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010214945) (lf 8117459212916736180292) (lf 70925010214945) (lf 70925010214945)) (lf 8658067553)) (node (node (lf 14429642887) (lf 7084306415907579953182) (lf 14429642887) (lf 14429642887)) (node (lf 8657575969) (lf 1071941381091835930) (lf 8657575969) (lf 8657575969)) (node (lf 66527500738601) (lf 8707908159957497610334) (lf 66527500738601) (lf 66527500738601)) (lf 3309873)) (node (node (lf 88253503491431971867082756) (lf 12012830734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449747535) (lf 1153029265336860704) (lf 7449747535) (lf 7449747535)) (lf 1056877) (lf 3375481)) (node (node (lf 4362461225) (lf 103359462211635) (lf 4362461225) (lf 4362461225)) (node (lf 6376104027) (lf 8781713118765142343716) (lf 6376104027) (lf 6376104027)) (lf 8523849851) (lf 878300894926897196))) (node (node (node (lf 4764852231) (lf 6198808653873847435288) (lf 4764852231) (lf 4764852231)) (node (lf 68723570860061) (lf 1153024867290284046) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 8560289157077627813956) (lf 57731139018789) (lf 57731139018789)) (lf 141303956119745)) (node (node (lf 981886983952621714) (lf 954873083440300072) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1459221259480481796) (lf 990876586591518746) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7449976939) (lf 3260741)) (node (node (lf 6912598055) (lf 98416625795098) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 1062970465587003424) (lf 14295916691) (lf 14295916691)) (lf 2023635) (lf 878294296514854936)) (node (node (lf 1482805) (lf 1112516664463523908) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 990900775847247914) (lf 68725718556701) (lf 68725718556701)) (lf 70926889361469) (lf 1135014320159031342))) (node (node (node (lf 1417373) (lf 7822284261949826400280) (lf 1417373) (lf 1417373)) (node (lf 106115557073053) (lf 127550328799246) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081079493) (lf 8560280150977884684358) (lf 134706081079493) (lf 134706081079493)) (lf 3326223)) (node (node (lf 1302559) (lf 9298023798844391161900) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 90165322481696) (lf 128106595147973) (lf 128106595147973)) (lf 130307900350637) (lf 3408215)) (node (node (lf 90068884478223274941366282) (lf 135805256138784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364932) (lf 90165322530852) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564565) (lf 878300893853155356)) (node (node (lf 1515671) (lf 122053777408080) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 1153051255569743914) (lf 69825498701911) (lf 69825498701911)) (lf 141304224653533) (lf 1035935129162006586))) (node (node (node (lf 5704491033) (lf 7084333436405832597532) (lf 5704491033) (lf 5704491033)) (node (lf 8523341855) (lf 846761396367786010) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 1062971565098647632) (lf 131407277777095) (lf 131407277777095)) (lf 3293473)) (node (node (lf 53330676293663) (lf 954873085050912832) (lf 53330676293663) (lf 53330676293663)) (node (lf 1695939) (lf 140746078634016) (lf 1695939) (lf 1695939)) (lf 140203773452463) (lf 3309923)) (node (node (lf 15906218149) (lf 107764152565802) (lf 15906218149) (lf 15906218149)) (node (lf 9076798001593970114710) (lf 8191246171619522560036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089207) (lf 1144021518340046878)) (node (node (lf 4362543129) (lf 1153057310265835630) (lf 4362543129) (lf 4362543129)) (node (lf 6510338141) (lf 1062952873400860732) (lf 6510338141) (lf 6510338141)) (lf 141304358985967) (lf 126457260564582)))) (node (node (node (node (lf 1335431) (lf 1135030264486920288) (lf 1335431) (lf 1335431)) (node (lf 1126004373065261234) (lf 891802890870751246) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17181712606) (lf 8781541999571487998020) (lf 17181712606) (lf 17181712606)) (lf 8658034753)) (node (node (lf 1269787) (lf 8264916051025648255006) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 8781496940485470027802) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659625) (lf 9445804950002544263272) (lf 128108608659625) (lf 128108608659625)) (lf 3359031)) (node (node (lf 125905692565667) (lf 135802974158862) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302181903) (lf 1044943972181000224) (lf 5302181903) (lf 5302181903)) (lf 1056849) (lf 3539321)) (node (node (lf 368681) (lf 1044938479656304700) (lf 368681) (lf 368681)) (node (lf 14967087323) (lf 103359462211626) (lf 14967087323) (lf 14967087323)) (lf 17114833147) (lf 954870334929666092))) (node (node (node (lf 13356032135) (lf 900805697581842456) (lf 13356032135) (lf 13356032135)) (node (lf 68723839311901) (lf 1044942872669356046) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598678076773038304280612) (lf 8781695121958818873412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564758855778496)) (node (node (lf 51129505521691) (lf 1117002670025932840) (lf 51129505521691) (lf 51129505521691)) (node (lf 1026932878649893058) (lf 1071941381092147226) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8255266859) (lf 3260743)) (node (node (lf 15503532199) (lf 84670381948954) (lf 15503532199) (lf 15503532199)) (node (lf 8043744303020015894674) (lf 1062971565098647584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859795) (lf 878307490654584856)) (node (node (lf 846777897163571364) (lf 1071964475467087940) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839492372788973043740) (lf 120952453726250) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792889672658419772) (lf 109964250480692))) (node (node (node (lf 9961593105863866925062) (lf 7896161310237346398232) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 139100905971885) (lf 1044956066809085966) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 8781650087062056714310) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277077)) (node (node (lf 34636831121423) (lf 7084387489496965791790) (lf 34636831121423) (lf 34636831121423)) (node (lf 127556839325892) (lf 1062939679260966944) (lf 127556839325892) (lf 127556839325892)) (lf 1135037413930598604) (lf 3178845)) (node (node (lf 1417261) (lf 98417296883748) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 7305757420083579682852) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114357) (lf 963877533110681628)) (node (node (lf 1466519) (lf 135805524607056) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 8560172059089269456956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527037) (lf 963877535526600768))) (node (node (node (lf 10182981046451145162756) (lf 900818891990007836) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 17114341567) (lf 999883785980084250) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 1153049056546455632) (lf 131407143297191) (lf 131407143297191)) (lf 3227941)) (node (node (lf 10625756967207516225560) (lf 1117010368754810966) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925315) (lf 990895278289027104) (lf 1925315) (lf 1925315)) (lf 1144045712696787118) (lf 3457381)) (node (node (lf 3154468879) (lf 16576544810) (lf 3154468879) (lf 3154468879)) (node (lf 8120967255) (lf 999889283538616356) (lf 8120967255) (lf 8120967255)) (lf 8121131113) (lf 878304193193394216)) (node (node (lf 12953526453) (lf 1044919782924828686) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 9445723861019995635772) (lf 6510338129) (lf 6510338129)) (lf 9445881521099733975230) (lf 963886881576763476)))) (node (node (node (node (lf 1597603) (lf 1135032463510175844) (lf 1597603) (lf 1597603)) (node (lf 1548349) (lf 107756703268878) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 1062957271447371844) (lf 15504023779) (lf 15504023779)) (lf 141304359002337)) (node (node (lf 85232590957989897477251082) (lf 8412553054010376405022) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 565315) (lf 8117450182627737239578) (lf 565315) (lf 565315)) (lf 136904835899561) (lf 3195197)) (node (node (lf 125906229469349) (lf 127555362160654) (lf 125906229469349) (lf 125906229469349)) (node (lf 14966972615) (lf 120952453726240) (lf 14966972615) (lf 14966972615)) (lf 111830139851395718072385586) (lf 3416479)) (node (node (lf 434227) (lf 1153024867290284083) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 891820483057057834) (lf 14967070931) (lf 14967070931)) (lf 17114816699) (lf 1144021519279570988))) (node (node (node (lf 1384601) (lf 6420223625954293252120) (lf 1384601) (lf 1384601)) (node (lf 106115557187765) (lf 108857020432398) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 9445804930211334963268) (lf 130307497681061) (lf 130307497681061)) (lf 3227907)) (node (node (lf 4093911069) (lf 7822203208151649861676) (lf 4093911069) (lf 4093911069)) (node (lf 12027736546106338197510) (lf 8560289133987883630618) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943843) (lf 3260747)) (node (node (lf 7046766629) (lf 1071941381091909658) (lf 7046766629) (lf 7046766629)) (node (lf 7852499029) (lf 1071984262045827104) (lf 7852499029) (lf 7852499029)) (lf 2007157) (lf 1008913529116033048)) (node (node (lf 1098981675319574692) (lf 990900781685899334) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218653) (lf 130849266335786) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768237) (lf 1026927929504596020))) (node (node (node (lf 188435) (lf 9150548914451132366872) (lf 188435) (lf 188435)) (node (lf 9298023808194401697964) (lf 1062971565098647566) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074083391570215076) (lf 8781713137456840015942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244315)) (node (node (lf 122056462254230) (lf 1008916279371497518) (lf 122056462254230) (lf 122056462254230)) (node (lf 745539) (lf 107756703268896) (lf 745539) (lf 745539)) (lf 9298226494919463764140) (lf 3293533)) (node (node (lf 33538124898341) (lf 98417297195044) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376054855) (lf 7305793448880598712356) (lf 6376054855) (lf 6376054855)) (lf 16443547861) (lf 1135014318951071772)) (node (node (lf 1368215) (lf 140754065293392) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 891816085681651772) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131196) (lf 1116999922857476160))) (node (node (node (lf 10182981059645553180676) (lf 7822284264148849655836) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819226783) (lf 1153006175592382490) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8560289170271767347292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195179)) (node (node (lf 11208532131) (lf 8265105231896812109908) (lf 11208532131) (lf 11208532131)) (node (lf 15906480325) (lf 1071960072789655584) (lf 15906480325) (lf 15906480325)) (lf 909421) (lf 3195245)) (node (node (lf 61026049810447) (lf 129754385449002) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510256153) (lf 1153011673150914596) (lf 6510256153) (lf 6510256153)) (lf 141303956283625) (lf 963877533915988008)) (node (node (lf 12953526441) (lf 2818834446) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 9445732868219250393148) (lf 70925010329633) (lf 70925010329633)) (lf 8658083961) (lf 1117009268907638868))))))
set_option maxRecDepth 524288 in
private def p23707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab614f82ac82ab01340aa4151809a05422b5c04d19650ac614f82b0855f0a7c15743638ad60d8a2bec5650af917b62b385ec8bd7159c2f540a38096028a04dc04b0135028602580a0813f012c04f42bf85420afa04ec04b0139016602480588367067c0d940538092014a02dc04900b501560248054857b0a8415e46f3835234c218cc3190616315a377c3231a4d147e389851e838f1c4c0e346a38e261bd2343c6a30d0d199635186648cb31a8c32c464f8d46193a35dc71b0d75004e38d80128ceb1c6c33a46eb8e0e1bda371c71f0e111b5638f871c8da71c7c379441d8dd61072360c7010da918fe386863e8d7f1c3436946b58e1a1ad231ec7190c7918ee38c863a8d7b1c64371451f8e16147a20ec6ef08390b9635f82e48d771af4172469b8d820b9231ec6bb05c9071e34d81c6802718f4009463f8c7e004a31dc63b0025329e18b8049194d34162b68d049a1709b46854ced8ae233b2687c3331a1d061e2b7818699d3081c6744cd78ae2335a2c1c56d0b05217e2b6885e859b0a9416642c5854a0b1210ec1a90439086e0d4821a8beb15bc2fa4337854e0cda2c4c56d0b1116162b68584856b0a8c15a4069835a01a20ddc1a7037511f62b8847c993f15c464f447f8ae211fa23cc57108f132762b88c9c88f715c423d42cb854a0b2a163c2a5058d1096154842485670a8c15942b985460ae2081c1ab02050d9e2b9836686df15cc1b743698ae60da21b6c57306d935ae1518d6a88c3127c2304ca38546328a374c7010dd135ae17e834d08aa0ae26b4c32105f5358e1cd8d629acf10ec224853c8d6715642ef4699838e147c35986989acb15642f24d63873214f26b0c3f91a6d0c6618c8313062a31c262ac51118a9357e32086628cbb1c6c32e4d5d9aba02f40618a749abb2c7c05a8aae99b707fc14946d999b61b626adc0b3152d356615382fa856f0a8c15b4d3f97aa16ac5ee42198352086236ec6dd0e021aba33ecd3f0cf9355613a8d5501c9063e3b88793031e1e326abc20f15d535560e782929aa711345f646fd8e261bf26a8c32b0a7916062c086328e131c2428f4d4f9572083c5e04d4d86820eca6a5c403076535261d98d479a561b1a329c71b0ca535160ed82929a870d341a58d3899eb15cc67a4d41812601da32ac70d0ca9196e32d8d3f8e321aa210bc1a9042d34f632d87190ccd19c635186709a7734e417d4cf38ae633ca69cc4c1097e14f269bc28901e90c6662b8c490632310a62bc30f061a315a69ac01d05f534ce2f984f69a63167410b4d2f855214f234fc71b0d3d34b6100829299f7088408742dd85ba0b6467d466d8e0219b2695c71b0db10dae2b9836a9a4f0e5c2f98d269a530e5c693c41107d134961518301089a0ada691c5730ade0faa690c5730ade0f92330c7010cc1347e1078ade8b9b10042058b068b87170c2e6853c9a3b00cc16882c89a3706b40d580209a3310042058b2a8d1f1bac3474d178d9a1b8419282d90765345618380509a2704b464d4d1186020142687c08b06d133562b7827d19a917de2b785f69a1b091c2ce85de9a17163c2b385fb09d217aa684c1a703f606ea361c6c305c9341e35586c68b0f15b42c343598ada0d6237fc71b0dfd32c62b68cb09a0b08246584d0381060252109c1a1042534060e781cb01b91c960e580948d4b1a94391c7250e4533fe1ca80db013933f60ed829a99f7018404e4cf98c8e1aae38d86aa99ef1554455435989460d6267ac08d19e70cac1b54cf18d6a1c34324469d8e4a1a72677c27f030133b609b847c99d710e429e4ce98ada127c2c24ce78a2e143c2828c7899a715b46694ce5850213d2671c0bb14e119ee383867a99c315642f041bf834e06fa66fc5970bbd33760d381f70375038e349871081bf037c0ed80e299b71c6c33445318a621772353c55d0bc1190e32186a699b309dc14d4cd7883e11f2349c71f0d2533562cf85f68df31c9437c4cd38aa21612382c7070e0933460d4856f0b3e14f20dcc1a7037106f60d381bc8423068410841878b2e17d20c2c18503b2061a03dc00b000e00041a281b1055a01ec456c6af0caf1c0432b48ab86560d522f3c39d015106de0d381b68bc7179c29185e290d321a445582291159333e2b9808706560da2230c56d0aa6217a22dc5710272108c23d429d88b614942304299853a072c14c4ccd8abe115a356c70d0d591b460ec82948b171aac38d86d085930a9416445278ada0d66103858a86a30d44293835890c3148c299834e90bf081c2c4485b999a216c42f837110c1333642b885d06e6216242bc37706fa215a2c1c5530b05053e026814e99971c6433e4cc983ee0a5a663c7010db9331614f8431055d1a1614f8431004e0aba320c6410d09330e013829f055e044c660c6b10cf31bac33c4cbf873e14f265ec5d50a7932ee25c84da8cff1c6c33f4cb982fa015a65bc057195332a433f4cb587460bea659c4b302f2053a658c5510b0d015e0248056995f009c09f842f02211ace38f87088d2f1c643594691838e1a443928696994f00bc02b42838506165c65342db809a015c16d814e8c8b1c643224cad8e32196a655c65d19531c6c32346778e1a19da653c56f07c2187c2fb421984fa167c10c4ca5822a0082651c301056d32862b784ef193f04ec23f4c9d826e11ea21bc483083610da64dc41b08d1) (ReplayFast.packedGroup 6 0x33c3068cb917e6383c1f5470d95ea315c5f5831b01b21c341848bd31a4f00946934c57819201440ab839d0e262f7c152830917a6009462b82fb068a0ab435886af0c82195c256830917a6009457a8b971c0205dc006814e99730c7465c47138e26289a456c3471b061b746d9471386122f4c4568be90e26360a456ce2d019200bc18b830917a6009445685e7019e349c02a48ad86122f4c0128af500ba22b262bc0251a4e315a71cc1ed0af938b657a830917a638645494e2382ae388a70cc0611c2b009445644cf80c23852184ce190602133c16882b51946157c0198309064238e41634e198602133c16882b51946157c0198a2706122fa41a082a315ea2fc41a9832b065e0b1c1658021063e116c5f584451c322fba70dc6d50b6d38661c7831d009212bc6bd8db3001638b2267ca2717be0c5c017830917d20c041518af5132226542678a931c32328c15a855f1c7638dc5f583a31c3632d469c84b9065e2e5c5f7840302ba36e465b864b041a19b40578e2b819e03ca70dca2717be00bc5f8817d194e192435a8e2b1c3538ee0498af49c5711147154e1995ea2fa40178317099e2a4c18082a305aa2fb40498e0917d60e8c71d82fb1c7a2fc425c8e188d6f1b0435b4e3d805e119c35c864f10ad38ee57a802f1c122fac1918bf108ce1ae43278c569c730cac1a94e3781b20fd47034e35874e0e94719c43d089e14f2718c5f307d538b666382e49c37119c5f64d7b9b6637f46bcc64f0dc1133e0308d9e86130c041518991132a0c24267803305a2328c15a8d790591133e184830105462bd45ef80931c362a4c064839d00a20bec6bd8b591c5a328c26781729c5b0b54020804317da04fc4174d7b8192289c18b802f060201440ab839d132226546b5816f1c5a34e45f78b9700ce35ec65b4e1b97be0c24513806115ea024c18082a313222654017831701a2382402a8beb0c8e192432583970ca61ad433682fb01e60fb42068bf31c5e01dc0118b591ad638c465182b5089a0d2c5f68d391c3538c616a82bd17da0d6c2338e0f07c938be1b882bc9bbf01746bdc20d01590c2657a83091af60c8418f8a2717e22fac06c809307f205f40798e0300b135ee1808af517be35ec54980c900a2055c5138093005e38245f5832318ae2fc4323867f1c5a377c5ac4e2d97e237cc715c4ff17dd35ee5ef830115ea01840498e2b056a0ce4716865100ee35ec0118b589af7328c6e0844d1af62fba716caf50c8a32b470a8beb18ae289a715c30915ea0b545f68a27005e0344704805517d6192419186b51c35366e02582a1005e03440098d9a9a970cf46a54e298272108c0814d79883e0d341a58d630a7a0bec25e8d391af1389e046836c8b170ab42c583869aff0e4c70a83f5195a35fa22cc55908b135de38d8d76915b0d1470088ad0559389632c86e09c4715ac5cb4e21889a35ea70fc33306d536ce1fa8db29c3b17cc06783ea9c37119c5f84e198a162fba70bc1190041385606983950139384e259814e88cf0c542334e118726034404e8d3d01e5383e2f98bf09b3f0e4c0688d9f0139383669c8cb49a830d046a04e0b995201626f8c2a51be1382606c83f91c0f37f4702c0f31c0719b43254e01868a35026fec31b1bf90b7606882dd00a937fe03080769bfb036402a427b84f6085a6fdc4b9196937e6184831d05f612e45f84df7879202b46fac27b0de51c6e190871a9be70c1c0b780509be312e46b4447388e60b2a6f7c0fb029937662ab8dd8888b0bfc22282b69bdb0c6c06d80589bd712f425d853c9bd315840df4de78246049422881ba9bcb0afc0ba846309e9378e35a86da9bc30d7c15e4ddf972e35d625980fb1ae932f618182fb078e12f465e4ddd9ac614f425e82fa9bb70a8c17f82fa8e271c4c3544dc185fe37026e5c31b1b9537660fe85869baf07f40dd4dd5857e33c46534d278c8e1aac6934dd3874a14f26e8c30309ae373e2ea8d598b8a358c6ac853c9b9b09e43794dcb81b601526e4c2d51b7d371e2e5853c9b8b0c0c2e784d69b870bfc1688dc188a60ada6dfc50117d936f622982b899d7110c6754dbb883e11ea6dcc177194d36de19583689b6b1aac6b94db3871e0eca6c7c38f1b1d36c61568daf8d2e1aa26d6c42f055d36ae1eb86e90d6d36a617f844f09be156c15c4da78ab617826d2c6ad1b05196e32d8da09b4717cc1f24da180c202ec04e4d9f8cc2192c02a4d9d80c202726cdc64700a936661aa83c89b2f32a40a7465b8cb635ba6cac0fb029d364e23782c49b231aa41c9863c9b1f0fbc1d94cb5864632d26c6c2b51b17157c22c4d89806600826c3c1771b0a191c02b4d858cfe012425881770d7600440a74cb782ee32dc64d4d83804a35ca6c0cd7d029d35fe36b83b29afb1a1c3614d7b8a162fb26bccbef1aef13fc5f84d7582fe053a6b9c33d055935c607f80208883110422a853c9adf0d1c1584d6d872634ce03080a088cf119c15f4d3197a6349e1a282ac9a270d7c38c4cff86420b1a659c041058d1c363868058993712c40bb81508b3f167c13e821698af0c8c18f8bf117be215e0be8ca68e3f036c384871d800e015238dc46f05911c6601782bc8e271914653870d82ee2e5a385c3231a651c260258cfe8e0f15a468947018ac60d5237bc38310ad0536026814c82a701340a946f58ad2326a234c56908d1)) (q (ReplayFast.packedGroup 6 0x32c2762c3bf0831149e6ec8527024d382e05b80528d4b1a947214ccb8e4e1a4c0d945ed999632b40a8c151029a0b8c00680a0838f0c747058d74805b16542f6402b805600b40e34ec3800e3a5a760c1fd0aae06e275fc3170d3533762b18cdc9d7b0a941538e869d7718746584eb983b60da275bc24f05313ad66dc8ba89d133a245ec4eb381963aa2758c0c900a13a0e74184349d5f03ec2b545d98bb214f2756c50718753aae17b84fa9d5305ac0284e4989663922753c15917513a9604980f29d4700bc2334ea185ee008274fc5571a11198e00b845b05910b8601982c885bf0d7c43d400f85be003c1708e9d041e198c32081529d3b083c05e80a080a7034407a86690cce1974322805900a60b64003809c9d37030c69b4e99828603fc0914e9782ee015a74ac451087e14f269ac3a7042a34d2749c01d01591c6618b87189bcb111c183816f19751a6e01786450d2e379402b42e5809612c40b1820f05ca1a6c3308641014200347274d3b9a2600bc69d86b89d230e4c05b809c9cdf0b5415b47198d2e1914017871900aa0d6c7374e8f888e13625cbc39708222e5a746c19301e911ce01b84729d170c0415a4dbf819236fa744c15b1751239e336887f8d960c92426c87f109a01bc03688e6909b213441a4d69854a35a2427c1b1106521364268073109d364e1908d929d0f021c1b54e85858e0c7c20b4e838da61c4269acd3501592d261fe832491fb0c5c38c487f906a21d4038887e919f0c4419248cb8012043a464c3bb0ab61772463c30501960142073c36b01ce0da245bc3690ded22d647e88b7090e22d2461c30d07ee0c92460c8c1119e231c11088ca91832304464822b118523061128235118102160b4815d02ce2d22040c08501020082740c31100ad1c7e656864506361c7a73fc6610d9539f633b865e9cf7022c0104e798a16145460f4e7785f20bc42b8856f09f539d62b181bc9ce70c4402c405b805e0c5c02d4e4b804a0ab271cc5471c7123f6248848911f933e617c82f1120b15c42b784f0806b00d4164490399f2329a480c4990b1123fe03080b910b523ee3228ca690b737b4384ccab0e111bde42d86f711f60de41ba890291f724041bf89048def0e0437b837b11fd22ce459848d092223ea459c8b7091622ca6d2cda51c9539c63638bde9cdf033c1f34e658e3a02726d2cb7915aa102c6d24b898a222e22726ce6917bd36967328e4d05b20d1c06083b31b4a1b6a736c38f061a1aea732ce65170239ae72e8e698d8e399e3558d829ccb0c0c731cb890a222de2730c02f057d397e13f81829cbb10041924e5b8cda03ca72cccc7077135b66b6807d04560eda6d0c3931b41395e1a08d8e9cab1b741db4e538cca1b82728c2ad0dba0eca727c4b102a539361828b809c970c045b3485f88020cf41928d0705591386251885e89b3136417684e08b370e8c05545998b32166c17d426d84da17aa724c17902a11c6e16980330e35391e15182fd05f50ebe2a583af0b7139162c785ea852309a41484e4384ce0a42711c2591a11388625c84dc9bf3165c2fb4df7872e0c8c17d4ddf895a137233dc67b0d2937266fb80a89b7f0e741e24da3882233126bbc35b1989354e1068d47873a02b2662c3231b452fee2b684a697e312f425d834d069614f25f7c0fb00252fb632786cc97d701846cd4be981a201525efc40706492f4e6038c0917f62fd42f98323072e0f925cbc5cf07852d6607d811095eb1ad43644a939a8e0ee2513c6450d11237e1528421083e008416582c9063e343a386c411078d19f618f8cce857b0a9438640e9804e19f466240e7863e0b2202fcb97057a0a9402f80b115ea02cc0608a9317d20c141ce805102ae289c0bb8bdf17a6354c5f78df31bf237c45ac8bf1030a03ec71186810c8219dc3268caf00b22fb406c80e901ce0b4c5f588df11b2104414c4d53857a00cc2858bed05a635da698c1fb01292f7e02f8af501822fa418280b315260e7415e82d117be2fbc6f884451b7e2fc25efc05f15ea03045f48305057a0b4465180b100a213147108172857b0af45ef49958746039215ecb97144e00bc02482a100be02c457a80b301822a4c5f48305073a01440ab81771b72191c33f82bd16b203ec4c8c023029a377c00942bd944e00bc18b805f01622bd40608be91b72192435a82bd0c8e1aac33f817701662a4c1ce8df317de32dc1b1820d000a02b400e80671a620c144c889951ad60d7c5f58e0d17e237242338d52996f057418b8cb69c8312e427b4c578ac2315a6a9cd53194538fe21385a709bd38ee0138e2c998333040884e2d867a352c36e82ac9c1f0e841cf8e328563009c21882b09beb0e4c6a54d97805e0c5c02a4d3b8c9e37f262bc12103712fce16a8444932717cc278498f802a02b2389c17701f6365c02c470d864234ea367c18510e510a60be8058883b05dc0a64363896205740a74309815a37d4054405f8e1a1c4c5ef803306122f4c012829f15ea263c4c982e7060a2fa41a38d83115a1ac435786570d82331c04984031c0201fc1d983b9070e0034031805f05c60e442a6835b06c60b3416386cf08c60b4c3718bed08521072386ca270e262f7c1848bd3004a2bd4716870d17d20d1c6c188ad0d521abc5f586450cae19b43608cc707460c7c04984031c020ee41c58387000e0d6c57a80f301f2) (q (ReplayFast.packedGroup 6 0x2db2779c3f91de50ed61fa83b48bdb083c2f6424584e209143794f3589fe142c63a4f33851e03e2798c55908bd33e667c8d228cb70e4c32d4e49841e3922277c4ef094d394e7978e531b411b766c186dd1e5f0e4c1a380bb07653cb61b583ea9e570d6c1f54f29804e35ca793c179096603ec6c04dad885e05646d64f258266052a791c27305293c8675988c29e3f0a2c5944f1d8b661b626bfc0b51afe34f47724f1b817e01da31ec4af062a18f278cc3451bfd3c5e0ac8bbc9e2b0d7c3f34f138512384e0498e129e030d6c7804e599b060d1c0608e590d5d3c4605a8d7f841e35fa787c16915b93c360d8810e9e17083c05a887c8e1b02d407c46fb872e1c32371c6e30df61212784c54f0de310dc37a86f90de13c1e2f286329e0b3a7435840e981d23b8a781c3f906be3c06049858a9dff000c6568e909dfb1a043568cb69df710c446f4ef9834e06ac093458b804a0d142c54ef7804e217a462c1b11189341e6838b5c9deb077c0e6809483cb0c2c77a4143828a050c0f24ef588163acc1924ef386be0f5a772c0d31d913b8e25881611b293b4e1c980bd05c93b2e2838515192909e613c81828037006c0914ec9816a34da759c6c71d631aac65b4e9d82ce12c433c4d9d8166367233cc6410cf22d640c88d949ceb0e4c73a46d981f21b641dc46a180ea19543504e7f801a01f273ac0b70765019604180650bcd39c61828eb09cdb0a3c1ff80f49cc30c14711c0c9073a0f22709c0bf01f10f5e069839507ad384606083471b6502ae064839d0155380613a82929b3f2dd46348d9f176d377617582f909b9374e6c18b129b9b0c3c1858b1a96770fc42028b3a9b5b03ec46f42cd8ae20b326cfc0fb1c25366e1818ddc9307260c5a44d8587260e3c5584d7f872a034c04f4263834e06a41314d6f835a06a40564d3b874e374a689c5790715343e2ae81ba99d3007c0914ce585ce0bcc26f4cdd8ba237e25fdc57117f533062ac845c996f0d1472548df804e3302296c52d11bd2fae18b8bea85bb02cc16e4c9d816e367a32dc0250cb5326e05b8e1098170c5c6cd4c0982ba36120e3c17f038d301618b8d3a97ff00bc65b4bf7804a38025f3c0b71afd038e0f680e297bb0e4c74e40118c163b2a007c011001d2e7618b8d1284ff09fc0724b5d804e36b2580c15d19352a660128d6e945f120c76949eb83da3b22480c3171cc100b6135802c8e0f15544804485890a1c1a4f4c3051d65278e1258cdc93b318a468249c786020ae24dac1fb1ce926862ae8e22933f021c679499d8ae6343a4c8c55319d1249e03d89269307341c157496b8816233a4a9c0cf015d24fe31f86488a13158422b441f99ca13c20d2c41f092e3272048c31110bd01ee03d81a513b20c440488001004a26d468880b112a614244f18d9f080e24fc063899d051206940cf8093068201e407c88d18caa19aa284c0b10192142449f409193b202444da85110a2a27ac5f989e8812302444ec831111a2217c4f148d18162032449f89530a13024c284409193b201ec68a8090883b1b145ef41a385a20ada03dc9d900f625ac0b780918a2227aa03dc19f130605dc0ab841d0c82193465389c711a200a400086810cee068c089810f084e04f409f89e905a6328c02389b5012210c44f5817100f62672468c15713061074320864d1d2e0c444ec441d8342068c20e4509834a06841828509013603444934509834a067c32f865500ea01e40128023067226d44b582b91b7a11344f589e90a122762456c0c1115922c600386690ca601da42ac3f906be0c4c1eb47e9888e04922c9c2090b0d119e1888e5c851b102c752402b945e017c1888b0108160c940158a99160228bc068805f062237343624287969239fc267402b850e2c04517805f01922fdc1888bdf0d9a19c40158ee501621064049885501f2013c01f88d1032a22c2015c287160228bc02f831101922fdc5ef802b0d8e1b145ff86ab0d2e0e8c6c18bdd05aa0b446028be7083200bc23387190646302a143ca2f0092017c1438bf7060a0e7402881570b26302c2888c091be637c41468b5d173a2f9c32380fb02ee0a84017867f13211ca6056805d0046004a2c9c50700bd0a366f88ee2850f28bc5808311173a14446048df31a2a2d740ab80fb02ee0a1c33f814d041a2f7c362864500b2033c06c859b17fd0a1e1888e7080572c0420380d91de60eac1e58415071e0c44024899f13420c943f486c70d8a39b414c86450d7a23c402a805907b20a1c146817d0b2600ac394826c9de70c4419286c50c8a0154000802f17ce0b4442f8bdc9de319dc3404eef867a363a776c30d07e20c925a4c30d16910ed61c783b49dd70bec697c2a71a5d3ba60b784da9c3302cc70c44cf8166133a773c16f09bd37fe0598dfe9dcb03245fb840716013b8e5f38db917391a3633b868c9dc3144402f487f87660c34663887e9b7b0bfc6de4edf85a20ad26dfc3051b7d330666082ae9dbb0c445ef42db82ee0b6a76dc32b06cd37363228dcd00b1381e06c8e069b9b05dc5ce44f9848e3732279c4f905e613ca071cec901c638e26b8c2a5006e35c26f0c3131bc13b6604380949daf16442dc4ed58a92164426385b69da704bc27386f4891f150c2478ed183e615f2767c27903013b362aa84e09d971504248857c9d93151c0d941b98aba06e2763c62b0406) (ReplayFast.packedGroup 6 0x3b7a486c0c71d51108e1818b96827304e4211847c921303446cb490782b23c9a33dc31b06be36ac47e40eb81d6390a0a0c1b30cf60502371c56908361b8a46dc53b0a520d3a25dc4bb0849236671981a291af0e5c6628cf50ddd234e15182fd1bed233618185cf1c4123062048f328d0f0ccc04580688ccb15542c340a18cca1a1c050489984ee09c42d24883897237da43ec13f1b590d261a486f090c712e41818df68a73399c323426380c224fa0d5ca270339026620380251c9a0d1c01ec2d91ca100a66c48029128625cc487830b03aa074c0178181007a192432286b50d8a24045a4850708c6145c4bd898509e617cc4c3403d835206b46fe80551efe236a014c1d503a602640c08029128224240bb81ab1f0900a601480991b12218c01e863b04c614e44d189131266269c185802f1ed514e60ea81d30302362429c831102ee06ac72689628a7314e429a85290a76245448e886f8616393201ec86303aa074c04c818103920a4c01e8177121a24440b7815b0512233201ec1ab12b20a243d1803d11b106ae0d581a702de048c01d80430f4a346a431cd8910c614444e1486390d2144449140998052230443e80271b1202644a389090dbb0c2c0178db90c8e192432286ab0d6a1b141568e2f064902660ea81d3030200a4460887d004e056407d8d890dba241c0bb8099009e220a04cc1d303920a4c0eb81a9034e265406e80990512235c469822910dd02660d4898d1262034460588990132218a483c1d303920564460802910fa1b7414989110512233402781a9132a3c2c48348cd919a1e4c01e46dd83aa074c0c0863b02e2098c4958907123a101c36e492b82ee220e3c6803d117921f60ac8d8903aa074c0eb89451346244c0c081771106329c326868f10fa18ec0b880dd112121f64a281d30392069c149898905120674469810b10f923066c4851112a2270c49188699ef636e2035c4d508bd00a60d581a71f0221a4014816b0076048a014c86903aa074c0eb8029030218ec06e806b1282255c486892d02ee02cc06888b9809e218a035c8690c763624014817100d614444bf89c312463ddc49e463b818e265216ecca91dc501ae6c48869005205c47c1894312a2251c48480231b723a743264029929a23044348d11018e02c44638f8100520a8c0ea81d31b1200f401c81811d160ce449780fb05ba01ac49c89bf17d6247216ec0fb009a251c484892b054236e40308023127d01ae20380fb009a069c01182dd120e24d40bb82a11b72210c45c864700d6004a16ec5390a6a14a429d839300c20ecc36b8645195a18ec16e82a1122924be4a18979125e25cc4878061061632724a6c86902ae231c460815912f2055c460815910d234440638f81005224bc487831100c232744a148c190d2344406380b1118e3e044a08963125a101c1c98d4d00521b5c3228cad05ba2432434c869118214444cc48c1929a0a2443481d303920a4c0ea81a9034e0604288892312fe056c0bb88c111ae234c114891f809e21ba46dce9700aa034449748c183a6072414982a30a6a14a40d481a71a22230401e8f071d1521a67b9894d03a6072414981d511b6255c4b6816505122fcc0a5897d027e21a246dc94d03a6072414988db17e614544cb48db8512236a434c1a9034e229c027886891b70a8c0ea81d317e6060446d8427007a328a46dc15b10fa05dc28a891e90fb06a40d388bb11ae236c469804f09aa08a443e4f858a2225427b9c16f1ee52536288895117e614544a64f83884e328c151803c9f030a8c68d4f7f819e02bc1d1897a9efb03ec089c023022535be6b786c51db93dee3228f798d8a25aa7bbc0fb17d7008c5f54f758c9619b4146c0b3051935be3228cad0e3926560e981d7035206b405389951add3dce0d581a708a604a2441c1a9035a033c06880d91266220c4d44e5d8c8a1b1472e4f719a560eca7b7c3031be136260d581ad054a36222edc0c90bb53db636288ce91070e8c057487d910608ac43e403d807a346a68ac1711a293dae0308c9c8bb70e746b742638196176c0b882629ed3110c6cd4f678cce03ca7b1c5610a7911362268f629d633ac43344f6582be36527a1cf4305593d8e17e82b69ec3169c1dc4f5188220d42775c5cf09b11bb62ae81be87af133c1eb86650dd91b9e3c7810b0f311b9601180bf036201d2089c1b1022505860b08b58813b0d7c06983d7072a02d437286e70cba1ad47a8809c9c9f058c727409b9abe026a660c2a905d20bdc26e8cc109b513462e285d509a23baa72bc0b11cad17662e485d887f70fec02f4f5f840202527aec53708b9027e04d809f001a0b8c0a94f5b890624026bbc3ed1aed3d66666853706a93d5e4ca80ac9d2308340a6471d81a21c74748427b84f6179a43bc1b110ed3d5618583249ea3001c6f0440f9ea232da1fdc02b081e0fec57c40a1814200340a9491781a627d248ac915122e14f27a9c30f14c13d466d78b9c9e9f0b4c1634f4d8b7e14f2104c20901293d2e13b84f68d370c5c191869a9e93069c0d581229e57033c7954f479962161c2aa83c89c9f083c727800d01353d163148dd89e0f0f042f2452b8a4214ac2b78f069e871abc32b807e9e8300cc1654d919b22360a202c4050db93cfe2b784f287630e3c1d84f3d8cfe053a79dc56d0ade18da79cc6490d6a2e7279bcb790e36)))) (q (q (ReplayFast.packedGroup 6 0x332c72245938aaa164a098c131008d346e2ab8dd683fb155c0fe81bc811f023c73d46958dd61a52073c32b01cd2fc66f9830508a636f45f883c11dcd341e1dd834e8d87013425983150d85326e0308c9a895f12bc18e86c292af05744ab492f805e24ba654cca91d0133e633f8d9485bb05dc16e8db899eb0aa417b8cc099e316946974ce383b2052a660c2a305d2137422f4cab84e60a6a64ec2770c4a0a6a297c52f06a519463228650981703046714c079e2e2dea600c2e905ee137a3a9c75300412ff61778eaa84db13a41364bf989223b42583c30709ad2a465488bf9160e02d454f4a9197aa2a4405b8af097f3030c05e8a7097eb031402f45af85d20bd41e2445b9e820b1c190845a8b5b16b469f830e8b5b16bc2d68c2897d735c423d40a7814e03725f2c42709162f92053cf57014d2f963c3848d1039085e138821697c3148c10b41358a2213fc6104131826a04c25ecc1331cbd2f4e7778de31bc12e6e57a88fc9187341c4614b998166034438f8f668cf703641fa838f0cf52e5e0138090971b03046bd48b181b238244588938971703642144b8986221aa435686450d2e1b246cb88fd07a20c9208dc11b0b7504c6098802097070eec1a8485f8a86122c2be403d867a00f442f4b8182660622549c40715262f7a5bcc3bf04a6178a2a3c5471c722dc670d871096cf2d9c6f585cb088613625b3c4db09ba110c21c8f4c96b710c42168c2696a3148c2614b49973a36bc342405b80b632a40a6409d86260272540cb551502083c5a544218842040a1efc3df1c4d2cee68f8a7095fb0c3c6ab8a7a95f303640688abe95b7126c67642c3933a0084161808f06d92b560858422950f379456d4a7f862235ba516c001012128a66cb8bed1ea9289e25c83231bb5286e17f8ede93ab0be475f49c3874e0e946b345bd865e0cb405645bb83f206e228dc5bb0a3616f24dfcaef041e29fa4d3c2f105e616924cdc02f13332d245f68dfc91b30bfc46c499785a200cc02341ef8862108a075c1ef01d526561518cc0931b144479a49878a223b2a4c2c407167524760ac8eae820310fc080427f860e24720f9c32319f100460f980108107020c13f4945811a2512045c08b1c3d2526014894892ff00a44ea497d809a36024bcc15d1b0d25b603080bb10b5259e0688403067a0e4c6a58e511dfe1b5a187c30f00bd2596049838a875b10046a6430f875a2f6418782fd12ca3b7c1a5834d1336266401981a305a214b46b182bd12cd0c3e4b283ad17b22bf45fa830f0d8e34ac06082d11d160ce4019830117ea363c4a3831f058e0cac4bc430f92ca25f41878c070e3625b24becbdf15f925ee2f784f092f33b7c0d189738abe0d4a4b6c5151801259e2838c0692cb259457e467982b219e24b2cbe50616102c1928a2d0d8a19144b28be492c73acc4b543ad804a0eb4283851517ca258c60343ad945a141c6038311075a0c94362864512cb36e45cd43ad875a0c4428b802b079a0fdc4a343cd805e17cc19184f709e205d42318dd4875b0fb401782a109c60c4402484ad17363a5c32386490d561aec35a82ad075a23f41ad83cd0a2e2f4a49ac311126918f6150863c92c71c6c60042db8002001416d494780be141c4a3495985aa34924a3cbfd15f2017c514851517f21c6c5f0896b128e1b1225dc4391ed1040608084750975251e322894692a3107c0c0494d851e00aa4a3cdb9173114de17984d68a4b14dc292835288530c742144035806a36da4a2c3df1b6d250e4a18c350a2630f24a1c50f0a1630e24a0ccf111f914c62ac853108bd06ae0bb81ab1d2d24e61fc8ea48847108c5bc4933818238da488c0db1b4232ac6cb44239712108c5c1893317023bb43638d2b12722d9c4888b71128234440b88b5b12722d9c4998b8108462e0c6d28edf06722b540618d8e9223108c5c18911126a286a4a0c6c71a5624cc5c084231cae2e0a487c1a305a200cc296890e9267108c5c18933150e0a1c56a493988463c845c1493392662e2249ac3f7064a2bd45ce4933873a108c5c18da50a0e2b545c58a1b1be230145b846e181b20fc41c783b30dae1b8432286711d1a0162498c9c71a2213541e444238846398a441c4bd05e600cc76f88d906560b1a2b5c0010182001c6a0442395aa108c4418b8100060004488856b150e327450d456b9b4a15ac02888831702031c49a456b91062e042118003000200144888da502ae013c5a88ad5143632740bb8e97150e191c1d1867f0ad605340a78b8b041a12b47498cb49107108c0128b6705463694441893316f1140e2058052884724c45c0893d16f22b544a08b5b1286013c06489390a062e34211828916b62a1c205833900c22514334865301263c6a281cda50a0638845c5494581ea034450d49399b4a259c4b285c50b9e17546978938928725142e78942928b369437d8943971a145c5bc4941927a02fc5ad493d82e2231a49ccb8d1106140c5c5493195aa2de4498817116a22d6c488840714360a240608e130cd2199c32986451d863502498cb79080e24c449a80c7150e018450d8093193524d65bc8b5b0182101c6d2828901260d0436c85a71c4224ce2838b8a92633694028471d9d9219a4333865d0c8a1c72497c645197124b63548d8292573a2c491cd4311a524760b889158ba23882488ca1b06222de2487c1a31b16) (q (ReplayFast.packedGroup 6 0x2ca632e867f1c9d2af6107809e93bf07fc65549dd8fe20ddc3f349958e720e0c3f840ed9e5e37fc0768da092f733ac26b465b890e12243c34137826e11fa268c55d024d08be17a82e9003a0a942688b29189608bc63d8a5512f6013c32d802b05320a243a880b5157202b41068bff1781196e754865a92f70a942688c4b14aa00bc18b8b2905d201444bd88c7018e31ac7b58ab892f713441178c7b165200ac14c828902d21e4a32dcb7f05ba2f02117c4d1165208bc0b8804f00560a641448994845f1344594822f00560a64144879302b62f02117c2e900a213444ee89df16522af449e80c712f631ac55c84270cb6034452a411b809e1f243a8822f0452046c3da4bb5898e1f6a5c8c7830922207255ec4d10546308a4f7c9ef0f26089c3da49ef844608843c74995817e1d422e2c7df0e6e0dec3eb44d18a0e27bc288851500520bdc17a82e905520a8c17784d1161e30e461f8c3d14fa2e44015829902ca0a243c98c8d0fa5134628389ef0a2200a417b82f505d20aa417782a50b8a2c746308a7d172200ac14c899502ca0a2455e8bb51ba2134402780fb084e1f843a8823b1985171628885070b8a2e447468c989723141c4f78515005229f40158299150e0a243e98b910846010c0b787791803065c3c94b918052141c4f78a7d053200ac28a8a8705121f4c17b82f505d20aa41778c011722322c646cabd009e37442688495045e167c6b64c8b85ee0ba426d87930942065c3bc4c0185ee0ba42238ee8950f2d045438b468b8b0c2c2e28c8b18022af477b8b32957b00a428389ef14fa0a64015851505ee0bd4177801d05121f4c0278751016a030c55e8c8d190e02b4184859f160e12546b64c018616144428382f705de3002645c5c50616141c4f7851100520bdc177899518032d1464c8c8b14d22f7c75f86c4932b0bdc1748a7d09b600ac14c842702ca1e4c1448c0115dd171628389ef0a22145401482f705d20aa415382ef132a326464b8dd11d0233ac2e284dc932b041428389ef00520bdc17482a905de3a346e88e81132a38842218d589d1b144417b82ef168a29a475f8f789d03009c28389ef00520bdc15482ef1ba2109c15786ad0d920ba417782f509a23d541f6804f078d27be17b82ef13dd1d36398874d00da1e3a4f7c90513dd39ee15282a305ad399e3f5837106fe398e3f38ebd0e7129d605c8a749cbf1fe472e87fe94eb009453a4e5d854e0a941c183770e763a1c3fb4e5785460d4272ac55908ad39361af83ef1009391e723880b06ea1d12723c37307021cf2117c7510f9208bc3f04cfd839e33f2721c0331e9d38de1ce8f6e9c670e4c05d83ac866f0d4419b4e27862600bc06c80551c3f380c69b409d87f202720d6c1ad00ce3a5270dc1cd03763a62707c13b19ae13c2704ce55153138063158d1e9bd70e8474a4de39aae28ea6edc1d908fa107a6ebcd2505fe0ada6c9c03f09511bf618d838f12f11bd61678d928387106c37e851f03861bd26eac5970aa218742ef485f83da217a6ddc2731a5936de0b58d109b5f2c8c2888b3c9b5b157c7ac46958f5e18343d641b383661a5421b4dab839a36ea6b2c4d51ac9369612b811a9b3307dc12482929b1f0e5c1e34d8b80e601bc39a4d879742303416e8b608eb71d2c3a7810b0eb536060fb8249052935c648486511bfd34066808e00827713c409d84f69adf0bfc22984da827304e423e82a9004135b625c84f096b730a45ad8b62885716fc26b41ef885607ba6abc17702fa2eaa13ec27d0439353638d8ab69a971444187442585fa3b7c1a5834d034600cc16882f107360acc6c4852d0a790be628a8ac2858b0bf416a8e6f056a10ec224834b1ac617641e342b38ae615c4162401785fa0e641cd8d6705660d3417882f91ac611b421280170591350e29985230b46366269fcd63069634e472340e5839e072c07240a58396073c05280e089770e6417884ba9a4b383c5134cfb83ee07fc093424b84960142600c0fb0336237a53ec2f705d205c42eb84dc92f7175c0b88c0088970bdc15482a705de112c24a897b0a7929ee2ad834e94f316fc2e58d2e94ef0d643e945d78b8e175c6974a7580c20e4c1a38d830d521abc6568657198e35b2539c30500a129c609784eb0de929be13a80e494db0c4402a8bed1db929ae1d180a890ff0fc41c7887e945b0c0448749d58646251a494c3230d52275449449f182ea17a427b492d80660b4c02345f58c4a17d223bc477061e056c5754477941e2bac0ac8ad7164a24b4585895908ed24b6188817713d22cbc4968a2d1d0124b64f48e5d165d24a635486ad0e321a4636483ed1ea911de28a8b3c886738f457441c594da29d43488a75038a05642198a6a838b071453a4037806e11dc16441c5838a1a4628a8a78838b07145358a750867141c2888a7d1bca29ea0e2ca75125a29f40e2871b14e50ca62138dc4838b1a4453d81c517e629c20e2c9f1004e0c2c150869114f60c1c4968a7d097224a4024802f038a0ab41578427086632ec0b88a6d14de03ec6dc81770c8e192433a867f00261ad46ca814d06520afc25b86e319f606aa496c50714e91a462888a748103020404a444d85aa1132133cebf125907163548b891d7e0c8c53b419f833e099c34881c49a3f080c2c24ccb840618bc33241c58a9a08d40d941c1838207142a682350bfa) (ReplayFast.packedGroup 6 0x15541aa44d1803e1564268424d849a33223c6c2f705de09cc7a54773821a2da23a6c4c70f311cce03887548c1f011411782f50546007414c860f1d6e090412880ad0e660a6c1018e810a1e2c2c0598aa48e670bdc15182ef04e609dc27b81470f6217ec3d7460f808a08bc17b82a905460bbc152860f05360764139827709ee051c23f87b10f5613942878c3a8c1f0a6430782e90dcf094c028460f8532231c30746d18da21e72307c22f0406106430746d18c161e6a353c273030117de1f08cd489df2f945c8429585d20a8c1528c0b1d522d8c5d18a35181e0b7461441878ab60d52022c22f05463acc02285171839011602282f705d213740c38171053101160c382951bb6061c0228197032232ac3c64295830e3b1c0c382510da2011409e84d517f608bc17b82e90552007c17782a5094e0a5423f8e4104e63c8c6c081c919f6373c2fb84ef104217fc40e44ef85460a9c0858b63068229ec27745f78f8617fc3e344ef8ffe17fc4014295808a04f426a8bfb030e094417b82e905520bbc15282770b2e32846c08295039208046e78da703221e8439980710f51061e0c38045027a08bc15185f70d4e1b9c3a68cc30ade325c0c885050bae13543d184ef136d1d362b685f70546364c0c386e7045e0bdc17485bb09ad1b9e2fb8eb3045e0a8c4d789ad0bae11f464b46a7830e300402245f7830e011409e82a30d4e1e4c2fb86e71ab205940ad8b4a8dcf007c3f445f7830e1a9c3c98eb3054617da353c187008a08bc17b82e905520a8c0b781910f46013c35387b50dce135c64b85530b761172373c2f50546007426a84f906121f6c3e4810b15011a9e11782f705520bbc0d38ec1192e330c26a8e8d0ade374234ac6e7020e04243df45bb8fa6127464b4585893a1fca23ec2f705d20aa415184dd09ae05b475243dd86e620120c3c19b0089046e00f8447024d01160c380450aa215b417b82e905520a8c15382ef1962376468281c9040e1cbc6e78775069e1612022c3dd030e046c23e822f05ee0ba415482a50b761a5465084db094e12946d2861705460a9c3e1861b102a011424d87fe808b01c402287448d2b08bc3a68cc28b771d341178cc3030e11f415182a70ade165c4d28cea87bb1d343bc8187045e0f746b68cc287bb1d340c38779023608bc1408df907ba35b43ef43dd85460a9c30a87d907ba1f5c1b987d50937156c68341878e9a11f41178d570e9a1a9c117411b8e9a046c3bc81930ee5046e3a6847d045e046c48987a3030e16ec34a4187845e181c3d8856f05ee0bbc2eb81d3030e13d430b849b0f59244e08d874d045e0bdc15182ef19a6244c661856d0bae13dc4b78179136d244e151856f0bae25bc0bb89129b2726942eb4cd388fa0a8c669814682371d3423e822f0236355e64b85bb85ee0ba424f84d6828f378c6ab8179143d046e117874d023606a42cf86f30b3a077469785511985046e0a385bb045e1d34151811b1b263564578828f0f25364e4f7828b0f91046e117811b045e145c02f4d6d840e32c208dc28b023535665c9815916a925c630b879a828f11f40a38447003e25c40b78d0f02512e9e30b875c92f70a2c1478af092e3111c17b82e909ad1d3623e82f705ea0ba41538ba703fe1d344b8829503ba074c13b827112f5334e17b82e905de13d424b84d692e3334c23e8ba70e9a25c412081ff05ee0bd417482a70536074c13b897b8b4a25ea669c22f05460bbc2b8856f1ada14144dc497185ee0ba426e474d974e07fc23e822f19a60a54129824d04a23abc17b82e90546136c22384a1092e25c42eb896f12b605646c9874c92e30a8c2b7895d12e205646ac4eaf85ee0ba424f84da99a7074c0ee8cd2974f3abc3c58ba7045e17fc7638786934b00a44d24eaf9d5e2e9c151856f04ee0a542eb825112de3d244ad81590ee13abe5d38ddb83a20724669c5d705312e9e5d3822e993b0dec3974ba78f12182c2fd87870f1613ae1018c9c88fb08bc275847d174e080c0ff8bfd9e0e1e225d3c22f192e3abc353c7790c221e2223ec4eb08fa3acc15189ad135e08bc17b82e905520bbc6e785d717ae0a2c2828c3709e2165c3538da7174e1de43da87d5040a01c439b4ba783fe08043ba877d00e21cba2c2c0710ef913ae23e858509d517de5eb815b174d16161178eb3054626b44d785d717ae0a2c17782e905520bdc6e78cd30b0a1f7c2828cc30c2a30dc2cb87d91bb617dc6d383dd0faa0dcc3eb45859d660a8c11782f705de3c8c27a8505186d13ae23e822f05ee0ba42c284dd09ae325c14d81d91d861e14151827304ee1dcc3c58bfd09d6378a23ec2a9054a33b423e81cd1dfe1e2411785851e0f182c3c34eff88c63acc15189ad135e08bc2eb8eff17ae0a2c7684eff85520a942b8847d0bae1b460e686d09da30aa415287dd19da1de2765c3dd06cd206e411848b1035376e17b82a905de0a946ed4ec3823a052a759c513045d3abe10385849d5715bc2cb8d2e8d2b1a543d14ea58aa61172749c7ad0c161eba2c2c2f705d2334c2c2855309ad3a3611786a71d82393a44cc2f705ea080c44c82968c1f183c40a860b102d3a063af860b0eb9183e30786151051393e2cb8cc29b431ef430487c69ab31e7c2ff879a9987330c30386171055330e3f185ff0fbd325e64687e10c161f7a646c6170c2220a2645c6171029))) (q (ReplayFast.packedGroup 6 0x36c0e245ad9bb21612037c5ad0e6a1d3c03787b88b5b01cc3aa80710e59164e11785930b59183e3cd818b0f0d180e1c087468bfb0bdc17a81dd04e233c22ddc2a3054e1c022d6c5ff0bf620a22c9c22f035e164c2fd88008b270d1402244a3835e1f9214ac22f191a16ec3f9835903fb066c3c441af85460a9c3d1410985460a9c2b1835680e7362c3dc806d0e7501161518109016206bc2518603008a1864039835103f901ce117804500e6042430185fd0f8a0a540368746852b06bc02286030f8a04242c9875880e704240d786030c1e1ed403680730e6e164c3ea40458946183c1178045052a14d62938732808b01140d7856d05520a9c29a8045077606bc4ec86030212183c11780b1054625ec4264295808a180c0d7810901620bd417483c50f7a164c036873e808b06bc2a881090162011417b82e905de178c2ee8d350529128e301860f0ec218443da87e1035e04240588045045e0aa415182a70c3216b41308cd10aaa128a3b0c1af021202c402282f505d215442cb8eab0bba184e0e48f468c2308bc30881090c0606bc30985930f8a1d6603988008c27180c08485bb0c25186617a82e905460a9c3d183c88c271d1c03687c48c0737640d7460185460a9c1aa41af845e183c0d78c96837b07e40de45f785ea007405685f7015106be084822f035e180c30080b105d20a8c028825712f518060d3855d1d560424058860f008a08bc17487e30c021f6402882570bc634241dd873707021f52303c55b05460a9c1a746038c1e1ea43da860305460d443ea838106e61cdc75e87d68c0708bc022860f0212181c30187e30c021f641dd84a28c0f0a8c28789b08c07165c2b78d2f0ab6128e03987d483fb200c03987c6835f0424307822f0fbe181c0fe83bb0ffe06bc11781090c1e1f7c30383bb0ffe128c03787448947157405882e903f6342475481bc83fb0a8c1538a7b008a178c08480b105d207f412b805083fb1ffc0d7c0730f850426307822f035e128c08481fd192e0efc30186078c362052301c22f0c2e04222c2cc97045d142615482a30a1107f60fe8109094606bc022822f0c260efc6ea85278c36181c40c41fd821208bc3ac81fd0c2216120fec52703fa149c08484a3035e183c022822f192e08bc1df82590aba337c30145278c1e08bc2938c970a4e042425181af045e0efc304c61b1915180e30488190c062052304c6190c1220aa293c6130a4e06bc25183bf021208bc6b6861b0f011d662b684a305520a9c29ac5d9039232c2293c6130aa206bc25183bf0a4e109c0848045045e0a8c3ac853512b6177c12d86948eb315442b682a905460a9c2ec8d2f1baa16746d0810b16aa08843e686090fa1184e30987f30eb20d643c4475983360422309c1090b77184411745278212128c0d78045045e149c15482a3077e16ec79888110c3220722ddc7590c362042293c109045e149c308881e8a4f08bc02281090eb23232084c60f008a08bc15482a30a4e042422f829d0ab216ea084c60f02121f6a298c3810e6d042629384a3035e183c022822f054614c43f08c97098e2da43098779021604243da87730f25184e3078a768a630efc3ec86050c2a1f8c3ef80cb1ba9149e0d7801f0a62184c293825904b604a2309c6130a4f183c298822f192e149c6ec89128a4f007c2934613894606bc3078045045e0efc3ec86050c2a1f8c6ea87de8a63128c0d7860f008a08bc2988613077e15642ef87d90b2e1cce30287e28c27183c022822f054616ec4a14531835e032c251c1af0c1e0114117801f0c26128c3f085e304b2096c2988123025215644c887e88a63183c25187e1008a178c12d879304b21ed415185310fb6043439944a38c1e011411782a312e2128c14e87db16b616ac61a8483091a3b42251c2a3045e01144b887bf0b5a183c3b087590fb6128c3bc810b02122a02251c4a30fa51d8611785a70ec12a063c982550f6925c611785a70c1e325c2d38dd90c1e01141518943122708bc00f85bb0fa6128c0934613845e184430947bf96d216ac5b147af854e0a947654613835e183c022822f003e184c3d785e304b2096c3df81290ab21fa672785dc8f7f01142f1825b045e25c4151873302ce3a9a399c2a30e662da23d7c613045e1d863078c968ebf158422f4613835e184c3af85850ec21dce12a8ec08ec316143b087c5008a1d6440f82a30f12042c5b187730b260d04400477385460a9c3b98555069d1dce3a3807110011d6615482a30eb1161602282a905461dcc2a9858508ad1dce00f8dd9024e1d861ac87f28ebf184c0cc879c8eb3154c22f4613845e181c309473382ba2d2a309c1af008a178c12c825b003e154430681290bba165c151879f0f8e208426487728c1b0aa4151845708be127c67441af8c1e011411787510c1a1ebc3ae81af0c2618243af87610aa2165c2ee41af8f5e1d740d78dd90e9d06be3ac87af0eba183415182a70f7e1cb40d7875f0aa20d5c39941af835e1ebc3ae860d0c1e1d44022822f05520a8c15385a70bfa16b43b0826119a2155439947bf8f5e1d743078751045e2764308875e8f5f183c3a887a98c2e08ba306c60f0ea208bc5d3860f0ea208bc306861b0eb1183630787510c1a276439683bb0eaa0bd417482a7054a3d1c0e7836b06ea1d5a306c22f05ea0ba415182a70ebe0f24306875d0f47) (q (ReplayFast.packedGroup 6 0xbbc04683e50fce00b43f787f50fd60f3c17b82ef09e21394638840b167100b63fa87eb011a1f9c1e782f505de0f943f982f705d2006423c84930fda135c2638c6f08162cda00cc9dd0fd5004600881390fe201b400c81f503da1ce43db85bb1a621f9404383730fcd00663f887f50bfe08bc126801f0032007401687d30c5a07fc3f985410b1e15f438787110d3a1c8c36a8d0b0f4a09cc149821f0b7216dc26587950482093c3e5875304d602ec109402d8fe21fd42ff822f049a0aa415382850c66151438787110e2e1be434e87230d26190c016821f014a1f2c0d4859d01c21edc2ae853d03ba1bca070c0a50f96167410f87f505ee007c00c82ef003a08cc11887530f2a0efc27c8d6509ee1e943f6813714e21fba052c22104461edc6d28794805b09a42ff8291032606643d287951b4a13e43db87cb13d616540168211042617ac48e8d5f099d01b600881390fe2093400f8019003a081c2fc861f0c4e1fcc3e9854103e215f438787170d3a190c11b81cf039607e410287b70e7208d4075806d0ece1d4c1f080a501c21f2c04b859104ca084a126c2a9054a12042438ced0fdd08de008803f02721fc400882070c4e1f4c0f8861f0bf21ce412687e5086e08dc09c87f10022081c30f87f30a82189c3e981f10bf212042be87170c861c4436a870f0d3a0fb415482a70abe33443e58591044a3b5c132821301d6394a21bc7f30a820bdc17482a905460a9467687ef090e15f438787150df21bac21b87ed0abe333422e811d09b910de15282a919da1fbc2638a2f086e1e940828f24849b1ce41c087f0846f0aa415284a51942064c3d24207845e185c3e981ff19b104e609c87f50c46041c3d587f28273004410381390fe618a46584139802205043f784e507da169c08385fb0b1e127c31787ed0fa6131c2a4848304d23914393872b0da61b5438284370b6e16d428c8027046e00f2008c77b00221fc409c87f3020e18bc238413980221fc44ec873909463d1403887b680231dec00f85750922004425587ed02721fcc242822f0c2e17fc3e987f504ee09343db812715a912162fc861f091e1fd423c870f090a1fba09cc7ed09220bdc17485a7020e131c26b81390c4e11c60cd87d282731fd423c81390fde139464a4011802208bc08386170bfe1fcc3e987f50ab209dc75583af83920a6a008c77b0aea17e43da87d30c5a189c3f987f50a8200442c7870f0e221c8c36a8d0b0f4a09cc3f9801f003200743dc85b7098a132c3ca804f08e21d4c2af83af0fc911c615482a308ae12a40c0847103091ee600c821f1a5a011a3dac19b0ef515162be854509361f923d6c3730702398a3d5c5511d56072475d47a9834e157429e479184621e423d1c1d11a1d1e86046860706f11e763eb83710fa9182615482a504da17ac3d084e309ca327c3e045358c121f6430a87de8a4f14d429387d887bb05a423b437d86fe397c75e837d07b91e4e0e881dd0525126e15182a709351e362ad87728f03156c755477385460a9c1e0835688f30aa4152813908f1139e27484e68edb261c4c68c7286df0f2c1e983cf0eda0dbc40644858df213942424761898e20023afc1210e6d1d6617b82e909ae315c26e474f8e9a042c26387c48e9b131c3c4413985ee0064177801d054a04ec09c84f08e7f1e3c071879a8e7b121c3cd473785520a8c3af473385520a9c0d38f62814b0f8405246f18ada15bc319460d903a1d041bd88068beb206c2a9c483090e207224fc49f0aa505e60be8179144104de15482a5026d0dfe72f85f507020dfc40a45f58e7e17d43a2437986f21cf4306873a86f31bc430683790ff11bc6402837f0fed1b0e04683e987d21b0c402838310150fa639f874506ee1cf2046c2f5054e0bbc152836706d602341f4436f854e0a94046836e8da30a9c15283668a9b15342a087c28d870dec1bc88148c1b0dd41b8873e852b0a5408387e08b27041c2c9882c8aa70bdc17482a9054618342a9811d09ba115a34ac4c90e9a1e72264c4cb0992207a30ccc05191d0f461e8880e89cf139c413460f89ca1eaa306c2a905463a922fec2770bf914d61f685348c17154c30645f586fa3972215c4bd085516b60ad8e488b0f0a8436145859ee62fc2295c3071dcd116e019845a8a470c4c779418b8126062a275c62d16f111fe2a88e00806f0c8401b41078b4e041a1e6c31707990bb61768882809b01344834359804a3d0a14bc0b712cd09c617e893083d703046a041e78822235a04cc0c1013106ce2b6852a8317009478c414185520a9456d412d8c1e1eb2083c22f0c1608bc0d9810703163a4a083c1b30b0a08bc2c981eb04ee0a6c0fb87c30a9a0a941548ca1104607fc5fe812d04021d1432d81e70532087c0a0810704e1062e0d98585045e164c0f58277053607dc3e182010e8a07fc5fe818b04e31b4475b822b80da1d720f5c60b105506ce2c282030ada164c15482a503d6226414b81d303b209dc138878d1a5e37643e387d108fe14fc2a9822b0fea0d640d941eb8b0a080c2c982f705de087c2758e7b06b2126424e8dd90b0e14fc29181b304ee17d465584f4821b1a543c18775021a1dc20d9c78b104e20843e384c703d6042c0d944eb8b261fd427585858b0a0a542d687b50a9a08bc3e98e7b06b2127424084990ef21f6c3ee810b025a131c28286f08c23) (ReplayFast.packedGroup 6 0x20a41bd874682671d843fd40bb898e1d02039c0bb00e601ac0f881ed0266041a0f8c041002102ee03580730c4a080c13b80ba83db07b441441bb85460812099c62706fd01ce0358593026618bc008804300e601040dd804f068a1e5c0cb877c83db180c400407385ea01ac17480b1079204cc028841300e636640ed827503d901ce008804100e504ce0088041026506ee3ae872d07021d52099c13306fd06660e78d44826701ac2c982a3054a04cc2bf82d6826701ac0218199040615b417b82f5003e07c414981bb021a049c09985a51a5e25fc014869512be093c118413385d204ca0ddc2f705d211f40d9c49d09ad06662b682f705ea069c2ab8d2f0b4a08fc68d418785520a942fa8ced09dd04e615382a506fa397c1bf881506e23a1c40540a785520a8c72a40a58f3a1f62036c49d002101ae03680a5033201ac293822e80d702940368011008201ac2e787a080d7004403680a5033204e4021806b0aa2043477c811b0b82029a086c2a90546127422b406b814a01b40cc8139031e04340c38ec100d604b6027812c831f06a42ce811a821b06640528f3b00da04e40c380110552007c153825b04b217442e1860b0252074c0ea897f0302010c0c7810d12ad06660c38253053218ac052806d002201043614187814a0a8c1538199030e16ba0ccc0110082029403687a0824b0dec3ab40a780821e82052c01d048608d409282570aba06ec0e880a50b3a06642e081cb039e01b40534199846a049412b8d0f045e08d47a2806d03ee330a092c12505d20142092c2350aba004402087731d8a18b431482331d8a18b411a83bf04b2004415182a5049a06cc16b8043003e069c1288125089606140cc818e84a30964376424d834e1e8c53c4235846a090e1df80110086181c20c862d068a1f540cd877c846b004402082a3170601ba119c7d50a621f7a053c0a703da104a10cc2a3054a0b5c02184a6823715b42a88d2e80db0ba408d823300da08642758050843301b4141861f0466046c2b78597014a007411a821f025a178c10c83bf0bcd08d6036861f0b2e08cc2b780a5048609342fb8234849b01b430f8ec4848701b430f822f02360c3c286805e80db0044021806c825b27bc3e487910f6501b63d5806d025a08bc11982e90dce14d2096c21f046615bc2cb80a5023633a411b810d0426120415482a70bf218742e1873f12ae25fa036c06d0ab608cc15282a902363754109856f0b2e02946748237094e3284096406d84660a94154811b1baa084c2b78597014a33a411b84a719423aac2ef897f0c4201b211bc2a905463cc211ac27d04b908ce02782350466187430f8011046e156c020837e846f187c08d859705ea0ba415182a70bca0d541e242358466187430f856f00220aa415182a70b86174c02088db068a1cec3ff83830ff108ce08d859705ea0ba411985511baa3aac2ee825b0c2508ce117811b0ade165c05280110082010c11a825104b614d411988c900e508d62cb85df09a205ca08dc0110086046a119c75d0c2e1d4208dc01105460a9408d878103ae072467980411d76236c1dd83e882370044020856f0b2e029408d823300321354014897502b21e5c3c780710e6108ce08d856f0b2e0294086804f046301cc3ad411b8ade165c052821302360bdc17482a905de088c53c85d71b9e08bc28b8b7500be0d1c14582990fa9088e014895e842739ec008421185ea0bbc2f883e483fb07f43f042079aba017a102c29d0a1233a20ffc0c71a2904ce1208132825b0df409641f9833630020fac74b03361d420f8c1d30bf907b617a82a705de0a94796418383fe336c08e8ce2810b021441441398a6a18dc1174137826e20641e8876e826f04dc3b583cf0ed104de1e983d5100904ce121805081df0bd4177808d07c903ae2558137094903863a6878281770a6c14a40a585520a9c3d4408589961e6a036c085031d00b62a081f116e215f200cc5591d55004600c87d300221fac17b82ef0c3608bc01686350fea18dc134819b032606643bd87a50f2a050407084f91b4a13c43e587b717b2165405281e90ece17ac07786a4805b00b4036801900221fac3e9861b045e18e479d82a9054e066c0c9877b0f4a0a045c085ef0a7a155473387e480db006400887eb0fa6186c11786390fe60ba417b819b0ef6127c3f684d7098e25fa016c02d00321f4c00887eb0c3608bc79d82a9054e3aac53c85c30aba1edc036822100d73b84187402d80221fac00c87d30c3608bc30e87f105520a8c15281a7035207240ea85290f6e1f2c0cd8193033208843bd87a50f2a093465080e3020a052c03584a4803300443f58019017609dc31083af005902ee00c87f500221fac302822f0c561fc417b82ef01761e9427b84e9032206343bd8795049a04dc6d287ef0f6e04bc71c870f0df21c8c234851d04d902ee00c80110fd6181411780eb0c5602ea075c2e904a6094402840e185520a9427184e5193e1fba05dcdbb132900b63108eab045e154430a87f0803300643f98107005a0a9c15280bb0be60d9a05dc7f3020e00443f5802d01761e9407086250fe20a941548ca10fde121c13b856f0306075409984a914fa1db2070c7f3020e189413b8d2d132902ee3f98107005a189400887eb132a00fc0c8877a80db167c3e540198fe6041c016862500220062016c01105ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b617b82e909b501460ab82e904b20142016c19702ae015c00882f705520a8c0e1806d014e00b429489ad198212847a4402d80da029c0e1815700ae004402285f9054600b42508187186a0a74042810509961f140b480e2805b01b40e1805705520a8c3c3802d08be1cdc2af87750efa01c4020872e805b029c3c484cb02120c3c00882a31366055c02285f905d233a4399858d005a092c3bc410980220a8c0538789099626cc0ab81bb00ae011415482a7047208b43ba87770ac21cdc668844b02121e2a053c15708c6015c008804505ee0aa415182a705de029c11b84a11e920064278878b09ca26e461d85c317b6058c5d5406d8386055c02b8011008a0bdc17482a309ba01b425089ad135e29e2036c2f705d2055c26e81ed00da3d240f8406d88c6004402282f705460bbc00c8a7909e201b43c541f180220a8c4ad815f12dd07b600880450ba20a8c4c4898b14f1070e32d81a18086015a0c3c561023e33d20a0c147194d03ae273860f0f61015e02b87e501d6015c3f28e670022011431787d3028211843da41418022011431487f30c4618bc3e982f705d2135c3f684c7030e05043da41878fea004417b82a305de1fbc278810989ca30ea075c7ad0fe1038606c8e728177004402282a3054e156c1ab85c11a5d015e15382a300ae0d52052c0bb0e8d015e2af855500ad01ce60a835f186101b627289b880d7004415189a480af395c00882a300ae01b40c389af00d501b602b8e57094a15c4035c011008a0a8c3f684c70fe6156c2e089a51a5d015e72b8011008a0bdc6e282a3054e0a9460a87f10fda122c61a80eb03ce0d9c78a8c308023015c021801080af01cc08482a5054e015c74381ed014a066c0d0405780e601ac14a81090c6a038410980570afe0ba417b806d09ae1bc415382a512fe34bc2f8836703da0de20d7c3f1145104260fe80e1042601ac039829500ae15fc2ba82e905ee01b426b82a3054e0bbc15283ed0c46042419c834f0822004424c84f1063206bc19286c70d8a1b2435586450d7e0ab41c2800100aa291c1af8a5e835f0a940d7410983e201ac039829500ae188c0d0821305ee01b417781090e721d1c3a487410e7612642c7854b067613c41028742821301cc0d0810906ea070a0d0c1fd054a1d8c0d083df0efe07b43be801100820dd439741a180d61e2403687830a9207f43b180730ef2084c14a80570afe17e415482a3054e004431a849919a208ac3c287770efe15a420d81a10b22089476a87210a3e0c9c11a41fd842601ac039829500ae15fc15182a703fa08cc11ac3550ef908ce0fe821300d601cc14a80570afe0a8c1538355021108c62f8836b03ae34ba0fec1fd0462070e0358073052a015c31183ed01c20ba417b806d09ae0a9c152833d03860d9c2088c5118ce29645cd8f5483870d0c19d833d01c2015c109848100da01ac03982950bf22034403880f0ace163c00885b509321c8440484e5038508c60fe833901c2084c0358073052a015c2bf82e905ee01b426b86f105ea0a9c152863507860cf44f08d2f0be20d9c117c7d703361dfa0fec33d064e0ce406780e1042601ac039829500ae15fc17482f700da135c37882ef03fa188c0088499008213c44bf8d2f0b1a0dd41a1872f0e861d243a0820589ca249c37141fd86b6038403582e905ee01b426b82f505de0a941e183e718a20d7c64041ed842601ac039829500ae15fc30040e183da03840368073176903860cd806d00d603820f6c06b00e607f202bc06d00d601cc14a80110c7218cc02087af0c1a07b4263821300da129c231801100d601cc14a86390c661ebc02083ed00ae00941028f550d8e1aac72382ac840b00440358073052a18e431987af00820ba417b806d09ae29447238db11201048e1858f5515ea0afa02bc01100d601cc14a86390c661ebc02083ed05d20bdc03684d7054a311c5238311119e1b1c36286ab0c8a048c72382ad0002064c02b41ed80d601cc14a8633002218e43d7804103d906be5928c6f024b311c6028a5080db01b4109806b00e60a5400880410942127431c87af0246066c1028786824701cc2e2406d842601ac039829500da18ca084c19b0fa9041e2af82f705d20aa4151801f09ba330466684a1024501ce035812500e60bd417482a3020e0f1c1a8410780d601cc0928109020e06bc3188277009e08bc15188c706a108be1528d2d033233cc1f441af835e01ca084c12500e601ac17b82f5003e0bbc40b822f1052155410180110cca1c1c76686250b1204244128789011a20b41f284f1093a1f14093836f09ca207c0858b86845f01ac0928817054e0a94118880d1d0e08ba118c12500d60ddc40b422f87061d1a115c2a7054a0f8c1b3410985ea0ba44f183c70211081664e877e824b01cc2dd806b00e6332c0088043008208ac083854d0bf2189c09287c70e6a1dd43e1858f17f20dec38787bb0e462514304826f0ec904960358073199600441158125008208bc1028744845f041c2fc82a3054a0b5c2408041054e38e438886d506aa0d442af83ab08221b4430684c70a350496035807319960044152822b0082087c11d8239033233cc092875d009e1e6a092c2a306a20ef4092872c84570a8c152804119960a9c414874706f620343d783671ea2164a102c2a3054e0d541a88563077a08ac3e141ed901a) (ReplayFast.packedGroup 6 0x1b2008c011008a00640358623005a007400f853f0ada015c17b82e9054601444d48c311a5e135c2f7849d186614046174051803e14fc028406b805a007400f853f003215b402b8011008a0ba415182a7054a01ac4d282d71a5e12742158c3108220d3c614833f100201b62a487fa80d700b400e801f0a7e006402b8011008a0bdc17482a30c6a03bc1018c3103661622016c01f0a7e00642b682a30022269469783cb00ae011417482a5005a0d7c16b8c15093a10aa016c01f0032015c15182a7054a00741b382d7101a12742a48806803f006402b8011008a0bdc17482a3054e0bbc152801d003e188c16b849d0932135c278802d07960d9c0358c1518760d7c40484e5101d01ae0168011008a006400f82f70c460bbc02b82a3054a0b5c24c84f100d60d7c60b84fd181900b600880450032007c17b862305de015c15182a505ae1264278857f054e01b4016834f082230cc27e8c1a805b00b400c805705460a9416b849d003a010403680a506ea04ca036c011008a006400f82f70c460bbc02b82a3054a0b5c24c84f105d2007424e84d707da305461d8c1f062a139c19286c511f628e2016c01100320bdc02b82a3054a0b5c174801d093a135c016806b8022011400c801f05ee188c177805705460a9416b849909e215fc00e856d05ea0a9c03583df06ce0dac69481d703be34bc2d2827901d6305c5868a3b184230ac5cd8edc80d7006402b82a3054a0b5c24e801d0109007e0d0801d0032015c008804505ee0ba41518071093a15fc26b808d00a201cc00f80a71862021400e806b05460a9c1b887010ec201b2053c2e905ee006402b8071003a127426b801105460a94053835f182a01ac1fc8b02814f0044022801900e215fc2b68057093a023402880731a5e163424c8481003a17e44068805100e20241f784c7083616d421a86a30e4101ce0d0801105460a940d389a31df226a44ad835f00e5014604680190ada004402282f5054633141088d2f00a226da046c0190ada004402282a7054a0d9c118808c80e339ec02b401f803a00642b680570022011417b82e90546007c152849d0afe135c0938d2f042201c45b48b5f16ca0d7c042c80d098e201a038c011008a00642b6857f1a5e084402b849d05460a9c039835500e101ce3dd880702161dfa038c2e905ee007426b801105460a94036874f00e501b640883710ff5014600e801900ae004417b82e9054607242948589093a135c27f89b0803b006402b8011008a0bdc15182ef0c3a014424c84f1003a074c0ea89b7031203aa00ec01900ae014424c855109c2004402286290c3a0234077818f0c5615b417a82a905460a9c00e811b0b8602ec2e0837900da03ac0418137015e30945508947017a07d474f812c80db0044022801905ee1874177805700a212642788629011a03bc15182a51856305c7268c3280a3004402280190c52187404685510ada01442c48379039202ea035c817098e204200cc05705ee0ba415182a500da01c400c84d7092a0b5a00cc07100d6004402286390032015c0208743104601ac0388011008a18cc3d7837b101101c6035806d003207b403887dd010a069c0d487c104421f3a042c01900e20214409806d002201142e582f505460bbc53c8eab0ae634844138809079e26aa042c01900e2208c0368011008a0a8c24d89a50ffa29e42b98373101101c60368011008a0a8c2b889a514f101ae008804500d601b42e885cf0c5a1e4c0388a7880d701b417b82e909ba0214027806a810b07dc17b82e909ba09243ac406f980a2d92036c01900da0a9400882a3181a011417b8b051466240460286b91836193c1e68857184101b62888011054600b660f82a3054a004460a804505ee2c2c51c8c050a0e30c41e68c3a803300b4053801105460064037846300ae307c10c8011054630d44d981a700ae011439b844b1d5900b601682f705d2137403782e905ee00b426b81211bd201bc12a8d14805b01bc0d3846300220114151802d0386174453c81d1135e06e4223810700d900b603781a70aba3aac00c802d08c6004417b82a305de029c2788c35187602143af81079b4a129a042c4e50f3d01c6151808480df041c03782f705d201c402784dc80e301bc3c6802d00ae013c038878e820f01bc027846300320a8c00880a7186a0424253802d00ae33a43c78237020e01c63cb807100821cc2084c019054600440538c3500de00b402b80450bf21284027879b0f321e3c20d85431d06217a053c2a3005a12042a9865b053a047439e406f80ae0104231806f00ae0a8c15383550abe0862035c2a3054e0144037835505ee0ba42ad855f09ad014602080568033015c021805108c6004417b82a305de01ac0538011008a0a8c15382a5003218840eb89a309fe0dac4db85f313520d7c11740a789e204d2035c051098a00b42318011008a0bdc17a82e905520a8c177806b08be157c09a84f10be604e431384130792013c0fc877080d7196c02880570022011417b82a305de01ac09a89050896004415185111839021646d813880a3118c10c8056805b118c0ab802d00da154c02884c900220a8c61a81a1094d0146016815700da004402282a905460a9c02889b11366170c744405182ae0044151801f02d205740b38085025201445c940858022011415482a3054e256c5aa895d0b85)) (q (ReplayFast.packedGroup 6 0x4416141af802237ea0d4c01110c5069e0088e16834300446cd4163802216620afc0111bed05460088cbc826f00447064113802232d2086c011194903be00882fa8043004401040db82be35d205ec30b1ded029e3848dca814b05dc0464085860a03240338dc880ff0d3422489c680f317cc795401f83ce0f12007c00f003e27a449e88c702ae01fc03c81c9014e042c288802f15d605dc6dc86470c9219fc35a8d951bc212b44698b3680ff01e40e4851116162b5c57580270db9007e00f807f00f22fcc042407f801e007c03f80a501b6256405e81d481b7003c00f807f014a02f40b980a703aa036c077830505aa39bc22481bf1189036e56e82dd061d02f65f9801110c614545748b351e7236e2052c01f021a0722051c4110b82363a03fc0bd001e007c0858bf3036601fc2c2894f1c7a255203fcdb90c921ad4323867f00fe247405d407f95b23a8c211401f801e007c581807f00f200444318f2116290236107839501b637b4323865d0cfe06e4051407f80fe007e007808d014a007c08985111615044e007808d014a007c6a58137020a044c1ce85110a2e2bac5a28db90c92191435a86c5173a23f47aa8d77166d044e1ee84e30a2214540898aeb15fa05dc6dc86470c9219fc35a814d1202001407e8139855a3c241574137801e0234052801f005e012415081731ce207140538511004e2bac6dc80fb04c5029e2888ad6803f007c0538de50253145458440a795e22b2c0b2802f00920a8456f81771b7203ec323867f029a083459d80c9073a1ca200fc4e3003e04140b788cd0a2e1454543401f802212e4431830b014e009c28b801f02ee36e40f680fb0c8e19140e1867f0d561b14213814d055a0c946e2833907da0fec6df89be803f2b9c5778b89003d029e008886302510296007808d1406072405289fd1bca074a052c0110972242c18280290a2a009c5068517142623342e78dc5009e109c25d82af078e1ab4348408d821602f40d481a702ee36e40ad86470cba19fc04680a702de37cc73880b1038a083c0a8408d9b72191c355867f02b605dc017808d1eca2c342568027055e145c2138dc5168d003e0078137014a04e413f8bf30a2a145c5a04139820e029668a80c7038a02c40b88307014a09fc09c81630a2e2c720b1c1a10616058c1928517130a2c3c4948d8282c70c2c1c9804b0d8e1b143228db902c62b7a0d0ca03080a284a09cc517166502966e680a5027239ac5814163868e0a7c69586ab0d760edc54c84ad1c7d04e66e68d15018e07140258171060e0a842838517161a2d1c6c885d11bbd003e0078137839206bc2888b1908ce1b143228db915d5044e4948b89166d03be0898476801f003c0de813717e6021400883071bf604dc5f981d301de058c36286451b7204e209bc011060e37ec0d0813716062c545898eed0d8e1aac6e941638a2a058a09bc011060e37ec09b831103ae3bb468c832483af1b1c36286ab0c8a36e46c18ade8343282450181a1141506f605e80a5037a01fa0e8c007197106f60dd8db9034d06ee32286c508cd02f62838a10801f003c0dd81bd00f207140e481d1017a075628a8dae817b02f41c982d51d160ce42008d4908cd07460e2830b039200bc1c9830f12f22b720e4c511141d06f60d781bb97e603bc0428bf3038a04340dd81c902ee36e40ad820f0379072628a8ae88377145457d410d97e6074a077cbf301dd028625c83cc801f02840d7810d16320714502831115e605a40078ae0821b07141c9830b037600bc0e4810d12f205dc6dc8afd037a0c3a0e4c51115d506ee18582a10726280450780bd05ca27fa0d7c511165d028605081af1606021450283111626379477b8acc835f07140e481d103ae05dc6dc86470cba19fc28a81af15f6056c10781ba835f36e4323867f02ee07146f281ed035e2bc459d8def159506be6dc85150c8e1aac0d785171e52379425c84e303a907b60ac815b1591075e0eb81c48387009c0e141d795ba29d456f41af81b606ba0eacad3079a2a1a0e8c30b140607440e9c515141907466f28ef713f907260e28a0915ee2b940bb815b041e36e4323867f0a2a053459680fb1bca2b420e1c8df055e064448140a1821607140d380a1020f2fcc08340a19b9a012c0508b1b16062bcc58985ad09660a7c1c98d7c814302940d4815b017a083c0508a1102ee36e40dec6470cba19fc0ddcbdd037300340a641b393fe2bb42198ae08353141c57f41a78a0e2bb20d0ce691dd9003e0078ed2831f0cf42008e50830f0cd474a417f8caa000a050c4b30726083c050858682c73bb459a4139926a2b9a09bc935165504ce2b88f3e825b057c7be4129926a2b4a093c64f1a2d04862f98e0e82370e5c6d1411382ba3c3a086c15d08ed042e28881098a0e2d0a083c507017503be28a8b2c81d7271c19c83071a22137c0588f608177145459f40af925e1aa2053c50715b102962838b30811b05fc6548d74810b145458b407f8a0e2c6a03cc511163101ce2b181bc80e3363415b406d9a22278c4e3406b80d6223c0c8889a80d7066c0c9888a80af0e9c15e405186620ccc6f88bea808b157c6a8402d836239fc089400380fe000c03c401f86520aba00ec515084500664598cd71169004600e801f0a7e015c00c8011098a043415182a706aa007c016881f0a9e2002016c01f0a96) (q (ReplayFast.packedGroup 6 0x24fa0ebcdb50c8d070e0b38165061d0486191812081bb145406e41bd814204bc2f04141864604bc09885e108d6264a097c323025d043e1d080ee81bb028c08780dc8247102c789410f8a22003c0878123037a070c185814117be1b143228db91791070e0de800f021e048c0eb81bd001e043c0918307005e0c2c5ef8a7f13321b1432281c3035e21bc61741c39b722a2a0dec959001e043c0918de506162f7c362864510de3ad209ccdb91519048e09181c31905048e4ac8122825f0e8426080ee824737942718105081600bc61488cf02461b1c36286ab0c8a329c09780250271043e185800f037a043c4ac8a63028312e46f984531b7a0504295410f801e06f40878de510de28e20fbc4b903c705bc6b741bd94b2379452b40dd8a22028c00780dd037a25640f185071929078e2038df31b7a02c419c8d170c9e141c5328db9179506f606e89590379043e4378a3681bb043c06e41d790de30d2087c00f0a0e0c2c4378a3b028e329c322841c81bb003c2838a5b10d22f1205ec1e303ba037469140a3817a01bc051409d8b4a084c738406f8a2208ac0fb8305001e00a404e806f03ae30140878c8f13ca01fc16a8e6f1d1610ec19c834b0046024c6b1853d1ae234e456080ef019207f4112410f801e3014205893d128e059401180931e2606c433486670ca619d432286e5194e00340c8810e83fb0b142ec8215082e17bc4d341d788163014618893d128e3c4c333864503f901be211806f17e630145c2409d83ee003c11681d70412298c115800f127a2974515835f013a27dc064839d04e20d3476d80bf036206fc43d4209801e07dc115822d03ae2fcc03f800f08160c140148a5f124a0d7c16a8e6f1d1610ec143809306963b6c4fc853d11ea214c064858d082e0eec0328d310412221c2fc88f911d623dc05f854683af28e420584b9127a28940b28a1f1e2619a40eb86751b8a109c7be422d884628545f98a1c84571444115830502be12b40d481f7045a08bc182815f095a06a4014823112560b540f98bc8846307cc4c0422f975207ce0f98db8845b06a4014842316d225a416a892a845714440d481f714c600a40d48a3903520b54492892a813f197433f809e844302fc73640a38a22028a109c21502e500b619c802c8423084c4b540a3817a003c108822103ee141c0514225861e06fc05f887681470c140148b8f192a27b461d8c05192639bc16a8e8b0046024c19c834b1ae2359c56380c90a2e028c64c4221817a08441108507001e0894115893d17e6300c2058c0502ca0a246488397012606c405f8e130cd2199c329869f0c8a1b9411e89091b2e01741068953158908ae2058c05186624f41cb8bdb02ca0a2404981b1017e384c33486670ca61a7c32286e5047a24246cb805d041a254c553422588462fcc5b54221842208664b1800e84272fb448442118392080e2838a6683ab0ff46bf41c983ee06ee2838a3b17e62992075c5070a2e30fa05ec0eb0179049e535808b07d502f628881d5001e02f40e4812714fe0c04017830b0a0e06ec64a8ac304061862102c0c11b65080e0898bc9095a3a5c0f9c15902ee33e432341bb980a0b541808e6f04063a2c19c8517042206ec22480291b2e329c6dc80cf02ea081410981f313c9084e067830100522f1c1918137179e0cac7184211804603042138507080e0844323864d1a560ecc1718679179908462838db91799080e2038e8b0672080c4848d791ce9080e017830b04062a32102ce771385049e0e480bd001e075421182d51d160ce40178407061603045a981271d2d07260ea80bd001e07245cb802f06162ea4101c1bb1d2d07264378b68817b075405e8a1d14c6003c203892505aa3a2c19c83011cde1124014851714d20304011820313f2270c102830f03620722102c0c11d160ce420380c71a220d4c04980670b7a21fc4448837015209041238a5f07c2160468142039cea018436d865503d502f60ea8a1d017a28e20eac00f03aa14444348bc2805b008c0b2802c83ab144452c41c9880e0d040498d170cb2000a016c0bf005906e6144870c828302c419c81c882630c8c0b181ec81d707dc0a081b9001e101c25c830b005204c40ea8bdf0d8e34ac10181711a2a03ac0638205005e29fc5368af912763492102ce3313ed080e007820306162f7c3668671080e3c4a101c3071456301453f8947035e2a520eac307146e301453f8c2f035e2a8a098c30b17be1b3433886c5080e00a40ea8f13026107f66dc8ba483ab0c2c5ef86c71a562fcc18384b904fe05c468a8cbb1c4202c406384430872169c2e381d703da0ed453f8aa082632fcc25c8a25180a04c20dcc14103ee003c0dc8a570387301463f80a10a2e321a0dcc40b060e2fcc0dc8bd5146a07546028a91035e30920dccbf3038505060fb81b9001e05045f981fd084507e60d8834103f107f61858bdf0d9a19c436486bf0d8e194c6958407098a03041a08093075a000c549838b11820e440d8854682830c2c5ef86c50c8a141c0a041f98126000a0dcc1b917e606f20fbc1e5001d07d620c829911e207c6144894c83db0c8c4828cbf01dd075e28b8a3c83ab389c61281af153e24240688e1e8393169c54941c384fe145c61641bd8a0e32120a0c141147506e62838c2a8263275475f4011802204c2047c011011d020600880808367) (ReplayFast.packedGroup 6 0x379401781f7060e120426284e3045636141128171037a017c10481f500c60fd40e2422b89720c8c1334225868e388465d85a7084e3822109c30717e601bc0d781ff00be03141098b050486306a109c06f005e379418381af03fe017c0628347044a13141a380c5005e12042718bd300c703140178317009201bc15089cd139e2c845dc8e9703e612d425b81f50c8e0b8c20485191a56084c38183b700c616c428f4225959e35ec5bb4211851e102407a41f5805e0c5c74b81f30c8e0b8c7b840ed80de292c050806f17e628cc503830701d906ae79c8dca829b00bc0378dfd12122ac2050c06f014231940d58237005e0c5c0378bb71d2e191c32e84b9029a017c115824103c62dd20a6c9cb139212e40b881ff1b522c7c5578225099e318a050c1ab046e00bc18b806f014208e40a6805f05fe37cc0fa80cc829b108c0a68bba83eb02c40d78c6d04862c8a0a6c06f062e00bc11c814d00bd02860d581f5046e01bc11f821100be08b4124806f0046144c11d8bc1014206f2124c2ff00de06bc011823b15c630145dc4211897205c46d48211049108fe0178317097201bc11f844f138e156c583424980de09fc1268241804608ea11fc22312c22d3c1128e9702ee2ddc325896d0cda2a140ff8acf0482017a108c02f062e01bc0ab822d1a22017c06381f702b225dc4ba8225037907de5678f6b150907d60fb81aa837b01bc5448911177106ae11b806f0356306463281bd16ea009c11f806f0356084463241bd80de06ac0de8c64835708dc25c806f0356307419e81f50846009c15686a90d2e2e7434d8c6c83eb0aec03781ab183a0b5c11b802f062e37cc11c80b116462f4c2018c6d014207d20d5c23700de06ac2898c230142306c6028b04835706f411b806f0492017c25c81aa849308dc017831700de09fc12585391d2d05360b283071d2e05dc07d86470c9619fc336814d041e2acc0d78c6d1646090606c83f51d3508fe02f816504762eda108c06f04fe08420d5c06f045a08fc5d08b05051206aa11fc06f045a00bc11f8b4f15c62d7435486451d7e37f41918bb8847f01bc43e81ab05122b3a11cc1ff16463dac55941bd846e06f4037816f060e388425c84db08a210fc4e4813118c637cc058802f163e37f406c864b0cda39b4635827f00be0a241238bb6837b37cc058823700de06f4050827f00be08e4017831700de3a5c123864705121aac127423995c6090c5dc41bd82de0c1c25c84db08a2388411b8239037a092211cc16f060e12e426d84271c4237cc11b802f062e01bc15d82591d32335c11c832304823a5c32386ab0a2608fa127cd83160909362898bc084972f045db823315c50926037805f045e091c5e08bb715c6030c5dc8bb715c60fcc713424782b606aa121c3f51c4d09065dc8bb7174222b4571423f98d62a64611423b827e00bc18b8e970c8e192433a86b51eb62d620d5c02f062e3a5c0d586490d6a1224480423992a213d211bc06f149e292c50380c1060e0d0404984030466295413f805f1e260a2433486d90ca6169c0018e21036205bc50c42338806024c0608579118208cc09b40ed9b061abc66386570d5232b41a38025115a03b452681af13e908d671a80ee84671afc335422f845e017a118c87d15c508be0f88f1e80d30cd4034422d82b605945a7422b82b62eda112c2ff144e04bc1cf8d250a7a14944e342118a2631aa0f2c307097237cc71085bf04fe241426d8e95074a03320e4ca2102b6017a0ddc515186904e61f883b0821f12f408741378682259208dc57b0aee1a6207ec6ef0236033c1ad89411b2d03762df8632814712e46e2408b89721c2a042c2eb073e359c737406f810a0aec037808b0a2a0722045c08500de1444101406f857603740078139019201bc6f9808b010a14440f28a388117021406e8139019201bc6f989590a2a1444531406f8576037428a806e810b145406e8139019202146f982bb0145021628a80dd045627a4288830f0272032415d800f010a061405f808b02ee21c402080931061022e2838bcc810b08ac288813701ba27a415d830502720324539815702be12b40428517011636e40bb86470c9219fc35a814f11fa00341ad80fd023630f2045c30501920e745e7811b0df6022c1844085860a27a42ed839d12b235ac4f38084826f0aec06e800f133604e40648a7302ae0e746478bc712b236e40bb8c310c8e03f433f805d001a3a44056401f8822007a042c137124602120dccd271b7104e628880dd037204e4115821112b20be209cc51501ba08ac4f481b90576003c18281bb154a0c3c4fc899b0a0e2b04563815f095a2a3409c817702b603f4323800d1e7906ee06e82bb001e06ec112850713f5089606e82bb001e06ec4f48507152e0a240b789e9158a111c7758185151e0a640bb815b117506ee0d48de513ee266c55f41b98576003c06e81bb045608444f4830f0616024c20588e7037108466f98dbd08a605bc1e084d883771454108822b0576003c0dd8e19147106ee11281bb1bca28da115c2bb0a2a028a112c2bb1c32003a108c2bb0422003a06ec2bb01b9082601182a1005e07cc17182088427008c5f742098172018402580fb041e18fc32f8d32814f00bc05340fd804a141c0178049054236e432386490d56004c35a8e4b055e03ec07e89010a2a0d220fecdb901f6)))) (q (q (ReplayFast.packedGroup 6 0x8c45824097929200dc00e402b803a1c6c0158097013238dc49e81a9014614544fb8a2b14ba075451140a393fa28344618a0a8133025c015801d09720c1c6b4838d0e36074c28a842314ae009c04c89f7016e063a04cc71b0846009c25c83071ad20e340ff8a2b0186063a04bc02b003a1c6c18880971c6e24f40d480df013214542118af901460382076c6690cce19743228e6481c306a471b871b157e24f44a3840b11ce3b22051c02703520ff44c18427014607c414c84171141026600e809703521c6c28a8b3507ee1c6c71b81a9166a02e47b686451ce605dc57440978056007438d80970a2a108c01380990122386455d4099803a1c6c28a8097060e06bc04c8c7f07fa233c04b8307035e007438d8515013231fc1fe84b91ad20c8436286450d7a03b204cc02b0132025e188802b003a1c6c28a84231dee2cb2015c01d005600a438d8037041100ae00e84b9060e35a438d802b1c6e24f40d48425025214545518bd7185e2be405a83fd0e3e199c764402b862200a400e871b006e038428a8c27080e00ac55180d10a2e30e413f871d17ad00ae203871b135e0c1c01483210972025c0ff81af00562f5c06c80c31a6e19b43658edc81db0c441c680d91ce60f640ba85e91c81038601480370e3604a201bc03706420b441598dd6806f12e41838d690e3600cc76f82d1065a00dc67f403d81260e1a015cc2f157e0bfc11a81a2803b004c00e802b147e00f40d48bad147e310c18d8b1101b224f402f8177010703b402c403d80260c1c5f98c0d162226f44dd84b9188200f4191811301de2aa41cf8403067a02dc0a68e75175a055c0b886d702ee17b402f403d802631041838bf3181a310c1c7803d00be05c40de8224807b31045888c4307ea03640618e9b0cd234ac6208eef188500ae00e80130056020c0078a1717e628c40138307097206a40898a4113e6101c05b803c8107004c015801d14862fcc7908a308057003c183801300562d340bb896b0d8a191473980d101b22a0c0d78b6e8057003c1838029003a2fcc00984b9005605c413f81ff118e32ec7108419088610e409880df0106009c0704083973e303c6088159033100ae007801d17e6004c01581a904322e7c5e88c1102ee0364739864b0cda048a015c00f060e00a400984b90106009c0708323022604bc48280ef04360e7c0a68ceb160e05042e5855d0532102c0f8841911d223b41098517045200aa070c09112d62fb40704083801e2e7c5e88c0f0b9a05dc14480c300a62a6c0d78083182103865d78c4d02ee0382115c4030443024c64d41ed8512101c7058aab0226314c041c0d91d36380c739401d802600740418a3f175a2c440bb81ff155209fc49e8c4b18820a3c2068e0a8107004c0f68083001e004c28a8aab176203440bb8f751ce5020e0ff801d8026020c00e8b6d147e017c5d68c4516220a2409f80fb02ee067434586890cea19fc32282db1e19007600981ed00260074007851517c62aac5d88289016a05dc281408381062d5c0ad8b4c810705940ac8b94803b007400984b9060e044c09c81ed0026020c25c8307022614546098f2118a5020e25c83070226003c00980a10442032428a8be31762314c0d88093017e05dc06c886510da020c4194221801e004c28a8c4f18a603041a086e084270a640f8804f1101022e0ba808a8413145451b41fd8a2a27020fbc51518b907d666b84f2806f00dc0a5cccf132e052c0e7836883db14545224139861a0c4452140d38d8e34ac09c40a185fe06fc2b1844f0571018e58f8dfd18c5004e03784b9002637cc6f2830702de02c40508e71118e057c466805f00c62ac40e28ab907fe389c4fa406380263794050816f118e233414c806f045e017c25c830702be39c40318a07149a037c0e480d31129018e06f806f00c62424068864b112a19b40ad81ed1771018e0378b23048e2b8a009c01300c506661f780b9112d05360978ceb1975004e0378013029a0c0c1ce80c9035e293450c82bb140e07fc02f81b1051202fc0d5887503320db416f41ab860606fc2b185d507910536009830300de12e40af893d00be281c4fa8a4d14420fe46bf40ed8c9602fc02dc66d1271004e02d8303035e01bc0098b771ce2055c5dc82411b7231b43238bf30d5632dc60d401380de07fc02f801303ee2b3a009ce7102ae01bc0ff805f019212e40768013049207dc5914013873a0c0c00985cf01460f242af8f5d06a903b6037805f073a0c0c5f980130b9e37141e4844306aa14cc2de806704f5023611680ec80b701bc49e805f029a02e46cb864b0dd208b402d80ed03e605dc171808d10aa07120a6c06f127a017c25c830302be2ddc5588b2102ca053406880b50c8e2ee432e867f1579016e57185231511004e011802f009201bc15081ab1b2e191c325866d03da03ec0bb801300b601746a941ed95c608845e041ab805e012403782a1019e03642f38ae300ba07f2076ca85014a2d3a05cc0d90c21029e01781aa80c703b4031806f014237945ba8307139212e41048aaf00c207d421c844303da318c05380b10172345402f41ed825e07b20fac30700de136c0fa8bb6841301bc18381af03fe2c7c631805f03ef02fc1fc8e2683eb05c4104805e80c703b4050806f042606f45f9802f062e018c54e8f6b160906f60588d1517e9018e1a3806f062e) (q (ReplayFast.packedGroup 6 0x3d4069400b86360e3c07a8b8d175a002400584b102ba038204ec06305aa3a2c76d84ff1946109c4ac809d063603fc0668b6d01a6008c06c8bad096205dc33c864d00b1033604c82d51d160ce4651842712b20c0403180cd063603646cb86470c92192c37f86bf0cda1ba41af83f910aa0f6c171838d0bd213342d383f91272024c05880f707120f1c14285750c66105a07fc41318822c7c1af83f901b2024c452885d01bf0394681409d889210ec52a8a071232246c51f8a4b01be294c1fc8d631a7e0c4c1a583d705e6359c4fa85c10bde027207ac31b071e0a840178b8d159e2b8c0b384b101f603860bb897c80e7286403980230dbe3a7451040df86be28fa066cacf05ba2b8a04cc15702d2231c02f4073840a281a023c9b500e6011a04bcf3d0d15015e22080330abe33fc02b808f8066333c3438085821a265a031c063011e021428a8c8e806b0b3c2378321006a1bd2047c063011e1444283871b1925023e0378c54810b1444031c063010a31bc0478c1b149a1c6c6218d271b722ee2042c06318de0214047c4ff18e102164ac8b770e36310c52682dd1771018e637850b18d900ae327802a80a734ac708405185ce14da024c403026d01161d080848063012c018403b8ae6011201bc1e9033d00c614f8d90802f0b3c00b401180620042015c049095d007616882ec8033078400c4013803a3794009401b8272310c18d8a3e803307740c08132802712e400e81e3003a12e406f801300560b5c01b8097003611fc2e885cf0b4e007425c84d50242023c66d8019188a304c627805318a5006e25c801d01be004c01580dd012e00dc2e885cf003a37cc00d806300a200ec086843f01320332031c461003700740158037012e135422985d10036018c16b801880c7004c0158097006e173c2e884b909a613546228a45189e2f8c58b828903da06440c688a6803700ac25c80370026037404b861d1c1e0bc400e85bf0ada3a5409084d508a6172c2e885cf1a36006c0318588803300640e680ff1bcd037e1838ee881bb00a44dd40d3801e2c4204bc01d02de0382047c1d904ee09cc0fa4063839e0db419b4037802600ac01b85130a2e3112028c1fd137900de0fb8c4a805700746f28d89064200cc051801d00560c0c08084b91b9e35a41cd83991d2a135a015c037005600740b684b900c500ae183802b003a0c8401980a30972362406f8d6880570074183803702da245419084b9005601440a2811513be0a6c13b84fb006606cc02182c680a3007401b816d060e2454228802b1a3e370c19084b900a2076c0e5827704e613ec0198351012a011c160809680d302e448b8a0680a3007401b816d1e920c1c48a84510056347c20a83210066028c6e18cfd053608046f880511d2a0cc419686f680a314cc43088b6805700dc183802b003a045402885c701a5014600e816d022a047c07a825e8057007401b816d060e245420a810108a200ac1908033014612e47a48583024601a40ed80dd0b8e3a5420f8df100a20cb404740e1860e388204bc415011f025437b4069864201a466e84b9012d01a600e810108a200ac091816d122a10540198dc301c20464034808f06a2020437b412380660c840e581b5041603846f885c707520cc465940f59be2168c06940e182da097c10e85a31be1037e1cf8dea81bb0c1c00e803702da388201bc01d1b1237cc1838df102de0c8425c81e5019a0e9c01b40d3864200cc0518d890042061c6f84069834e01a46f8409980ce06b42f78098816f0c8401980a3008e33fc08a808f028500ae19080330146362401540a98d0e0082051c5730599026606e8dc70c65025e09d818109ed023669d80a88117056c0524053868e014a031c30709b5014e0698eec806f136c6708ddc805734ec6f8401d803a00ac01b8e37127a06a402f8053143202345bb405380a600ac01b893d00be025c00e8e370e36018c04c80b5011502660d4893d00be293c6368165014a2eea045c01d0e3600ac01b8e37012e06a40298063004e24f402f842f011629340b2813f14422d6473e8f108117014c00e871b005600dc71b80970352018c06f8f6f07360e3449e81a901a210bc02f821b01162ee40b28289027e083c44e888d113e060c449408b81a20c6c07683f91d91018e013893d00be27d45598165051210bc09f8a8902ee2d64346819c80a7007401b8e3703523dbc212802b127a017c60d8b6114662a740b280a5174100de0158097006e014c0318e19155d018e04b802b03fe017c05f802b00a6292c5ba8037004e007438d8c65085e04fc04b8307035e07fc02f816500c6318c06c8d6080c719a433386750c8a0444004806280a700dc04b802b00a602640458a85052e286204cc0b11a2a081a045c037004e007425c83071ad20e34716809680a70c1c01b8097005607fc0d7805f0186014c50c8b7701b20fd469b86691a563bba029c097005607fc02f80c3060e007425c8d69071a38ec01bc0970056007438d832109720c1c6c480371ad230745b08a3318320e3409f8099153a034405b805300be09fc6118d9d1a7a0842029c0b70e36307414480a31836100c28980530116308a051c0b701a20c6c1fa80ed1dc9026618384b903fe06bc02f8c1b0186059414480d906360fd407a866f0cce1a3c35e819d13e20f6204bc02b003a1c6c5918acf012e) (ReplayFast.packedGroup 6 0x32c05782c5027603b420b413b884a00cc16882fd063e347416380ef1c52168475080150d0d04e6331867d08b504d617e890e825b04b406d41239bfe2344091412d9de204b2029c13500a601aa09bc1d103d504d6029810780de141c2888c5e813b194c322856b1971014e09a8bf300a6141c28a8c8480a7014c083810a80a704d450d833917e604c428380c100a6027428a86e1192104d6098812080cf019c6b341338a1e002a098c2d100660c7c1638365194625cc745409f9e42298204dceed17be2ce2004c20f01a2027c3238be90012001c04d815282530c8c18f8a48824b03440e3412381a20a3200ace8b060203240558d8f0df6351c4a280151d09006e2b9801a8243145c005411d82fe1a0208ace751c4a37fa086ca490026291a07bca0f0026284201ac2cf194610ec74583010dea00d4097803a81eb247c45d40ed8bf2002a073c13f085a008c6ca8ef102c1033616880331a3a3d0407380cc80a70c3402940e583ae215a057c5c90bb200ec2b88f40815305dc77140a58a2a144462c409d8a0e14545324099858e198c0544089804e0272041c0af196d01ce2cf8d2880d72fcc28a806f0a0e316a034c2ff17e60b4476f81a3089e03fc1a9406383be052a029c3111ea500ae28380218a2a30da00dc5710595002e005805302321444029800b1466002c029801b00c600840158c0d0a1601ac09a402b960a03646cb864b0cda27a4034805e80432c1406c8b6102ce361c010871b00563082035c71b183901a658283f91e25014e0298f2100c5014e00d806300a6294459280d900d22ad403589e900be0fe4044406b96f601a455a8a51164a036403588c702ae2ef40bb80fb038e37b463c86470c9219d435a8caf18e61c6c5ce8c4680d72dec0138069156a2944592805f038602d438f8673099e01840d8866110b6192c0c888cb1bf901a65288b2501b20c6c03489e901ea020c02f405b80b6192a034cb7b0192294459280d9063629cc0ab8bbd02ee03ec0e38c0500b231e408a8c4680a7018c005801b00a6281c7818073147d014e04c806b13d2017c072806900a602941fc80890a1613fc6a68ab281130c6c1ca80b5011102960e280a515c5014e18d8053038a029c06940e593d2017c06480ed01ee03946818d55023e0434144811c823f052449640f78192017c18280ab041a03dc06c8289017e219c10b82451a8503de5718efd160103b6064805f01da0a2407b80e51a06355408ec0bf012620d207bc0d90192179c02e80bf127223445fb40ed881e034a044c0ed1d91014e07b83950112014a07bcc05155102762188f05056101ae035831b013a1c6c27f8b2716fa03641fc868501261aa435786450cda01640c980f6813b026408e80d90636027434286a90c8a37f402c800903223bea08ec11d159d01ae0f7850b0846009c342806b0d6104765a480d280a72eb40538a888037002c00d80530233307c08bc06f182a141c61d871b0375014e00d806300a63c84633405380c63c8400d806314a20c6c59280d901ea014c02c41158c8e1c6c33a8caf18e5006e288801a80a7014c323401b8016018c00d8a3318322c141c7831b01b202245d0402b838e2e8200dc01b0056142c27f8c650e3631a2015c01b00c601cc1c7850b022a1c6c18d811701b200ac0448bbe822f13fc593402b853e00aa08ac31b071e2c8c06c8089177504362858b2280e7142c0398a4e805700ac5c5405785a6390c1708e290365006e031801b00ae292a080c17706c5015e2078c408037018c1c78057003628fc06980d9175a022660481770c8e016202bc06300ae3c0c5034057805e1bf433d8ae28043142c60e400b80c6002c080897f0042015c17e806f001e2714630808f0a2a316416a807f1cde3a2c21d834b050e358c6b38aad0b8239c40b980478192022410a898f008d015e010810100c6002c186800f00de314428a8c5905aa3a2c19c8057148d023e4ac806f0a2a3162010c10112fe018c005830100660b4415b8edf0042256438d808f0696011c283810b193227b46b382870b822b1c73881730113032410a80ab1a8e09840448a6e811f1c6c1808edf06720c34283810b1912299c02bc0c10dc1008618082d1056e3b7c2af8033021a28b429689e900420324027808f1c363d0467f847a80430c0476f82d101fe0adc0198d11022e047402b8021132e2674040c0811b563d02086c3011dbe0b4407f8973056d0406288800a81c3148429740579dbe068c168801900ad002e031800b164a04940808b7b164a2944516871b18f22e2c323867f01c104065928101188e0fe408689e900be02fc7138a50821b04046238b2518ce19ec528410192b22c94180897f13ae068c1688edf08aa29441fc80ff08820d4c1cd89e9057a017c63c8f131c062e2a07fc033065e0cac22d802081eb05dc5de40e1923a2ef2066c2e71dbd02161808e8b0a4a01c2035ce9d1775002e180800b00c62634035803305a2068c76f8cff145a2674667808480d7142c035409d96da301450c406b964631146028a4e802302fc427400b80c6002c03980330e360b54651895909fe2c9c06c801108e63d0424b806b132d004616a80111d1501ae0c2842101020394100806a8023328c4ac801080e71c6c27f8a5280232674667802100221082005c2d51d160ce4651842712b2018c04e80730016))) (q (ReplayFast.packedGroup 6 0x7428084230306017c0498345010603fa050c4e30a021db200ec135127a017c00e84e30a0205f414480a10126008c05f81b100c6054c064818510d9018e068806100c504d600e81350a0206dc05682dd01fd00762118151127a0c140438223029e017c00e8015017e026c02dc0d900b62e2a0a8c423026a053e71e80b6823b12cc00440db881a344a004c0b5001102e60498345010502be068818b0ca20162041c0bf0362047406d400d817e0d1435886af0c82195c5fb8003001a053c1138154802f0544010808309c601f40be82d3002e066427f81a7127a017c47f81c501920e746f981ab012a06140d888d4802f005c0c0834505a601f40be830509c60c7c00a8e4305c20d9423680af012a27a4077818500be056c45e88dd02de2d4445540af80fa05f44a481bd09c613fc0d381a1030a23742b1893d03d2235200bc07d05a625240de844512b23a2c6518017034e02541a5843b02ce359c0b1819903d6017c05780ef008e02e40e341eb9946109c0f5416392b20c1418f8163027507ae09680ee810701f406981eb03da111404141ed89fe069a0f5c07d01a60b54041c083030107a60d8805e83cb13fc015400f801e08b20e4c00f0391078e007822e82f3003c0bc41e1801e301a0efc00f1e6d07760078d9e83b3003c6a741d7801e24da0eac00f18f1074e0078c7483a3003c4eb405f801e017a0e7c00f164d073600789748397003c4ed41c3801e27420dec00f129506ee007891a836f003c63941b5801e2dea0d9c00f188d06be0078bbc835b003c63741a9801e31ea0d3c00f164906960078c668347003c632419f801e31aa0cec00f18c506660078b20832f003c606418f801e30620c6c00f1835061e0078c228307003c60e4181801e2c120bfc00f146505d60078c2082e7003c638416d801e31a20b0c00f18f9054e0078ab282a3003c58f414d801e25da0a5c00f153905260078a88828f003c4fa4145801e2ad20a1c00f156d05060078a84827b003c5584139801e2aba094c00f1571048e0078aa88243003c636411f801e2c8a08bc00f18ed043e00789d2821b003c5db410b801e2eb2084c00f1741041e0078bb881ff003c5dd40f7801e2f02077c00f15c503ae0078a20819b003c5df40c5801e312205dc00f188502de0078b6c815b003c62240a5801e3102051c00f1379027e0078b608137003c5bb4097801e2dfa04ac00f159d02460078b4e811f003c5ba408b801e2df2043c00f12c102060078a5280fb003c5034075801e2932038c00f149d01be0078a1880af003c5254051801e2462016c00f147d00ae0078a50804f003c52a4021801e14045914015863e0e5c077400f8a0e01c4009800f002a28ec04f8071098a141c00780f7081600540098a3b004201bc08682d3006604a478082c68043141c28a807100262994007c02700e201bc0108df302de003c283802700e2004c00a8081029201c4223802b0255003e013814900e2004c0c28507001e2bb41698177117a065c45440218042258c03a402180e2141c0098015004100ae08f81fb1342025467280871c8500a645c8890804f01f4283801500e2004c0168c2b004e2dac01580eb005230cc06c83fd0622026c53f808e805b009c03880130a0e00545b5802b01d600a461980d9060e01bc60b893d0b9e2f6c5d5814700ae01440458e73084e2a9c3238e230ca619d40164029802a01c4009806f182e0b4c0198307137200a418f8e430592043c5d5814706ca11b467580fb02b22d9c29e81710afe172c5ed84ab160e0a2409e84ad012e0672047c6cd154e19c40ff8e9b17b502064b18c1680fb258c013c071002a009c0098507161a3c8459c4027801e01d4169803300e200a40098015063e028c72182c906ca11b40c28507161a2b645768517004e05dc0ac8091168e22f4598804f072e10440a840758a0e01c400980ba80e314440378071148e01d438d820280eb1444038851514c501c603889630a22003c28a8b3d0e36042202ec1b1018a01f443c805d036e06fc05681cb17c101c62888015022d01ae06181f8807b0c141ce803c80c703c44688074808b22140208838807b03241e3401580de0054037803c802b14440228029002a138c029810c807b1444022801509c600f40864045808a0054014803d00a70c8468e847500660b4467f871b0602328c745803b01fe04bc6678eb9016d01162888015002601bc0228b7312b20292022c511001e01bc00a801300a631442058301138a00a40908517014a0c8c097804518c20b547378d6701de17cc74584ad17660cac0bb815907d6365406780c10126396c3414053801e0c042888015002601bc4e28029011e2dcc28a8c5905aa01fc7378e8b125610ec19c834b0126008c6b181231ace2ab473880530bb2011a029c015002605ca01ec0150642347423a871b05a2004c180807080370d0401e401580360054035401b80a6018c00d8141020d006e029801b00c711344c3401b80a60bf44c382d5056a0ce4283810b1a96006c049840b017e06c400186550cd63c4a00dc511171d00560148bf300a60bf41688033084a3b7c0d18dc300360d2c21e88d9002a02044cb81a51e82018c066408185a204e40408ed9010e073423d80cc802b0bf418f8163013203bc2d080148283014c17e8edf034600a409a834b05a200cc00d8d670876) (q (ReplayFast.packedGroup 6 0x1e006800705560d4438d8481068a00940498e19055a1aa435786450cda006c00e81390246100c0608ca7032603e200ec64501260e8c0198f1300be031c02280c1003a36e4086403386460fb420187190039006e04f84130172216402088f2800f003400d8025012606dc0d28403018200046c18e2d046638542c581ad0d520b641c681a9000e0d6c19186451c3a015200dc01b006500fe1448f1c80370c8c1a280250126386415686af0cda1b0401f813908060304460801b1c5a03cc094835b071a387201fc345004a0ab435786c10cda0c8c04983a30a16068c20180c11182006c0798079022d00ce28581a300020482006c30500661c6c00681b31c3202740af80fd095a06a40d7840d1b7207cc325808303690036019871b0902003401f40838cda27a402dcf1300bd010e20881e71b7d0036182815f095a003408580fd0a1e03da006c345004a0ab43548645012605dc0748db9001a02640ef403f8556027c20b803f02360d140128e19055a1aa43228d97024500fe0648e71007a36fc2ad8d0d0b7a0d52019c3050106386404e815f097e0c8c1a28093055606dc0a281af0192016c0bb8043006606cc07e8db90352192435f80da806700cc17082c709da00fc4708cf70916238a021c0430082028405f805f13d206d409f842f1081028641e848d105d02761828345004a06b40a280d9063630140b1839d1ce206cc05f8d6902ae017c25689e9035e1c4c0da4083860a020c0af84ad196e024c28580ff02ee03a40068423013327a402f408d8a1602b2041ccb70d521914285812101b20c6c02c817701fd00fe4288ef5007e22bc0c8819b11ba1a9c477405d851e16ac36c405b9b5a39547304053860a032c4f484590791013e4e380c91b7e398420884591b6e1aca026c30100a61c6c487403181b2104c201835101260d0442c80df114500a647e86b7003500867028d96803b068c38d80a4802f100c1108122802b005400b84e3030a00741d58015063a05e4010835103020d0407784b3006205bc45f815b00be07fc0144031804a0d043d380ef012a056448e804d117e1a041c6839302e219540e2805f009e0172010c015003a2fcc01040298062071200ec1ed002b138c0c2808302fa016c014801d063a02340508015088e37cc0b789e91dd602c402f81e3053203d40ad80af029102360578138810705f402d8029003a138c041818505560d44086834503fe017c0ad80bf117e013c439408380b600a400a80c91be5016e046801d08060cf408e817d05560eac1a88029063a138c01280930182020c02d80e500be04f4091817100660c7c0c2814911ca212445f8419008205642e880991d1e04ea046c02903fe020c02f4029803a0c74271817d09fe00a41d5801513d20c3c0c28289035e02bc0ad8091028900a627f81a509fe00741a282ab06a205f42718403023a02340148144811b13fc18780838512100c00e80251c2619a433386530c8a04da014c0c10105007600e831d09fe0464046818f002a24f46f9810900be0324259815b0051023600e84ff0232024c2018c9b029607fc02f8f130cd202743334083818e1b3a000c3410182024c499800102c501ae78988d100d50076271801d02fa2fcc071809300da020c046815480db05bc6e08453008601040c2812b108620fc0368195108d02360498403193604b471e88570846054c32381ff0ca602aa00ec01d011a029c0878e3d029d04b628080ac811b00740be830109c6256416a8e6f025a3a2c2af843b026203841a9853b065e043c42b86470cfe02340d2808f02ce0772046c8570c9619b40178093063a100c0608f6b1e2603cc02f80cf09fe0514063808c821f13fc0d940a7945a043c098401d89c6029c0be8bf301c6024c00e8dc1021e01042098155030a100c425401d812600740aa840301820d040c4802f1c7a381c09040e380d2370c0714189814a02dc05d80c10046058e04988b082ab029471e81a2824b3bd40c481db0e4904760688e751af210a208dc0d102a9038e1d5801481731034201819e815701ac02f40498182024c0128403067a35cc72c83590d5e16ac2d986c101c60122053c4e319ce002a023c3a7008d006e201801a813f004c07640539b12014a039c5650235019604d8141014e02da008c0c900be01cc00880bf03620a2403288748023032402f80730021005600a801680e70c140df855d0ac6388a014c14b0012042200ac0a1025a0c14271818502f213fc03980291ce2055c04f805f127a06d40d784b3038e07cc06780d9036602ac0d682d3063e085400a82e108da130a04fc157051202460648093017e20c407a806580ca3d7a014c02900be24f40da81af03c204940a24029801e0a24048821f02f2138c0c280bf01ea340401480d101720522048c31d012204740a04073863a027c08c8109127a12cc0ac805f038e07cc2828009019e03640cb8187029602ac0c6831f00e504ee0578140825b0b54745834b060a39bc21d842717e601fc27f81b503a225fc0d781e1038e14f4259812d01b207cc02f81ad0366176409d415581b204f2050c0a102a30544087807102fe142c0158df3019238640a34151821e1404490858509fe298a087c10f063a14040c1817d029e37cc06480af02a5043e280810f0b0a053e27f81b68143028409ac50100e102860508083927a) (ReplayFast.packedGroup 6 0x40028057000e002c0a3800f00560024000800500ae001c0058147001e00ac0998001000a015c003800b028e003c015800d0192004c0018080801b00040028057000e002c0a3807d00020034037400f800201bc03e893d001b024c008400b8002001c002805700fa0034015893d0016017a006c00d098a04ca006c001000a015c006805f127a032c015801301020024001c001000a015c182871b0006003a009c001000a015c49e81e4801f143c013400d8002001c03e800b81d6000405a806f02ca0a241078093004606c403086a10479001e000807d000a015c4f4805f0512001c005808102f207240c284ff005605bc22388bb1dd60a62005c001000e25640bf800500ae01f4009871b005600b42878e191e06009c0a3804300e9001e000800500ae01f403881510102004c285802a800b00041d58007002600ac00280098a1601c2002c001000a04141d58007002600ac03e848112b201240bf4005800203ac1d58007002600ac03e840303760144037800b02fe0c0404980c100460d040078147000a009c285807105aa39bc0768e8b001a10ec4e1812f064617cc01d8e9d00120faa007c4030126008c1a08114801b00042138431194605fa003c0570102001c00781e500fa024c04081ff00be0034037817900d9003e003805700fa100c1a08081028e012c1c98061001e00ac73a8be70dae01d431e81310059003e003808117e604d2003c057010205fc19e8351000e051c03e81e5010207fc02f800d00de05bc0bc8185039222fa006c40300d5001e003807c801319bc71540078182062c7128df4800b102402e4001802a00040e780070002004c4a480ef000a00d406981a701de12c44ac81f3012900160008181002600140d340078002004c0d3850b023d0016285811f0e3606e40694001800a001c00a8009000200340588005000e032c00a81cb0286017c04980d100c20a2407886690ca6062c37281750b0a022a006c005000e000400a8d15001a02fc6ad400d800234546f98005000e00540a1808b00be024c01182890362018a004c00d02d9001e0048001001e07fc0028bf300d2005403d816d00be074c062809301820d0420182890052008407c86d906c20d7406b86670cd616a432286970d7e329c480838b02f6001a007c001000a07fc004801502ea05b402f84031d623c4a004c00103fe00140648df300be003c1448016800f1194039400580260006000801503aa001c0b68005003a017a003c01500020754003805f02d20024142801b0286005e00a8185002d001e00482850002001c00a814301a227a404581d5012602cc07886690cfe02a40664007802a00040ea80070a1e0582004c01500020754004805f003205b400ec0c30806024c1a0803e8033002402f80150002075400c81430037005405a80d10512024c07886691652033200cc0c9002a00040ea800900be05a41448093017e20d40928017812205dc066400980020054002800919ce0582002c015000205b4002800d8456050a005c33d0111001600a800103aa05b4066800502e605dc0ae8185018e03041a0886b10e605ac1a8813101160b7406240098ba603b418280cb0df5001e2e985f90016104401e400582ee036418d838f00b230243234003872e007a000c003000200240498007034a04642018c9b028a0c0408984ad035e001402681b2800b05dc65381f30c9606d4336890d00b5000e00680010012024c00a804d000a100c0608341193600fc02f8019002e0084067801b0292030401080d51936075c01f805f02ba143c16e8db902520504323864b0be605ac69586530cda21141dc800301f2070401b401b829200bc18b83230a1e25e4094838d0be60fac020899f1d150066180812f009a0c8c1d181130c76031c48684bf1a22055c00c883b083217cc00d8021019e049a00dc4ad021602dc0bb8023004a03ec77180ad0d021a0c73786770cda109c07c819b0221006677a80410072040c6518e8b010a3a840708066800b024c0528317005e006409c80d100c22fa432386490ca619fc35a80b3004238bc03b80050202043200cc301022612b408681f3011e256428581a2801b00040048093000e0d440c7840301820d0464d803f0296017c0638109107205dc77a887319de3b3c2cd4001801200340d28001035900360048007001a013418080190002301405240198126067405d840301820d0401f8019193604f200cc05f121a041c16e809a801b0634018818e80130034003811903a225fc17e804d03660c5c00d83971246057c49589c7095a12fc16a81af0032014c0a2805f02b6002200dcc0503590036003800d0e36006c1cb8323006602f400e82d5089a24ac11181cd05ba037200ec19701fa0072019c71b0bb6010c00e82d5089a24ac0a680a305ba021a00ec50f030d006e182871b0902024c00e8e6f05aa01fc226843b1d160ce41a5801b006604f403280bb004635c200dc0930bb6011460281c30036026a022c5db0146077c00dc53d00221724023400d8126001c00d800d009a006402281490216034405980fd0042103407b4045811a03f416e8bff0a1e025c0ec809880330c140af84bf025e176c0278019124500960ae80e68037006c012403381260fe46028b9902450096012850b02410096602808c803b0634602819680370134006ce790305))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23707 : (runProg 6 (evenMask 217) (s23707,get4 s23707 0) p23707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h68 h70 h72 h74 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u71 := (R u72 (R u70 (R u68 Z380 68) 70) 72)
  have u80 := (R u72 (R u70 (R u68 Z390 68) 70) 72)
  have u88 := (R u72 (R u70 (R u68 Z391 68) 70) 72)
  have u104 := (R u72 (R u70 (R u68 Z392 68) 70) 72)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s23707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1426 91),(R (R Z7071 u71 71) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),Z7727,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩,⟨⟨(R u91 Z541 91),Z5141,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1597 91),Z7310,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7834,Z2647,Z2647⟩,Z3521⟩,⟨⟨(R u65 Z866 65),Z5793,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z7443 u80 80),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u56 (R u24 Z2866 24) 56),Z3823⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z6440 u85 85),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2239 44),Z7553,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3096,Z4288⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4692,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1501,(R (R (R Z7099 u71 71) u85 85) u104 104),Z1501,Z1501⟩,⟨(R u121 Z2523 121),(R Z7746 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨Z643,Z5261,Z643,Z643⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7357,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2689,Z3601⟩,⟨⟨Z927,(R Z6156 u71 71),Z927,Z927⟩,⟨(R u101 Z1996 101),(R (R Z7463 u80 80) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2930 121),Z3876⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6531,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7589 u85 85) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3149 121),Z4372⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4946,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1528,(R Z7139 u71 71),Z1528,Z1528⟩,⟨Z2577,(R Z7770 u104 104),Z2577,Z2577⟩,Z3326⟩,⟨⟨(R u10 Z684 10),Z5431,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1799,Z7389,Z1799,Z1799⟩,(R u101 Z2740 101),Z3668⟩,⟨⟨(R Z1013 u4 4),(R Z6294 u80 80),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z7485 u80 80),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2947 57),Z4100⟩,⟨⟨(R u27 Z1364 27),Z6588,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2374,(R (R Z7611 u85 85) u104 104),Z2374,Z2374⟩,Z3187,Z4452⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5039,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1549,(R Z7165 u71 71),Z1549,Z1549⟩,⟨Z2593,Z7795,Z2593,Z2593⟩,Z3446⟩,⟨⟨(R Z773 u80 80),(R Z5545 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1883 37),(R (R Z7414 u80 80) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2805 u120 120),Z3749⟩,⟨⟨Z1102,(R Z6372 u104 104),Z1102,Z1102⟩,⟨(R u44 Z2179 44),(R Z7523 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2981 121),Z4188⟩,⟨⟨(R u91 Z1391 91),Z6662,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,Z7700,Z2418,Z2418⟩,Z3207,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1430 91),(R (R Z7076 u71 71) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2451,Z7731,Z2451,Z2451⟩,Z3274⟩,⟨⟨(R u91 Z550 91),(R Z5150 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u24 Z1620 24),(R (R Z7324 u85 85) u104 104),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u56 Z2654 56),Z7840,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3545⟩,⟨⟨Z896,(R (R Z6110 u71 71) u80 80),Z896,Z896⟩,⟨Z1958,(R Z7449 u80 80),Z1958,Z1958⟩,(R u56 Z2871 56),Z3835⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z6494,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u44 Z2246 44),Z7561,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3102 u108 108),Z4308⟩⟩,⟨⟨⟨Z88,Z4724,Z88,Z88⟩,⟨Z1506,(R Z7123 u71 71),Z1506,Z1506⟩,⟨Z2544,Z7756,Z2544,Z2544⟩,Z3302⟩,⟨⟨(R Z666 u69 69),(R Z5330 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7362 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2698 u120 120),Z3632⟩,⟨⟨(R Z934 u66 66),(R Z6233 u80 80),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u57 Z2074 57),(R (R Z7467 u80 80) u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2934 121),Z3883⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6550,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R Z7594 u85 85),Z2325,Z2325⟩,Z3168,Z4388⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4970,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1537,(R Z7143 u71 71),Z1537,Z1537⟩,⟨Z2581,(R Z7774 u104 104),Z2581,Z2581⟩,Z3385⟩,⟨⟨(R u70 Z706 70),Z5443,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1814,(R Z7400 u80 80),Z1814,Z1814⟩,(R u56 Z2766 56),Z3691⟩,⟨⟨(R u68 Z1031 68),(R (R Z6318 u80 80) u104 104),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u10 Z2137 10),(R Z7490 u85 85),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u57 Z2951 57),Z4120⟩,⟨⟨(R u91 Z1378 91),(R Z6606 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,(R Z7627 u85 85),Z2380,Z2380⟩,Z3194,Z4472⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5077,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1560 27),(R Z7171 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,(R Z7806 u104 104),Z2616,Z2616⟩,Z3470⟩,⟨⟨Z781,Z5601,Z781,Z781⟩,⟨(R u101 Z1890 101),(R (R Z7419 u80 80) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 Z2815 56),Z3754⟩,⟨⟨(R u24 Z1110 24),Z6392,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2219 u108 108),Z7528,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4224⟩,⟨⟨(R u27 Z1395 27),Z6693,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,(R Z7706 u104 104),Z2432,Z2432⟩,Z3211,(R Z4563 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1469,(R (R Z7080 u71 71) u80 80),Z1469,Z1469⟩,⟨Z2464,Z7736,Z2464,Z2464⟩,(R u56 Z3279 56)⟩,⟨⟨Z565,Z5208,Z565,Z565⟩,⟨Z1629,Z7343,Z1629,Z1629⟩,⟨(R u56 Z2665 56),Z7844,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3563⟩,⟨⟨Z906,(R Z6126 u71 71),Z906,Z906⟩,⟨(R u37 Z1962 37),(R (R Z7453 u80 80) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 (R u24 Z2875 24) 56),Z3859⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),(R Z6502 u104 104),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u37 Z2284 37),Z7566,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3112 57),Z4324⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4907,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1511,(R Z7128 u71 71),Z1511,Z1511⟩,⟨Z2560,Z7760,Z2560,Z2560⟩,(R Z3311 u120 120)⟩,⟨⟨Z671,(R Z5375 u36 36),Z671,Z671⟩,⟨(R Z1737 u38 38),(R Z7372 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u37 Z2710 37),Z3639⟩,⟨⟨(R u91 Z964 91),Z6250,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2102 121),(R Z7477 u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2939 121),Z4064⟩,⟨⟨(R u10 Z1324 10),Z6558,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2350 u38 38),(R Z7601 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3177,Z4420⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),(R Z5012 u36 36),(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1541,(R (R Z7149 u71 71) u104 104),Z1541,Z1541⟩,⟨Z2585,Z7784,Z2585,Z2585⟩,Z3412⟩,⟨⟨Z726,(R Z5466 u36 36),Z726,Z726⟩,⟨(R u68 Z1848 68),(R Z7405 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2788,Z3726⟩,⟨⟨Z1066,(R Z6338 u80 80),Z1066,Z1066⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z7497 u85 85),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2973 121),Z4148⟩,⟨⟨(R u91 Z1382 91),(R Z6612 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z7688,Z2389,Z2389⟩,Z3199,Z4512⟩⟩,⟨⟨⟨(R u10 Z475 10),(R Z5105 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1580 91),(R Z7297 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,(R Z7810 u104 104),Z2627,Z2627⟩,Z3475⟩,⟨⟨(R Z798 u8 8),(R Z5710 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1895 101),(R Z7434 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2853 u120 120),Z3775⟩,⟨⟨(R u70 Z1141 70),(R Z6412 u85 85),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u44 Z2224 44),Z7535,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4256⟩,⟨⟨(R u27 Z1401 27),(R (R Z7053 u71 71) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2437,(R Z7710 u104 104),Z2437,Z2437⟩,Z3240,(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1496,(R (R Z7087 u71 71) u104 104),Z1496,Z1496⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7742 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3283⟩,⟨⟨Z624,Z5223,Z624,Z624⟩,⟨(R (R Z1656 u80 80) u88 88),Z7352,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2681,Z7852,Z2681,Z2681⟩,Z3574⟩,⟨⟨Z918,(R (R Z6138 u71 71) u104 104),Z918,Z918⟩,⟨(R u37 Z1972 37),(R Z7458 u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2880 56),Z3866⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),Z6522,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u101 Z2307 101),(R Z7583 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121),Z4348⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4912,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1518,(R Z7134 u71 71),Z1518,Z1518⟩,⟨Z2568,Z7765,Z2568,Z2568⟩,(R Z3316 u120 120)⟩,⟨⟨(R u10 Z677 10),Z5418,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1763 u66 66),(R Z7376 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u101 Z2729 101),Z3651⟩,⟨⟨(R u91 Z977 91),Z6270,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R Z7481 u80 80),Z2117,Z2117⟩,(R u121 Z2943 121),(R Z4084 u36 36)⟩,⟨⟨Z1355,Z6564,Z1355,Z1355⟩,⟨(R Z2355 u38 38),(R (R Z7607 u85 85) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3181,Z4436⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5022,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1545,(R Z7160 u71 71),Z1545,Z1545⟩,⟨Z2589,Z7791,Z2589,Z2589⟩,Z3420⟩,⟨⟨Z733,(R Z5532 u36 36),Z733,Z733⟩,⟨(R u37 Z1879 37),(R Z7409 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2801 u120 120),Z3743⟩,⟨⟨(R u24 Z1096 24),Z6358,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z7514 u104 104),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2977 121),Z4164⟩,⟨⟨(R u91 Z1387 91),(R Z6621 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z7694,Z2406,Z2406⟩,Z3203,Z4528⟩⟩,⟨⟨⟨(R u10 Z482 10),Z5118,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1590 91),(R Z7303 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2641,(R Z7815 u104 104),Z2641,Z2641⟩,Z3495⟩,⟨⟨(R Z803 u8 8),(R Z5766 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1901 101),(R Z7439 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2857 u120 120),Z3784⟩,⟨⟨(R u24 Z1152 24),(R Z6426 u85 85),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2230 44),(R Z7542 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u44 Z3069 44),Z4272⟩,⟨⟨(R u91 Z1422 91),(R Z7065 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),Z7723,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3264,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1427 91),(R (R Z7072 u71 71) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2448 44),Z7728,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3271⟩,⟨⟨(R u91 Z544 91),Z5146,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1598 91),Z7311,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2648 56),Z7837,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3522⟩,⟨⟨(R Z878 u85 85),Z5799,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1939 101),(R Z7444 u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u56 Z2867 56),Z3828⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z6441 u85 85),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),Z7557,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3099 u108 108),Z4292⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4700,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1502,(R (R Z7103 u71 71) u85 85),Z1502,Z1502⟩,⟨(R u121 Z2529 121),(R Z7747 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3296⟩,⟨⟨Z644,Z5278,Z644,Z644⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7358,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2693,Z3613⟩,⟨⟨(R Z930 u66 66),(R Z6158 u71 71),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1998 101),(R (R Z7464 u80 80) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2931 121),Z3880⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6534,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),(R Z7591 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121),Z4380⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4952,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1529,(R Z7140 u71 71),Z1529,Z1529⟩,⟨Z2578,(R Z7771 u104 104),Z2578,Z2578⟩,Z3339⟩,⟨⟨Z687,Z5432,Z687,Z687⟩,⟨Z1811,Z7392,Z1811,Z1811⟩,(R Z2748 u85 85),Z3670⟩,⟨⟨(R u68 Z1018 68),(R (R Z6298 u80 80) u85 85),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u44 Z2131 44),(R Z7486 u80 80),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2948 57),Z4104⟩,⟨⟨(R u27 Z1368 27),Z6590,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2376,(R Z7620 u85 85),Z2376,Z2376⟩,Z3188,Z4460⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),Z5059,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1551,(R Z7167 u71 71),Z1551,Z1551⟩,⟨Z2594,(R Z7803 u104 104),Z2594,Z2594⟩,Z3447⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z5548 u36 36),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u37 Z1885 37),(R (R (R Z7415 u80 80) u85 85) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2806,Z3750⟩,⟨⟨Z1104,Z6378,Z1104,Z1104⟩,⟨Z2196,Z7525,Z2196,Z2196⟩,(R u121 Z2982 121),Z4192⟩,⟨⟨(R u91 Z1392 91),Z6665,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,Z7701,Z2427,Z2427⟩,Z3208,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4640,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1446,(R (R Z7077 u71 71) u80 80),Z1446,Z1446⟩,⟨(R u44 Z2453 44),Z7732,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z554 91),Z5194,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u24 Z1621 24),(R Z7328 u85 85),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u56 Z2658 56),Z7841,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3546⟩,⟨⟨Z898,(R (R Z6112 u71 71) u80 80),Z898,Z898⟩,⟨(R u37 Z1959 37),(R Z7450 u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 (R u24 Z2872 24) 56),Z3837⟩,⟨⟨(R u24 Z1202 24),Z6496,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7562,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3103 u108 108),Z4312⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4728,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1507,(R Z7124 u71 71),Z1507,Z1507⟩,⟨Z2553,Z7757,Z2553,Z2553⟩,Z3303⟩,⟨⟨(R Z668 u69 69),Z5341,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1712,Z7366,Z1712,Z1712⟩,(R Z2699 u120 120),Z3633⟩,⟨⟨(R Z935 u66 66),(R Z6234 u80 80),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u121 Z2093 121),(R Z7474 u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2935 121),Z3884⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6552,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R Z7595 u85 85),Z2329,Z2329⟩,Z3172,Z4404⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4972,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1538,(R (R Z7146 u71 71) u104 104),Z1538,Z1538⟩,⟨Z2582,(R Z7775 u104 104),Z2582,Z2582⟩,Z3386⟩,⟨⟨(R u70 Z717 70),Z5452,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1815,(R Z7401 u80 80),Z1815,Z1815⟩,(R u56 Z2768 56),Z3692⟩,⟨⟨(R Z1037 u88 88),(R (R Z6320 u80 80) u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2148,(R Z7491 u85 85),Z2148,Z2148⟩,(R u57 Z2952 57),Z4128⟩,⟨⟨(R u91 Z1379 91),(R Z6608 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z7628 u85 85),Z2382,Z2382⟩,Z3195,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u10 Z462 10),Z5088,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u27 Z1566 27),(R Z7293 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2621,(R Z7807 u104 104),Z2621,Z2621⟩,Z3471⟩,⟨⟨Z783,(R Z5609 u36 36),Z783,Z783⟩,⟨(R u101 Z1891 101),(R (R Z7420 u80 80) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2824,Z3756⟩,⟨⟨(R u70 Z1138 70),Z6393,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z2220 u108 108),Z7529,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4228⟩,⟨⟨(R u27 Z1396 27),Z6701,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2434,(R Z7707 u104 104),Z2434,Z2434⟩,Z3233,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1470,(R (R Z7081 u71 71) u80 80),Z1470,Z1470⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7737,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3280⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5210,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7345 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2675,Z7846,Z2675,Z2675⟩,Z3564⟩,⟨⟨Z908,(R Z6130 u71 71),Z908,Z908⟩,⟨(R u37 Z1969 37),(R Z7455 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 (R u24 Z2877 24) 56),Z3861⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z6503 u104 104),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u37 Z2285 37),(R Z7578 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3116 57),Z4328⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4908,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1512,(R (R Z7129 u71 71) u104 104),Z1512,Z1512⟩,⟨Z2561,Z7761,Z2561,Z2561⟩,(R Z3312 u120 120)⟩,⟨⟨(R u10 Z672 10),(R Z5376 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1759,(R Z7373 u104 104),Z1759,Z1759⟩,(R u37 Z2716 37),Z3642⟩,⟨⟨(R u91 Z967 91),Z6254,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2106 121),(R Z7478 u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2940 121),Z4068⟩,⟨⟨Z1329,Z6560,Z1329,Z1329⟩,⟨(R Z2351 u38 38),(R Z7602 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3178,Z4424⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5013 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1542,(R (R Z7150 u71 71) u104 104),Z1542,Z1542⟩,⟨Z2586,Z7787,Z2586,Z2586⟩,Z3413⟩,⟨⟨Z728,Z5510,Z728,Z728⟩,⟨(R u68 Z1854 68),(R Z7406 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2796,Z3727⟩,⟨⟨Z1067,(R Z6341 u80 80),Z1067,Z1067⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7498 u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2974 121),(R Z4152 u36 36)⟩,⟨⟨(R u91 Z1383 91),(R Z6616 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z7689 u104 104),Z2392,Z2392⟩,Z3200,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u10 Z478 10),Z5106,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1584 91),(R Z7298 u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2630,(R Z7812 u104 104),Z2630,Z2630⟩,Z3488⟩,⟨⟨(R Z799 u8 8),(R Z5754 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1896 101),(R Z7435 u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2854 u120 120),Z3776⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z6414 u85 85),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),Z7536,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4260⟩,⟨⟨(R u27 Z1403 27),(R Z7059 u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,(R Z7711 u104 104),Z2438,Z2438⟩,Z3245,(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1498 u85 85),(R Z7091 u71 71),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),(R Z7743 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3284 56)⟩,⟨⟨Z639,Z5224,Z639,Z639⟩,⟨(R (R Z1657 u80 80) u88 88),Z7353,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2682,Z3575⟩,⟨⟨Z920,(R (R Z6140 u71 71) u104 104),Z920,Z920⟩,⟨(R u37 Z1973 37),(R Z7459 u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2915 57),Z3868⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),Z6524,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u101 Z2310 101),(R Z7585 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121),Z4360⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z4914,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1519,(R Z7135 u71 71),Z1519,Z1519⟩,⟨Z2570,Z7766,Z2570,Z2570⟩,Z3317⟩,⟨⟨(R u10 Z678 10),Z5420,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1765,Z7384,Z1765,Z1765⟩,(R u101 Z2732 101),Z3661⟩,⟨⟨(R u91 Z980 91),Z6280,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2119 44),(R Z7482 u80 80),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2944 121),Z4088⟩,⟨⟨(R Z1356 u74 74),(R Z6570 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2367,(R (R Z7608 u85 85) u104 104),Z2367,Z2367⟩,Z3182,Z4440⟩⟩,⟨⟨⟨Z326,Z5026,Z326,Z326⟩,⟨Z1546,(R Z7161 u71 71),Z1546,Z1546⟩,⟨Z2590,Z7792,Z2590,Z2590⟩,Z3441⟩,⟨⟨Z739,Z5536,Z739,Z739⟩,⟨(R u37 Z1880 37),(R Z7410 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2802 u120 120),Z3745⟩,⟨⟨(R u24 Z1097 24),Z6362,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2170,Z7518,Z2170,Z2170⟩,(R u121 Z2978 121),Z4168⟩,⟨⟨(R u91 Z1388 91),(R Z6624 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z7695,Z2407,Z2407⟩,Z3204,Z4532⟩⟩,⟨⟨⟨(R u10 Z483 10),Z5119,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1591 91),(R Z7304 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2642,(R Z7816 u104 104),Z2642,Z2642⟩,Z3512⟩,⟨⟨(R u1 Z836 1),(R Z5776 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7440 u80 80),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2858,Z3786⟩,⟨⟨(R u24 Z1154 24),(R Z6430 u85 85),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2233 44),(R Z7543 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u44 Z3072 44),(R Z4276 u36 36)⟩,⟨⟨(R u91 Z1423 91),(R Z7066 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,Z7724,Z2443,Z2443⟩,(R u56 Z3266 56),Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4624,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1428 91),(R (R Z7073 u71 71) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,Z7729,Z2449,Z2449⟩,(R u56 Z3272 56)⟩,⟨⟨(R u91 Z546 91),(R Z5148 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1606,(R Z7312 u104 104),Z1606,Z1606⟩,⟨Z2651,Z7838,Z2651,Z2651⟩,Z3524⟩,⟨⟨Z883,Z5820,Z883,Z883⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R Z7445 u80 80) u104 104),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u56 (R u24 Z2868 24) 56),Z3829⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z6442 u85 85),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7558,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3100,Z4296⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4704,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1504,(R Z7118 u71 71),Z1504,Z1504⟩,⟨Z2537,Z7754,Z2537,Z2537⟩,Z3297⟩,⟨⟨Z647,Z5285,Z647,Z647⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7359,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2694 u120 120),Z3614⟩,⟨⟨(R Z932 u66 66),(R Z6160 u71 71),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7465 u80 80) u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2932 121),Z3881⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6538 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R Z7592 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3155,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4965,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1530,(R Z7141 u71 71),Z1530,Z1530⟩,⟨Z2579,(R Z7772 u104 104),Z2579,Z2579⟩,Z3382⟩,⟨⟨(R u10 Z690 10),(R Z5433 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1812,Z7393,Z1812,Z1812⟩,Z2753,Z3689⟩,⟨⟨(R u68 Z1029 68),(R Z6310 u80 80),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z7487 u80 80),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,(R u57 Z2949 57),Z4112⟩,⟨⟨(R u27 Z1371 27),Z6592,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2377,(R Z7621 u85 85),Z2377,Z2377⟩,Z3192,Z4464⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5060,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1554 27),(R Z7168 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2597,(R Z7804 u104 104),Z2597,Z2597⟩,Z3449⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z5552,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7417 u80 80) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 Z2811 56),Z3752⟩,⟨⟨(R u24 Z1106 24),Z6386,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2207,Z7526,Z2207,Z2207⟩,(R u57 (R u27 Z3003 27) 57),Z4204⟩,⟨⟨(R u91 Z1393 91),Z6680,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,Z7702,Z2429,Z2429⟩,Z3209,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1447,(R (R Z7078 u71 71) u80 80),Z1447,Z1447⟩,⟨(R u44 Z2454 44),(R Z7733 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3277⟩,⟨⟨(R u91 Z557 91),Z5196,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u24 Z1623 24),(R Z7329 u85 85),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u56 Z2660 56),Z7842,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3547⟩,⟨⟨Z901,(R Z6114 u71 71),Z901,Z901⟩,⟨(R u37 Z1960 37),(R Z7451 u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2873 56),Z3854⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z6498,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2276,Z7563,Z2276,Z2276⟩,Z3105,Z4316⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4732,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1509,(R Z7125 u71 71),Z1509,Z1509⟩,⟨Z2554,Z7758,Z2554,Z2554⟩,Z3306⟩,⟨⟨(R Z669 u69 69),Z5352,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7367,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2700,Z3635⟩,⟨⟨(R u27 Z945 27),Z6238,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2096 121),(R Z7475 u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2936 121),Z4052⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6554,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2330,(R (R Z7597 u85 85) u104 104),Z2330,Z2330⟩,Z3173,Z4412⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4980,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1539,(R (R Z7147 u71 71) u104 104),Z1539,Z1539⟩,⟨Z2583,Z7782,Z2583,Z2583⟩,Z3388⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5454 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1817,(R Z7402 u80 80),Z1817,Z1817⟩,(R Z2778 u38 38),Z3696⟩,⟨⟨Z1063,(R Z6334 u80 80),Z1063,Z1063⟩,⟨Z2160,(R Z7492 u85 85),Z2160,Z2160⟩,(R u57 Z2953 57),Z4132⟩,⟨⟨(R u91 Z1380 91),(R Z6609 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2383,(R Z7630 u85 85),Z2383,Z2383⟩,Z3197,Z4488⟩⟩,⟨⟨⟨(R u10 Z471 10),Z5102,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1571 27),(R (R Z7294 u80 80) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,(R Z7808 u104 104),Z2623,Z2623⟩,Z3472⟩,⟨⟨Z784,Z5656,Z784,Z784⟩,⟨(R u101 Z1892 101),(R (R Z7421 u80 80) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2845,Z3757⟩,⟨⟨Z1139,(R Z6406 u85 85),Z1139,Z1139⟩,⟨(R Z2221 u108 108),(R Z7531 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4248⟩,⟨⟨(R u27 Z1398 27),Z6704,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,(R Z7708 u104 104),Z2435,Z2435⟩,Z3234,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4664,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1483,(R Z7085 u71 71),Z1483,Z1483⟩,⟨(R (R Z2485 u80 80) u104 104),Z7738,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R u56 Z3281 56)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5211,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1654 u88 88),Z7349,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2676,Z7849,Z2676,Z2676⟩,Z3568⟩,⟨⟨Z913,(R Z6134 u71 71),Z913,Z913⟩,⟨(R u37 Z1970 37),(R Z7456 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 (R u24 Z2878 24) 56),Z3862⟩,⟨⟨(R u24 Z1212 24),(R Z6504 u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z2291 37),(R Z7579 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3118 57),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4910,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1513,(R Z7131 u71 71),Z1513,Z1513⟩,⟨Z2562,Z7763,Z2562,Z2562⟩,(R Z3314 u120 120)⟩,⟨⟨Z674,(R Z5377 u36 36),Z674,Z674⟩,⟨(R Z1760 u66 66),(R Z7374 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u37 Z2719 37),Z3645⟩,⟨⟨(R u91 Z970 91),Z6258,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2109 121),(R Z7479 u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2941 121),Z4072⟩,⟨⟨Z1344,Z6561,Z1344,Z1344⟩,⟨(R Z2353 u38 38),(R Z7604 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3179,Z4428⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5014 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1543,(R (R Z7151 u71 71) u104 104),Z1543,Z1543⟩,⟨Z2587,Z7788,Z2587,Z2587⟩,Z3415⟩,⟨⟨Z729,(R Z5511 u36 36),Z729,Z729⟩,⟨(R u68 Z1860 68),(R Z7407 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2797,Z3729⟩,⟨⟨Z1068,(R Z6344 u80 80),Z1068,Z1068⟩,⟨(R (R Z2167 u74 74) u108 108),Z7512,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2975 121),Z4156⟩,⟨⟨(R u91 Z1384 91),(R Z6618 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z7691,Z2401,Z2401⟩,Z3201,Z4520⟩⟩,⟨⟨⟨(R u10 Z480 10),Z5116,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1585 91),(R (R Z7299 u80 80) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,(R Z7813 u104 104),Z2632,Z2632⟩,Z3489⟩,⟨⟨(R Z801 u8 8),(R Z5761 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1898 101),(R (R Z7436 u80 80) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2855 u120 120),Z3778⟩,⟨⟨Z1148,(R (R Z6418 u85 85) u104 104),Z1148,Z1148⟩,⟨(R u44 Z2227 44),(R Z7540 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3052,Z4264⟩,⟨⟨(R u27 Z1404 27),(R (R Z7060 u71 71) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,Z7720,Z2439,Z2439⟩,Z3259,(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1499 u85 85),(R Z7092 u71 71),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2511,(R Z7744 u104 104),Z2511,Z2511⟩,Z3291⟩,⟨⟨Z640,Z5247,Z640,Z640⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7354 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2687,Z3589⟩,⟨⟨Z922,(R Z6146 u71 71),Z922,Z922⟩,⟨(R u37 Z1974 37),(R Z7460 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2923 57),Z3874⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),Z6525,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u101 Z2311 101),(R Z7587 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121),Z4364⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4915,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1521,(R Z7136 u71 71),Z1521,Z1521⟩,⟨Z2573,Z7767,Z2573,Z2573⟩,Z3319⟩,⟨⟨Z681,(R Z5421 u36 36),Z681,Z681⟩,⟨(R Z1787 u36 36),Z7387,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 Z2734 101),Z3663⟩,⟨⟨Z989,Z6282,Z989,Z989⟩,⟨(R u44 Z2128 44),(R Z7483 u80 80),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2945 121),Z4092⟩,⟨⟨(R Z1357 u74 74),(R Z6572 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2368,(R (R Z7609 u85 85) u104 104),Z2368,Z2368⟩,Z3184,Z4444⟩⟩,⟨⟨⟨Z406,Z5029,Z406,Z406⟩,⟨Z1547,(R Z7163 u71 71),Z1547,Z1547⟩,⟨Z2591,Z7793,Z2591,Z2591⟩,Z3443⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z5542 u36 36),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u37 Z1881 37),(R (R Z7412 u80 80) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2803 u120 120),Z3746⟩,⟨⟨(R u24 Z1099 24),Z6364,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z2172 44),Z7521,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2979 121),Z4180⟩,⟨⟨(R u91 Z1389 91),(R Z6626 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z7696,Z2414,Z2414⟩,Z3205,Z4536⟩⟩,⟨⟨⟨(R u10 Z484 10),Z5127,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1592 91),(R Z7305 u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,(R Z7817 u104 104),Z2644,Z2644⟩,Z3517⟩,⟨⟨(R u1 Z842 1),(R Z5780 u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1936 101),(R Z7441 u80 80),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 Z2862 56),Z3787⟩,⟨⟨(R u24 Z1158 24),(R Z6434 u85 85),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2235 44),(R Z7544 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3074,Z4280⟩,⟨⟨(R u91 Z1424 91),(R (R Z7068 u71 71) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z7725,Z2444,Z2444⟩,Z3268,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4628,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1429 91),(R (R (R Z7074 u71 71) u80 80) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2450,Z7730,Z2450,Z2450⟩,(R u56 Z3273 56)⟩,⟨⟨(R u91 Z548 91),(R Z5149 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u24 Z1614 24),Z7316,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u56 Z2652 56),Z7839,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3525⟩,⟨⟨Z894,(R Z6106 u71 71),Z894,Z894⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z7447 u80 80),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u56 (R u24 Z2869 24) 56),Z3830⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z6446 u85 85),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7559,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3101 u108 108),Z4304⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1505,(R (R Z7120 u71 71) u104 104),Z1505,Z1505⟩,⟨Z2541,Z7755,Z2541,Z2541⟩,Z3300⟩,⟨⟨(R Z665 u69 69),Z5316,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7360,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2695 u120 120),Z3619⟩,⟨⟨(R Z933 u66 66),(R Z6161 u71 71),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u57 Z2067 57),(R (R Z7466 u80 80) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2933 121),Z3882⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6546,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7593 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3158,Z4387⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4968,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1535,(R Z7142 u71 71),Z1535,Z1535⟩,⟨Z2580,(R Z7773 u104 104),Z2580,Z2580⟩,Z3384⟩,⟨⟨(R u70 Z705 70),Z5441,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1813,Z7395,Z1813,Z1813⟩,(R u56 Z2764 56),Z3690⟩,⟨⟨Z1030,(R Z6314 u80 80),Z1030,Z1030⟩,⟨(R u10 Z2135 10),(R Z7488 u80 80),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z2950 57),Z4116⟩,⟨⟨(R u27 Z1377 27),Z6593,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,(R Z7624 u85 85),Z2379,Z2379⟩,Z3193,Z4468⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5062,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1559 27),(R Z7170 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2600,(R Z7805 u104 104),Z2600,Z2600⟩,Z3469⟩,⟨⟨Z780,Z5599,Z780,Z780⟩,⟨(R u101 Z1889 101),(R (R Z7418 u80 80) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2813 56),Z3753⟩,⟨⟨(R u24 Z1108 24),Z6388,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2217 u108 108),Z7527,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4216 u36 36)⟩,⟨⟨Z1394,Z6692,Z1394,Z1394⟩,⟨Z2430,Z7704,Z2430,Z2430⟩,Z3210,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4648,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1455,(R (R Z7079 u71 71) u80 80),Z1455,Z1455⟩,⟨Z2455,Z7735,Z2455,Z2455⟩,(R u56 Z3278 56)⟩,⟨⟨(R u91 Z558 91),Z5197,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u24 Z1626 24),(R Z7330 u85 85),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2662,Z7843,Z2662,Z2662⟩,Z3550⟩,⟨⟨Z904,(R (R Z6118 u71 71) u85 85),Z904,Z904⟩,⟨(R u37 Z1961 37),(R Z7452 u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 (R u24 Z2874 24) 56),Z3858⟩,⟨⟨(R u24 Z1206 24),(R Z6501 u104 104),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2278 37),Z7564,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57),Z4320⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4905,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1510,(R Z7127 u71 71),Z1510,Z1510⟩,⟨Z2557,Z7759,Z2557,Z2557⟩,Z3309⟩,⟨⟨(R Z670 u69 69),(R Z5373 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7371 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u37 Z2703 37),Z3637⟩,⟨⟨(R u27 Z954 27),(R Z6242 u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2100 121),(R Z7476 u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2937 121),Z4060⟩,⟨⟨Z1307,Z6556,Z1307,Z1307⟩,⟨Z2348,(R Z7599 u85 85),Z2348,Z2348⟩,Z3174,Z4416⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z5003,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1540,(R (R Z7148 u71 71) u104 104),Z1540,Z1540⟩,⟨Z2584,Z7783,Z2584,Z2584⟩,Z3390⟩,⟨⟨Z724,Z5462,Z724,Z724⟩,⟨Z1847,(R (R Z7403 u80 80) u104 104),Z1847,Z1847⟩,Z2786,Z3718⟩,⟨⟨Z1065,(R Z6336 u80 80),Z1065,Z1065⟩,⟨(R Z2164 u108 108),(R (R Z7493 u85 85) u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2954 57),Z4140⟩,⟨⟨(R u91 Z1381 91),(R Z6611 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R Z7631 u85 85),Z2388,Z2388⟩,Z3198,Z4496⟩⟩,⟨⟨⟨(R u10 Z472 10),Z5104,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1572 27),(R Z7296 u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2626,(R Z7809 u104 104),Z2626,Z2626⟩,Z3473⟩,⟨⟨Z787,(R Z5708 u36 36),Z787,Z787⟩,⟨(R u101 Z1894 101),(R (R Z7422 u80 80) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2850,Z3773⟩,⟨⟨(R u70 Z1140 70),(R Z6410 u85 85),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2222,Z7534,Z2222,Z2222⟩,(R u121 (R u91 Z3038 91) 121),Z4252⟩,⟨⟨(R u27 Z1400 27),Z6712,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2436 44),(R Z7709 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3239,(R Z4572 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1495 u85 85),(R Z7086 u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7739,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,(R u56 Z3282 56)⟩,⟨⟨Z618,Z5215,Z618,Z618⟩,⟨(R Z1655 u80 80),Z7351,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2677,Z7851,Z2677,Z2677⟩,Z3572⟩,⟨⟨Z916,(R Z6136 u71 71),Z916,Z916⟩,⟨(R u37 Z1971 37),(R Z7457 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u56 (R u24 Z2879 24) 56),Z3864⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),Z6518,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u101 Z2304 101),(R (R Z7580 u85 85) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121),Z4336⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4911 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1516,(R Z7133 u71 71),Z1516,Z1516⟩,⟨Z2563,Z7764,Z2563,Z2563⟩,(R Z3315 u120 120)⟩,⟨⟨Z675,(R Z5379 u36 36),Z675,Z675⟩,⟨(R Z1761 u66 66),(R Z7375 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u37 Z2720 37),Z3647⟩,⟨⟨(R u91 Z971 91),(R Z6263 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2112,(R Z7480 u80 80),Z2112,Z2112⟩,(R u121 Z2942 121),Z4080⟩,⟨⟨(R Z1354 u74 74),Z6562,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2354 u38 38),(R (R Z7606 u85 85) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3180,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5021,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1544,(R Z7159 u71 71),Z1544,Z1544⟩,⟨Z2588,Z7789,Z2588,Z2588⟩,Z3417⟩,⟨⟨Z732,Z5521,Z732,Z732⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7408 u80 80),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2800 u120 120),Z3742⟩,⟨⟨Z1095,(R Z6350 u85 85),Z1095,Z1095⟩,⟨(R Z2168 u74 74),Z7513,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2976 121),Z4160⟩,⟨⟨(R u91 Z1385 91),(R Z6620 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z7693,Z2404,Z2404⟩,Z3202,Z4524⟩⟩,⟨⟨⟨(R u10 Z481 10),(R Z5117 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1586 91),(R Z7302 u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,(R Z7814 u104 104),Z2639,Z2639⟩,Z3491⟩,⟨⟨(R Z802 u8 8),(R Z5765 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1899 101),(R Z7438 u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2856 u120 120),Z3780⟩,⟨⟨(R u24 Z1151 24),(R (R Z6420 u85 85) u104 104),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2229 44),(R Z7541 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u44 Z3066 44),Z4268⟩,⟨⟨(R u91 Z1421 91),(R Z7064 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2440 44),Z7722,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3260,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4688,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1500,(R (R Z7097 u71 71) u85 85),Z1500,Z1500⟩,⟨(R u121 Z2516 121),(R Z7745 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3293⟩,⟨⟨Z642,Z5252,Z642,Z642⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7356,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2688,Z3599⟩,⟨⟨Z924,(R Z6154 u71 71),Z924,Z924⟩,⟨(R u101 Z1995 101),(R (R Z7462 u80 80) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2929 57),Z3875⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6529,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R Z7588 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3144 121),Z4368⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4938,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1527,(R (R Z7137 u71 71) u104 104),Z1527,Z1527⟩,⟨Z2574,Z7768,Z2574,Z2574⟩,Z3321⟩,⟨⟨(R u10 Z683 10),Z5422,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1788 u36 36),Z7388,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 Z2738 101),Z3666⟩,⟨⟨(R u24 Z1002 24),Z6285,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z2129 44),(R Z7484 u80 80),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2946,Z4096⟩,⟨⟨(R Z1358 u74 74),Z6578,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2371,(R (R Z7610 u85 85) u104 104),Z2371,Z2371⟩,Z3186,Z4448⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z5033,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1548,(R Z7164 u71 71),Z1548,Z1548⟩,⟨Z2592,Z7794,Z2592,Z2592⟩,Z3445⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z5544 u36 36),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u37 Z1882 37),(R (R Z7413 u80 80) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2804,Z3747⟩,⟨⟨Z1100,(R Z6370 u104 104),Z1100,Z1100⟩,⟨(R u44 Z2175 44),Z7522,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2980 121),Z4184⟩,⟨⟨(R u91 Z1390 91),(R Z6628 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R Z7697 u104 104),Z2415,Z2415⟩,Z3206,Z4544⟩⟩,⟨⟨⟨(R u10 Z485 10),Z5139,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1596 91),(R Z7306 u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7833,Z2646,Z2646⟩,Z3519⟩,⟨⟨(R u65 Z859 65),Z5789,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1937 101),(R Z7442 u80 80),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u56 (R u24 Z2863 24) 56),Z3811⟩,⟨⟨Z1164,(R Z6438 u85 85),Z1164,Z1164⟩,⟨(R u44 Z2236 44),(R Z7545 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3089,Z4284⟩,⟨⟨(R u91 Z1425 91),(R (R (R Z7069 u71 71) u80 80) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z7726,Z2445,Z2445⟩,(R u56 Z3269 56),Z4612⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23707 ok23707)
