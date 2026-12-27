import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s41278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 9445624786226239815748) (lf 57349)) (node (lf 101166882300070) (lf 1135032463510175844) (lf 101166882300070) (lf 101166882300070)) (node (lf 1859779) (lf 1008911882130030650) (lf 1859779) (lf 1859779)) (node (lf 9298240007367613317292) (lf 7305577260705321746440) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9740205143286557491204) (lf 3539287) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 792708304630841352) (lf 15906480325) (lf 15906480325)) (node (lf 2007267) (lf 9445399575458545303564) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 10201096216) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 1135030261601239064) (lf 1564851) (lf 1564851)) (node (lf 5839052823) (lf 1112485874916261908) (lf 5839052823) (lf 5839052823)) (node (lf 17114816699) (lf 8707655914397899292686) (lf 17114816699) (lf 17114816699))) (node (node (lf 253975) (lf 123158389964846) (lf 253975) (lf 253975)) (node (lf 139101174472885) (lf 9298059825442386935848) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681093) (lf 13154312260) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303956119745) (lf 846773490995822628) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335431) (lf 3408183) (lf 140750776959046) (lf 1335431)) (node (lf 4094009381) (lf 109961363914776) (lf 4094009381) (lf 4094009381)) (node (lf 98530627489893313900199942) (lf 9371900858127027437632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735727) (lf 7674638242969750470664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 147337511018500) (lf 3391845) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318524526761) (lf 109964048269376) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 1071931486091722760) (lf 16040730831) (lf 16040730831)) (node (lf 8121131093) (lf 8781442889593360089100) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 1835075) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 9371720694350722990108) (lf 4362543129) (lf 4362543129)) (node (lf 15101239449) (lf 1071955127537877012) (lf 15101239449) (lf 15101239449)) (node (lf 141304224719085) (lf 9445624756539425865742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 158333969612824) (lf 1135014320561684532) (lf 158333969612824) (lf 158333969612824)) (node (lf 4362592287) (lf 7822203208151649861676) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720846502) (lf 1112519963132674118) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3358983) (lf 1153029265336860708) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 131951865233436) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477220814650114056) (lf 9150621005030519259220) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 70926084202545) (lf 8707754990291166740488) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 95668115988614) (lf 3342703) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 1112503466565697548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16443547829) (lf 8781541968785162420236) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 954870333587488792) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 1080987066341130268) (lf 1531963) (lf 1531963)) (node (lf 23354900564) (lf 135805524607012) (lf 23354900564) (lf 23354900564)) (node (lf 9445881521099734106302) (lf 1153002877057531924) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 15972810803) (lf 16846266603) (lf 16846266603)) (node (lf 3162383) (lf 103365904662576) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 4764917767) (lf 4764917767)) (node (lf 4228243471) (lf 125355600674856) (lf 4228243471) (lf 4228243471)) (node (lf 876611) (lf 9298194966416557129828) (lf 876611) (lf 876611)) (node (lf 141303419347121) (lf 6936615359831718608908) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460757) (lf 138554572243056) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933445) (lf 882803942785318926) (lf 5704933445) (lf 5704933445)) (node (lf 17249018101) (lf 7305577264003856629774) (lf 17249018101) (lf 17249018101))) (node (node (lf 4093878293) (lf 878307491728326696) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311925) (lf 1008900885805629480) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181492323) (lf 1071953476324278320) (lf 7181492323) (lf 7181492323)) (node (lf 141304359002361) (lf 9445615752638705991700) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11745419399) (lf 1117009268907638868) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 9150539919346505515054) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 76974940848136) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490073) (lf 140749300564016) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 129755526299716) (lf 155655)) (node (lf 101166882300040) (lf 1117024662070427760) (lf 101166882300040) (lf 101166882300040)) (node (lf 11953868501719538221060) (lf 9150539925943575281722) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129856929839) (lf 8781316786604770230280) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 891811141637423112) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 891789696731217932) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 6420223628153316507676) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 891811142442729492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 103363622961166) (lf 2072701) (lf 2072701))) (node (node (lf 4228112399) (lf 1116999921649516590) (lf 4228112399) (lf 4228112399)) (node (lf 103915996946589) (lf 9298113868637915480104) (lf 103915996946589) (lf 103915996946589)) (node (lf 129757741859012) (lf 1153029268759904324) (lf 129757741859012) (lf 129757741859012)) (node (lf 9482770506747171569856) (lf 11811553316) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1597603) (lf 3359035) (lf 129756331606096) (lf 1597603)) (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (node (lf 8486466157489772093634) (lf 1135030264285593664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203773255855) (lf 7231970428395444469768) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 94568470126724) (lf 3424615) (lf 94568470126724) (lf 94568470126724)) (node (lf 132503030849705) (lf 136352327729216) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714383) (lf 1112470481216372748) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 103363488743436) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 15101141145) (lf 103358119960612) (lf 15101141145) (lf 15101141145)) (node (lf 1153060609606975724) (lf 129751902421006) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6644080675) (lf 954870335869190202) (lf 6644080675) (lf 6644080675)) (node (lf 8523341883) (lf 7379508371979579588652) (lf 8523341883) (lf 8523341883)) (node (lf 1925227) (lf 13960110160) (lf 1925227) (lf 1925227)) (node (lf 3178761) (lf 1071965570347876388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 103365905588364) (lf 92369580261406) (lf 103365905588364) (lf 103365905588364)) (node (lf 13490512069) (lf 9298276022413756923988) (lf 13490512069) (lf 13490512069)) (node (lf 62129722499121) (lf 8707800026287440527368) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927837191354310790) (lf 3359091) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417811) (lf 15302656100) (lf 417811) (lf 417811)) (node (lf 1080987069898670280) (lf 16577036300) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1040503) (lf 8781587004781436207116) (lf 1040503) (lf 1040503))) (node (node (lf 12550660253) (lf 1116999920173121560) (lf 12550660253) (lf 12550660253)) (node (lf 1126004373065261234) (lf 9150620974244193681436) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 191323345420316) (lf 882803945067020336) (lf 191323345420316) (lf 191323345420316)) (node (lf 2105473) (lf 96766955749396) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 123158725681224) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 8486529189186280128556) (lf 4362575929) (lf 4362575929)) (node (lf 1941613) (lf 17181335680) (lf 1941613) (lf 1941613)) (node (lf 3293455) (lf 107763951239216) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 139649252048936) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794253) (lf 9298276032309361573990) (lf 1794253) (lf 1794253)) (node (lf 1153054011731837104) (lf 8707502790911056789516) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 139654889193596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5704818709) (lf 936847138313863182) (lf 5704818709) (lf 5704818709)) (node (lf 2056315) (lf 9445399576558056931342) (lf 2056315) (lf 2056315))) (node (node (lf 499741) (lf 1026927928699289640) (lf 499741) (lf 499741)) (node (lf 95509714816837451367415836) (lf 7822203205952626606120) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789603) (lf 891816092325429308) (lf 15369789603) (lf 15369789603)) (node (lf 141304358969537) (lf 8781541973183208931348) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1384489) (lf 1026938375871692886) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 9150611976940543574062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307900350637) (lf 639585916293333000) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244321) (lf 8707746011679214305340) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 9445795923012080205892) (lf 548883)) (node (lf 1342130966160048162) (lf 1144052856904466556) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7822338331541218279556) (lf 9298185936127558189114) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324327) (lf 882780298319003656) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 756688309476966532) (lf 3211615) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446957) (lf 126455917625396) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465167) (lf 1112503466297262088) (lf 5436465167) (lf 5436465167)) (node (lf 2056371) (lf 1071933684510392332) (lf 2056371) (lf 2056371))) (node (node (lf 5838675991) (lf 13087637548) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 8486258964412544385052) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 1112503467102568468) (lf 14430150809) (lf 14430150809)) (node (lf 70926889492541) (lf 107761669537806) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080612377) (lf 900827139937992756) (lf 2080612377) (lf 2080612377)) (node (lf 7084401006900703232156) (lf 1080987067146436648) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 1112503470458011718) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 891816085010481188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 9445795929609149972560) (lf 1409359877)) (node (lf 59926672416805) (lf 95667980976156) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466157489704943750) (lf 9298239982621621616704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762365821102) (lf 7305793433487435923464) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607917) (lf 125357748158536) (lf 132504104607917) (lf 132504104607917)) (node (lf 184723389923400) (lf 792710508217499660) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980582645) (lf 7674728317161321299980) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410069) (lf 16913031292) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 1008923978503880856) (lf 114354578415652) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1139548161054703804) (lf 9445795893325266255886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 124256760676515) (lf 954870336271843392) (lf 124256760676515) (lf 124256760676515)) (node (lf 12953575599) (lf 7084387488397454164012) (lf 12953575599) (lf 12953575599)) (node (lf 893035) (lf 1062963873282097232) (lf 893035) (lf 893035)) (node (lf 3293449) (lf 1071971067906097188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 129754989961356) (lf 94569274638376) (lf 129754989961356) (lf 129754989961356)) (node (lf 13490512009) (lf 1135032465456332900) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323012656) (lf 130851011411976) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10109185075051545919507) (lf 3506547) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1466515) (lf 16913268860) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 1112518859728715788) (lf 5839151123) (lf 5839151123)) (node (lf 2089207) (lf 140746884644876) (lf 2089207) (lf 2089207))) (node (node (lf 14698373279) (lf 878297595318222876) (lf 14698373279) (lf 14698373279)) (node (lf 68723839311931) (lf 9372026939125384740892) (lf 68723839311931) (lf 68723839311931)) (node (lf 192422991282206) (lf 936847140595564592) (lf 192422991282206) (lf 192422991282206)) (node (lf 70927023808625) (lf 7305757411287486660628) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 3154436131) (lf 1117002671837872200) (lf 3154436131) (lf 3154436131)) (node (lf 4362543153) (lf 9150666019036560490540) (lf 4362543153) (lf 4362543153)) (node (lf 68726792478765) (lf 5239505895649074839560) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522835) (lf 108863462883376) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 105564659515436) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925327) (lf 9372081032898448162936) (lf 1925327) (lf 1925327)) (node (lf 958515) (lf 6493920523659648335884) (lf 958515) (lf 958515))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417831) (lf 1008898685708599320) (lf 417831) (lf 417831)) (node (lf 14295916741) (lf 16577052686) (lf 14295916741) (lf 14295916741)) (node (lf 8523833403) (lf 9529753614) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878285) (lf 878307491996762156) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187741) (lf 7084387486198430908456) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 12617441340) (lf 1876069) (lf 1876069)) (node (lf 141304224751857) (lf 8781587009179482718228) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 31339370061861) (lf 126458871177318) (lf 31339370061861) (lf 31339370061861)) (node (lf 1597507) (lf 7084387492795500675124) (lf 1597507) (lf 1597507)) (node (lf 139104396091565) (lf 78074452492296) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195173) (lf 114361826410556) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 8781587036667273412678) (lf 1204357)) (node (lf 3288703013) (lf 95667712540696) (lf 3288703013) (lf 3288703013)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 1071931485487136776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 900812294652502150) (lf 3514795) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11216124826914795126824) (lf 139650057355316) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 909391) (lf 16577003528) (lf 909391) (lf 909391)) (node (lf 9224480056518695862450) (lf 7305703363693911605260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 6862963500321660567580) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 16577101844) (lf 16711868617) (lf 16711868617)) (node (lf 114852675792889672658419772) (lf 7674737325460087685134) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297071879068287000) (lf 1026927929504596020) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298010295745849426076) (lf 9150666016837537234984) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143526599) (lf 1062958370958917683) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293443) (lf 891820483057057828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 140753461313646) (lf 2483134469)) (node (lf 33538124849165) (lf 109961632350236) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453641) (lf 9372081002112122585152) (lf 44535120453641) (lf 44535120453641)) (node (lf 70926084202605) (lf 8781532959386884407304) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1216014783430770703) (lf 3211631) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080961229026328744) (lf 138551887888456) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085556937) (lf 1112496869495832588) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549861) (lf 9445615748240659480588) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 878297595049787416) (lf 10268893333) (lf 10268893333)) (node (lf 12416524441) (lf 9150539909450900865052) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867118911640) (lf 1466404) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 115457138711704186634747966) (lf 936830091722522644) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 8412580083304722071596) (lf 12819325087) (lf 12819325087)) (node (lf 876643) (lf 15838576691) (lf 876643) (lf 876643)) (node (lf 3244301) (lf 17180917796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 4228259887) (lf 105564391079976) (lf 4228259887) (lf 4228259887)) (node (lf 14027399305) (lf 1144046261780856944) (lf 14027399305) (lf 14027399305)) (node (lf 141303419363537) (lf 9445804897225986129928) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1728659) (lf 3408249) (lf 1728659) (lf 1728659)) (node (lf 93091568025198314593337364) (lf 131956831289446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 78068748419086) (lf 14698602707) (lf 14698602707)) (node (lf 1693423836756623476) (lf 666610812592488462) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 119859250954386) (lf 123158389833758) (lf 119859250954386) (lf 119859250954386)) (node (lf 68723570860077) (lf 6641602572536254922782) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821457) (lf 11812134960) (lf 17248821457) (lf 17248821457)) (node (lf 70926889590849) (lf 7674728321559367811092) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766215) (lf 123159530987604) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744829) (lf 9372080991117006307372) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792429613) (lf 6936606350433440595976) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326229) (lf 8707800048277673082928) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 125355869110316) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1053962173398220994) (lf 806222407751811080) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 679987) (lf 7674512144379207122956) (lf 679987) (lf 679987))) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 1008911879848329240) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 1152999578523328526) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 7231916388498450808846) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 1144021519279570988) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 8855301938875533361192) (lf 103916399599773) (lf 103916399599773)) (node (lf 64328208785445) (lf 936856486645727300) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224686273) (lf 140747421515796) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10920724719606218145800) (lf 139653010710654) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 811075) (lf 9298023803242437673012) (lf 811075) (lf 811075)) (node (lf 9298240007368016167084) (lf 666607514057605128) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3326245) (lf 7674737355146901635140) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 114362363281476) (lf 155653)) (node (lf 96768366002312) (lf 1144039662764933220) (lf 96768366002312) (lf 96768366002312)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 7674512142180183867400) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152082650513412) (lf 3178845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189365801) (lf 105564793733166) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 846751500763291656) (lf 13758931085) (lf 13758931085)) (node (lf 2007251) (lf 792710503452672012) (lf 2007251) (lf 2007251))) (node (node (lf 6641530511650192507012) (lf 13087473688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 9298185917435860516888) (lf 1466535) (lf 1466535)) (node (lf 12618104419007622332438) (lf 846775146168942612) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846250171) (lf 8781442890692871716878) (lf 16846250171) (lf 16846250171))) (node (node (lf 253967) (lf 1026927929101942830) (lf 253967) (lf 253967)) (node (lf 106115557073053) (lf 1008922876038512680) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081079493) (lf 16577495108) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303419248833) (lf 882802288551657508) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597575) (lf 3424567) (lf 8781713137456840015942) (lf 1597575)) (node (lf 3020201997) (lf 15033630744) (lf 3020201997) (lf 3020201997)) (node (lf 98531217785703672605851654) (lf 1026943873228505152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 96766150443016) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 147337511141389) (lf 3457381) (lf 147337511141389) (lf 147337511141389)) (node (lf 106114751783085) (lf 15033958464) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448463) (lf 1152996279987888136) (lf 14027448463) (lf 14027448463)) (node (lf 8121131061) (lf 9445525676248111906828) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 1835203) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 8855220867485170778140) (lf 8120705081) (lf 8120705081)) (node (lf 16711852233) (lf 96760446189604) (lf 16711852233) (lf 16711852233)) (node (lf 141304224719037) (lf 114358739402766) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 158333969596440) (lf 1144021519816441908) (lf 158333969596440) (lf 158333969596440)) (node (lf 8523358271) (lf 8412499018511429255212) (lf 8523358271) (lf 8523358271)) (node (lf 1108012517094375590) (lf 1153030368271532102) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3383707) (lf 936857579513495588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 136349911810076) (lf 130304812916909) (lf 130304812916909)) (node (lf 1477224663142154248) (lf 9150666041026793046100) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856716849) (lf 8781541966586139164680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113260302033030) (lf 3441009) (lf 113260302033030) (lf 113260302033030)) (node (lf 434227) (lf 15034138710) (lf 434227) (lf 434227)) (node (lf 1008921229322191048) (lf 9395658764) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443416757) (lf 9445624755439914237964) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393353) (lf 123158389784600) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091634) (lf 1117015863360159772) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 23354572828) (lf 130849266098212) (lf 23354572828) (lf 23354572828)) (node (lf 1153061709118619838) (lf 7231916391796985692180) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 1026943871886327852) (lf 1581121) (lf 1581121)) (node (lf 16040943843) (lf 15973376110) (lf 16040943843) (lf 16040943843)) (node (lf 3211535) (lf 8707709976285125509168) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79187223900077411688054791) (lf 3342667) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7449468943) (lf 131952670539816) (lf 7449468943) (lf 7449468943)) (node (lf 181426532761666) (lf 9298240002412830916708) (lf 181426532761666) (lf 181426532761666)) (node (lf 132507057660081) (lf 7305550241306580729868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571348) (lf 139654083887216) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5704933397) (lf 882783600276701198) (lf 5704933397) (lf 5704933397)) (node (lf 16712114361) (lf 81373390077966) (lf 16712114361) (lf 16712114361))) (node (node (lf 237589) (lf 900827139132686376) (lf 237589) (lf 237589)) (node (lf 68723839311917) (lf 9371720700947792756776) (lf 68723839311917) (lf 68723839311917)) (node (lf 106993846205060452603936802) (lf 1112519961656279088) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304359002337) (lf 7674737328758622568468) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 1035951071275302958) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314358828) (lf 8707493781512778776584) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522841) (lf 8781713125362212110384) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286727) (lf 3440943) (lf 130855037943876) (lf 286727)) (node (lf 3959808045) (lf 1135039060579942512) (lf 3959808045) (lf 3959808045)) (node (lf 11953940559313576148996) (lf 9298113878533520130106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826572574823) (lf 9445399573259522048008) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 110512261111943) (lf 3293533) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 1112497968739041288) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 936825693676011532) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 11274838056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023615) (lf 6641584557038233780252) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 936830091722645524) (lf 15101255893) (lf 15101255893)) (node (lf 8389615725) (lf 8781496933888400261134) (lf 8389615725) (lf 8389615725))) (node (node (lf 10671546511) (lf 1135014320159031342) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971885) (lf 9371900844932887904296) (lf 139100905971885) (lf 139100905971885)) (node (lf 134155788370116) (lf 1153057307447263300) (lf 134155788370116) (lf 134155788370116)) (node (lf 9482770506746634698944) (lf 1062946276330831908) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 873787397950718084) (lf 3391803) (lf 130855843250256) (lf 873787397950718084)) (node (lf 7315234829) (lf 139648178307096) (lf 7315234829) (lf 7315234829)) (node (lf 7896134315035445444742) (lf 1144037463540351040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372026984762366017742) (lf 7305757404690416893960) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112160656171140) (lf 3539303) (lf 112160656171140) (lf 112160656171140)) (node (lf 132504104607919) (lf 138551351017536) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 98415686221836) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 8707709956493916209164) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 16107724912) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 7822257242551085383708) (lf 12953526453) (lf 12953526453)) (node (lf 16711950489) (lf 103366105989156) (lf 16711950489) (lf 16711950489)) (node (lf 9445872513900345131196) (lf 130851414065166) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 1026927929907249210) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 8412526040109193527340) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 13959618640) (lf 7449976939) (lf 7449976939)) (node (lf 3211529) (lf 1153030364848504868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 129754989985965) (lf 95668115193886) (lf 129754989985965) (lf 129754989985965)) (node (lf 110514274869385) (lf 9372062998708729348180) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926083956785) (lf 8781587002582412951560) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 15436873830) (lf 1482931) (lf 1482931)) (node (lf 1080987069898653896) (lf 1062926485121556492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974951) (lf 9445669791436188024844) (lf 974951) (lf 974951))) (node (node (lf 14698143901) (lf 1135014318682636312) (lf 14698143901) (lf 14698143901)) (node (lf 1548349) (lf 9298194926834138529820) (lf 1548349) (lf 1548349)) (node (lf 8523538463) (lf 891809491229130800) (lf 8523538463) (lf 8523538463)) (node (lf 70927023841401) (lf 8707655917696434176020) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2751782947) (lf 1026930679290298440) (lf 2751782947) (lf 2751782947)) (node (lf 4362575921) (lf 9150611975841031946284) (lf 4362575921) (lf 4362575921)) (node (lf 68727060930667) (lf 17180917879) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326223) (lf 8707746005082144538672) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 95669054717996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925325) (lf 9298276037806919712880) (lf 1925325) (lf 1925325)) (node (lf 1085498367919390896) (lf 8781289767206029213708) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 6198808653873847435288) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7852433429) (lf 9529876494) (lf 7852433429) (lf 7852433429)) (node (lf 8523849851) (lf 792711602964299790) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537050976269) (lf 1080971124227833896) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 9297942731852075089960) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772475619) (lf 1112497972228702268) (lf 15772475619) (lf 15772475619)) (node (lf 141304358904033) (lf 9445624759837960749076) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 26940786663461) (lf 1080981571400237142) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151792) (lf 9371972905825460846638) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127639725) (lf 6493893499862860808200) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277089) (lf 8781532987974186729532) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 9445804930211334963268) (lf 548899)) (node (lf 1342130966965354530) (lf 85772107743256) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8412634141899923931268) (lf 9298194943326812946490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324271) (lf 936823494652755976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900803497552822404) (lf 3277151) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (node (lf 647239) (lf 9127223304) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 1152998479011020812) (lf 1859795) (lf 1859795))) (node (node (lf 5838659603) (lf 13087653934) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361316282518) (lf 9297915703657241051164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 9932529684) (lf 15101255881) (lf 15101255881)) (node (lf 8658067517) (lf 8707745986390446866446) (lf 8658067517) (lf 8658067517))) (node (node (lf 4362330141) (lf 954870335466537012) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808194401697964) (lf 1135030262674980904) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808136231) (lf 13288128563) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195139) (lf 12616957988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 9445804936808404729936) (lf 2483101701)) (node (lf 33538393350157) (lf 98966515908636) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 9372026958916594040896) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 7674728314962298044424) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 126457259802696) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271052884099144) (lf 846775145632071692) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712114405) (lf 107761535320076) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410057) (lf 17047249022) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 9371783744745506291740) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227672) (lf 114361222430756) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153060609204256956) (lf 792714901499183124) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 55528088969251) (lf 963877535526600768) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 7822257251347178405932) (lf 12953575583) (lf 12953575583)) (node (lf 7449960547) (lf 1062963869255565392) (lf 7449960547) (lf 7449960547)) (node (lf 3326217) (lf 1153035862406725668) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025420) (lf 95668786282536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399365) (lf 1080990369439416422) (lf 14027399365) (lf 14027399365)) (node (lf 141303419363565) (lf 140746616209416) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 17047486590) (lf 1482805) (lf 1482805)) (node (lf 12470386349580669698066) (lf 1071955127001006092) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2023655) (lf 8781713105571002810380) (lf 2023655) (lf 2023655))) (node (node (lf 102265185861778) (lf 123158389817372) (lf 102265185861778) (lf 102265185861778)) (node (lf 33539064504365) (lf 9298275991627431346204) (lf 33539064504365) (lf 33539064504365)) (node (lf 192422991216670) (lf 1112503468981616688) (lf 192422991216670) (lf 192422991216670)) (node (lf 70927023808577) (lf 103364025614356) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6912598055) (lf 1135017070347386952) (lf 6912598055) (lf 6912598055)) (node (lf 8657575985) (lf 9298239971626505338924) (lf 8657575985) (lf 8657575985)) (node (lf 68727060930661) (lf 5460866824533992112136) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195157) (lf 8707755012281399296048) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 109962706092076) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 2023475) (lf 1794243) (lf 1794243)) (node (lf 1007715) (lf 6936642381429482881036) (lf 1007715) (lf 1007715))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417815) (lf 8855193843688383250456) (lf 417815) (lf 417815)) (node (lf 14295916693) (lf 1062947927880466446) (lf 14295916693) (lf 14295916693)) (node (lf 8255266875) (lf 1062927584633061390) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537312397) (lf 900827139401121836) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472891) (lf 7822257249148155150376) (lf 139101174472891) (lf 139101174472891)) (node (lf 55531981545509) (lf 1071960072789655603) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224751841) (lf 9445669795834234535956) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 26940786647049) (lf 131956429316208) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1008908583192444980) (lf 565315) (lf 565315)) (node (lf 139104127590605) (lf 8707502788712033533960) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227941) (lf 129754989428796) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 9445669823322025230406) (lf 1335429)) (node (lf 4094042157) (lf 98966247473176) (lf 4094042157) (lf 4094042157)) (node (lf 56630687899719) (lf 8412616123096857378880) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332567638062) (lf 1152996279987765256) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 900812294652502148) (lf 3309923) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11216124835161333678124) (lf 105565599039546) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 647183) (lf 1062947927477813256) (lf 647183) (lf 647183)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 8486276978811053899804) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 1062947928283119636) (lf 14430052505) (lf 14430052505)) (node (lf 141304224768237) (lf 108861181181966) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 158331687895064) (lf 1080971125033140276) (lf 158331687895064) (lf 158331687895064)) (node (lf 9298023808193998979228) (lf 9372026945722454507560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 127008828350631) (lf 1062958375723958342) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 936856480001851428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 9445804952201567518828) (lf 4630618117)) (node (lf 59927477723173) (lf 116558702215196) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 1135030264822464584) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946257) (lf 9445615746041636225032) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961593105864873598982) (lf 3260783) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1080969475564880044) (lf 139651399532616) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579145) (lf 891811141905858572) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980549845) (lf 7674737324360576057356) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 878300893584719896) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 9298113862040845713436) (lf 16711622825) (lf 16711622825)) (node (lf 1794259) (lf 974884) (lf 1794259) (lf 1794259)) (node (lf 141304358985967) (lf 9932406804) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528894341157) (lf 1080971125838446656) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9298023798844391161900) (lf 17114325179) (lf 17114325179)) (node (lf 1007723) (lf 15839158380) (lf 1007723) (lf 1007723)) (node (lf 3260685) (lf 1071986461069115428) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 109962437656616) (lf 3288719375) (lf 3288719375)) (node (lf 936859236700815496) (lf 1135043460572610680) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303419363505) (lf 5460875833932270125068) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 138553901154406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 98415820439566) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515448) (lf 6493920524759159963662) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 119859250970770) (lf 1026927928028200990) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570860061) (lf 6420241649148895789096) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181712592) (lf 16577331248) (lf 17181712592) (lf 17181712592)) (node (lf 70926889525313) (lf 107762072190996) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503532199) (lf 1026937276360065108) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 7084360467899201519662) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788193594314408036) (lf 7231754255613330292744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227927) (lf 8781587024572645507120) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40134925950983) (lf 3408215) (lf 40134925950983) (lf 40134925950983)) (node (lf 1071953480082833550) (lf 131952938975276) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432133) (lf 806225706286743560) (lf 14027432133) (lf 14027432133)) (node (lf 111830139851395718072385586) (lf 81373255860236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 8486457120597125791768) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 81367283302420) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 7305703364793423233038) (lf 16980598971) (lf 16980598971))) (node (node (lf 103364630315148) (lf 878300895061114926) (lf 103364630315148) (lf 103364630315148)) (node (lf 139100906021037) (lf 9298023796645367906344) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382426180) (lf 1112503470323793988) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304224555201) (lf 8781713109969049321492) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 97318121824393) (lf 1035953271707844708) (lf 97318121824393) (lf 97318121824393)) (node (lf 1614019) (lf 8412616116499787612212) (lf 1614019) (lf 1614019)) (node (lf 8855504637150434525356) (lf 6493920521460625080328) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375401) (lf 108864805060676) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 8707800059272789360708) (lf 286725)) (node (lf 101166412513416) (lf 1080990367493259366) (lf 101166412513416) (lf 101166412513416)) (node (lf 55531042054213) (lf 9298059835337991585850) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 81372987424776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9740205152083657170950) (lf 3195229) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62125695688749) (lf 109962840309806) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480269) (lf 846775145363636232) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 846753699786424332) (lf 2007219) (lf 2007219))) (node (node (lf 7822122132367603810436) (lf 10469531676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 1008893188418813980) (lf 1466519) (lf 1466519)) (node (lf 14430134471) (lf 1112492471986126868) (lf 14430134471) (lf 14430134471)) (node (lf 16846119099) (lf 7231970431693979353102) (lf 16846119099) (lf 16846119099))) (node (node (lf 516127) (lf 1035935128356700206) (lf 516127) (lf 516127)) (node (lf 139101174472877) (lf 8486457129393218813992) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260036) (lf 1062957276212330564) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506747171700960) (lf 891809487940616228) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1335443) (lf 3506487) (lf 9445795924111591833670) (lf 1335443)) (node (lf 7315234853) (lf 131951596797976) (lf 7315234853) (lf 7315234853)) (node (lf 98531217821732469624815622) (lf 1080987068757049408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485231) (lf 8707655911099364409352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1206988891270258692) (lf 3359079) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132503030849709) (lf 125357211287616) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 806222408020246540) (lf 16040714439) (lf 16040714439)) (node (lf 8389566565) (lf 7231970430594467725324) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 9150368772665060474908) (lf 3825541145) (lf 3825541145)) (node (lf 16711852185) (lf 96765009592356) (lf 16711852185) (lf 16711852185)) (node (lf 141304224653501) (lf 8707800029585975410702) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 6862999537914772619308) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720617126) (lf 1153057307581481030) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424519) (lf 13288128548) (lf 3424519) (lf 3424519)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477224663142137864) (lf 9298239993616737894484) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 70926084186193) (lf 9445624753240890982408) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 113261375774854) (lf 3457393) (lf 113261375774854) (lf 113261375774854)) (node (lf 483379) (lf 126458199326806) (lf 483379) (lf 483379)) (node (lf 1080978823360118984) (lf 12013633548) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9298276040562678857908) (lf 114358605185036) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 828746454143238280) (lf 1026927927625547800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819341499) (lf 1144037461124431900) (lf 12819341499) (lf 12819341499)) (node (lf 23354900508) (lf 130853897093156) (lf 23354900508) (lf 23354900508)) (node (lf 1153061708850118846) (lf 7305703368091958116372) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592317) (lf 1135030262943416364) (lf 4362592317) (lf 4362592317)) (node (lf 16846282987) (lf 16577839214) (lf 16846282987) (lf 16846282987)) (node (lf 3244303) (lf 7305793455477668479024) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 136350717116456) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 9298276031209849946212) (lf 1695949) (lf 1695949)) (node (lf 141303419117745) (lf 7674485122781442850828) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675520925874) (lf 138555109113976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 46734814781461) (lf 891811142040076302) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018041) (lf 8707529813608332689422) (lf 17249018041) (lf 17249018041))) (node (node (lf 4093878285) (lf 954870334661230632) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810925) (lf 6641611585233067819048) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 1153018270220443696) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 108861583835156) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15503515783) (lf 1144030866671910996) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 1080987067549089838) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507057873069) (lf 8781280757807751200776) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178785) (lf 7305793462074738245692) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 140750642741316) (lf 548871)) (node (lf 7181033517) (lf 1135043458626453624) (lf 7181033517) (lf 7181033517)) (node (lf 11953940565910645915652) (lf 1026943872825851962) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856897071) (lf 792708304429416456) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 110512261111941) (lf 3342685) (lf 110512261111941) (lf 110512261111941)) (node (lf 35737416605737) (lf 109963242962996) (lf 35737416605737) (lf 35737416605737)) (node (lf 663631) (lf 936823494652878856) (lf 663631) (lf 663631)) (node (lf 2056419) (lf 9395535884) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 13087604776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 7084306414808068325404) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 936847138716516372) (lf 14430150857) (lf 14430150857)) (node (lf 8389615677) (lf 7305793436785970806798) (lf 8389615677) (lf 8389615677))) (node (node (lf 12819095695) (lf 878304193998700596) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 9298122875837170237480) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008066820260036) (lf 936857579513495603) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770504547611443392) (lf 1071953475719790628) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1089541) (lf 3522875) (lf 140751448047696) (lf 1089541)) (node (lf 33538393350181) (lf 92369446043676) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 9298185939426093072448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017710) (lf 103363220307976) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112161729912964) (lf 3178861) (lf 112161729912964) (lf 112161729912964)) (node (lf 106114751766697) (lf 139650862661696) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434569) (lf 135799081566220) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852564533) (lf 8781496932788888633356) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910025) (lf 16643981379) (lf 1677910025) (lf 1677910025)) (node (lf 12416622761) (lf 8855274910680699322396) (lf 12416622761) (lf 12416622761)) (node (lf 16711753881) (lf 107764152565796) (lf 16711753881) (lf 16711753881)) (node (lf 1153060609606975676) (lf 140747018862606) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 811043) (lf 1135014320964337722) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 9297969755648862617644) (lf 8523341871) (lf 8523341871)) (node (lf 7315742819) (lf 16577593424) (lf 7315742819) (lf 7315742819)) (node (lf 3227913) (lf 13959299108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 129754184654988) (lf 105563719991326) (lf 129754184654988) (lf 129754184654988)) (node (lf 14027399367) (lf 9372081013107238862932) (lf 14027399367) (lf 14027399367)) (node (lf 13577380161132323242064) (lf 9445669789237164769288) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 16107962480) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 1062947927746248716) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 129751768203276) (lf 974935) (lf 974935))) (node (node (lf 14698373277) (lf 1144021517937393688) (lf 14698373277) (lf 14698373277)) (node (lf 35738222026805) (lf 9150666010240467468316) (lf 35738222026805) (lf 35738222026805)) (node (lf 192422991282254) (lf 1112497971423395888) (lf 192422991282254) (lf 192422991282254)) (node (lf 70927023841393) (lf 8781442893991406600212) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3154452519) (lf 1035937878545055816) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 9298185928430976794668) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129722712109) (lf 17181892736) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391763) (lf 8781532981377116962864) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 98967589650476) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695939) (lf 9372063014101892137072) (lf 1695939) (lf 1695939)) (node (lf 1153054011731607728) (lf 9445372553860781031436) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466995) (lf 1008892088638734360) (lf 466995) (lf 466995)) (node (lf 64327135043605) (lf 12013649934) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 882783596853886990) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946329101) (lf 1135014319756378152) (lf 1946329101) (lf 1946329101)) (node (lf 106115557187765) (lf 9371729708147047514152) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 12616958003) (lf 15504007331) (lf 15504007331)) (node (lf 141304358904001) (lf 114359142055956) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 9298276001523035996206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104396091621) (lf 6936615357632695353352) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326241) (lf 108864268189756) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 114362497499206) (lf 9518817198302440767492)) (node (lf 1342130966965370914) (lf 92369177608216) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8412670170696942895236) (lf 9298239979323086733370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 9127100424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 900812293645844612) (lf 3318163) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11215908654132681343016) (lf 136351522422836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 12013600776) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 6936768482219049484300) (lf 1859763) (lf 1859763))) (node (node (lf 5838725143) (lf 13087703092) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 9371702679952213475356) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 12013699092) (lf 16711950551) (lf 16711950551)) (node (lf 8389566573) (lf 8781532962685419290638) (lf 8389566573) (lf 8389566573))) (node (node (lf 4362330137) (lf 123157382455348) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808194401697948) (lf 1144037461929738280) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208400242012121219110) (lf 13289021510) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227907) (lf 1062952873400696868) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3326269) (lf 130857722298476) (lf 4630585349)) (node (lf 59927477755949) (lf 102265050841116) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453701) (lf 9298276011418640646208) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372022478413690945710) (lf 107761266884616) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1216014782356905990) (lf 3309933) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 864788446912544936) (lf 131954818023496) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 184725470322766) (lf 1112492471449255948) (lf 184725470322766) (lf 184725470322766)) (node (lf 16712114389) (lf 8707745985290935238668) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428896601853558792) (lf 878287699444989976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 1008911880116764700) (lf 12953526425) (lf 12953526425)) (node (lf 1117010369560772760) (lf 135803645329444) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2089087) (lf 882786895388770324) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 123158187761728) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 8255299691) (lf 1071971067906097203) (lf 8255299691) (lf 8255299691)) (node (lf 3178765) (lf 15838576676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 1117024664016584816) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192107217) (lf 8781713103371979554824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220755) (lf 3252619) (lf 1220755) (lf 1220755)) (node (lf 33538661720085) (lf 131956697071716) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 1153057303689166860) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 9445795892225754628108) (lf 2023639) (lf 2023639))) (node (node (lf 119857371906194) (lf 1116999920441557020) (lf 119857371906194) (lf 119857371906194)) (node (lf 33539064504349) (lf 9372062967922403770396) (lf 33539064504349) (lf 33539064504349)) (node (lf 1576329144584224798) (lf 11811577904) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 70927023743041) (lf 8781496937186935144468) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11342766243) (lf 1144024269602144328) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241712) (lf 9372026947921477763116) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129722662957) (lf 630578717038575624) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227925) (lf 8781541988576371720240) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 116559775957036) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 135805658841139) (lf 1925315) (lf 1925315)) (node (lf 1007699) (lf 7231790286609372577804) (lf 1007699) (lf 1007699))) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123072213014) (lf 9371720692151699734552) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 1071955127135223822) (lf 16443416773) (lf 16443416773)) (node (lf 17114833147) (lf 1071934784022020110) (lf 17114833147) (lf 17114833147))) (node (node (lf 12684861589) (lf 954870334929666092) (lf 12684861589) (lf 12684861589)) (node (lf 103916399665325) (lf 9297996775047603634216) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745918533) (lf 1071960077420576828) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224751809) (lf 129752305074196) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 31338833158153) (lf 138553499082876) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 9297996781644673400884) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 8781289765007005958152) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260709) (lf 130854501072956) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 129755660517446) (lf 1597573)) (node (lf 3288702989) (lf 102264782405656) (lf 3288702989) (lf 3288702989)) (node (lf 47833655336967) (lf 8855392024062220468288) (lf 47833655336967) (lf 47833655336967)) (node (lf 140203907735783) (lf 7231916385199915925512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678120) (lf 109963645616186) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449731087) (lf 1071931485487259656) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 96766418878476) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 14228676692) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 9150359765465805717532) (lf 8120639541) (lf 8120639541)) (node (lf 15101239497) (lf 1112518860265586708) (lf 15101239497) (lf 15101239497)) (node (lf 141304224768189) (lf 8707754993589701623822) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1297071879068287000) (lf 1116999922052169780) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 1062958371697426502) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 13153894436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 15033663516) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477224663142154308) (lf 1026943874570682452) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856946225) (lf 7674737322161552801800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880040) (lf 15034122324) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132506252353741) (lf 1112497969007476748) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549813) (lf 108861046964236) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 1008923974744850460) (lf 16711622809) (lf 16711622809)) (node (lf 2056411) (lf 2023460) (lf 2056411) (lf 2056411)) (node (lf 141304358887615) (lf 1062930883167944724) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88253503491431971867082756) (lf 1116999922857476160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8486457131592242069548) (lf 12819226783) (lf 12819226783)) (node (lf 16040960235) (lf 15838666860) (lf 16040960235) (lf 16040960235)) (node (lf 3293453) (lf 1153052355081388068) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 2617368583) (lf 2617368583)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (node (lf 647235) (lf 1144050659827368056) (lf 647235) (lf 647235)) (node (lf 132507191877809) (lf 639588115316588556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 846775145766289422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583224) (lf 6936642382528994508814) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286173) (lf 1080971123556745246) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 6641602578033813061672) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 1112518862144634928) (lf 6913040483) (lf 6913040483)) (node (lf 70926621089857) (lf 8707745989688981749780) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419427) (lf 1035944475614822484) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 9297996778346138517550) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429734148749317144620) (lf 7305541231908302716936) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375385) (lf 129754184122416) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410574) (lf 136350985551916) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906513101) (lf 74770213535752) (lf 15906513101) (lf 15906513101)) (node (lf 2023669) (lf 8707529812508821061644) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 3178881) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515671) (lf 8855392002071987912728) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 98416223092756) (lf 1761367) (lf 1761367)) (node (lf 17114816747) (lf 7674638246268285353998) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 900827139535339566) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 9371810772940340330536) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382426148) (lf 13153894451) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141303956250849) (lf 9445795896623801139220) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 101716705222793) (lf 1080989267981631588) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 1026943872423198772) (lf 1630403) (lf 1630403)) (node (lf 9298240007368015970476) (lf 6936642379230459625480) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408169) (lf 8707755023276515573828) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 8781587035567761784900) (lf 548869)) (node (lf 828759099802173576) (lf 1135033563021803622) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910847266882) (lf 8855392020763685584954) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 69826572574827) (lf 8707529810309797806088) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9740205152083657170948) (lf 3244381) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 15033810990) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062963875027648652) (lf 882803942382665736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 882782497342259212) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309074) (lf 13087506460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 6346436651858344083484) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 882803943187972116) (lf 14430036119) (lf 14430036119)) (node (lf 9372081034554964132026) (lf 7305757407988951777294) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080563215) (lf 1080971124630487086) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472861) (lf 9150539916047970631720) (lf 139101174472861) (lf 139101174472861)) (node (lf 134156258156770) (lf 1071964475467087940) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506747171700928) (lf 936845484885409828) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597587) (lf 3522871) (lf 9445804931310846591046) (lf 1597587)) (node (lf 4094009357) (lf 136349643374616) (lf 4094009357) (lf 4094009357)) (node (lf 127008023060679) (lf 1117015865776078912) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773452463) (lf 8781442887394336833544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 3408231) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893165199) (lf 806225706555179020) (lf 13893165199) (lf 13893165199)) (node (lf 8389566549) (lf 7305757406889440149516) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 16711950537) (lf 135801497583652) (lf 16711950537) (lf 16711950537)) (node (lf 139104664527037) (lf 8781587005880947834894) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 7084360466799689891884) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 13959299123) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522823) (lf 1062958370958917668) (lf 3522823) (lf 3522823)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 139648446742556) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912455614661) (lf 9372026969911710318676) (lf 114912455614661) (lf 114912455614661)) (node (lf 70926084186161) (lf 114358336749576) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 113261375897743) (lf 3482023) (lf 113261375897743) (lf 113261375897743)) (node (lf 417827) (lf 131955757547606) (lf 417827) (lf 417827)) (node (lf 1080987069898670284) (lf 9396215820) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 991351) (lf 8707800028486463782924) (lf 991351) (lf 991351))) (node (node (lf 10671595667) (lf 1080971123154092056) (lf 10671595667) (lf 10671595667)) (node (lf 16845873339) (lf 8855464061865049227292) (lf 16845873339) (lf 16845873339)) (node (lf 191323345420316) (lf 846773490995847216) (lf 191323345420316) (lf 191323345420316)) (node (lf 1148555360443678910) (lf 7674638249566820237332) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044227608580) (lf 123158724673603) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592305) (lf 1144037462198173740) (lf 4362592305) (lf 4362592305)) (node (lf 1126030764565946594) (lf 17180917811) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260687) (lf 7674728336952530599984) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 138549740404776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679555) (lf 9372081021903331885156) (lf 1679555) (lf 1679555)) (node (lf 1153054011731837136) (lf 78074720927756) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 139654620758136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 1112497969141694478) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 8781316789903305113614) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 237581) (lf 123158389915688) (lf 237581) (lf 237581)) (node (lf 95507501207548606221221916) (lf 6862972514117985091624) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 882808893070671932) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969569) (lf 8707754996888236507156) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8486285992611741450374) (lf 123159665205334) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 1144037462332391470) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127639781) (lf 9445363544462503018504) (lf 139104127639781) (lf 139104127639781)) (node (lf 3211553) (lf 107764756545596) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 8781713136357328388164) (lf 286739)) (node (lf 1342104577880981538) (lf 1144050657881211000) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8412670172896167502018) (lf 1135030263882940474) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574767) (lf 846751500763168776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 110512261243017) (lf 3162463) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672361) (lf 15033860148) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449747535) (lf 936847137911209992) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1062926485121433612) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 11543273516) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 1008898685977034780) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 936830094340128788) (lf 16711868629) (lf 16711868629)) (node (lf 8658067565) (lf 7674728318260832927758) (lf 8658067565) (lf 8658067565))) (node (node (lf 104464276177038) (lf 878307492533633076) (lf 104464276177038) (lf 104464276177038)) (node (lf 139100905906333) (lf 1035951070872649768) (lf 139100905906333) (lf 139100905906333)) (node (lf 134156258156740) (lf 936857582130823238) (lf 134156258156740) (lf 134156258156740)) (node (lf 9482761497348356702400) (lf 882808885621522468) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3195197) (lf 8781713142954398154832) (lf 872488965)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 9150666030031676768320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 8781496930589865377800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112161730035853) (lf 3195245) (lf 112161730035853) (lf 112161730035853)) (node (lf 132503030833321) (lf 15034024008) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271052884099144) (lf 792710503654096908) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7852433461) (lf 7305793435686459179020) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677893641) (lf 16644595832) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227720) (lf 108863664209956) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153060609606910140) (lf 8781713106670514438158) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15235080355) (lf 900827140743299136) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 9371756731943835041836) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 1062963868517138483) (lf 8255283307) (lf 8255283307)) (node (lf 3260681) (lf 1062963868517138468) (lf 3260681) (lf 3260681)))) (node (node (node (lf 882786900221427845) (lf 3227975) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1062952877965025420) (lf 131951999451166) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912455614601) (lf 9372081014206750490710) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380161132323242032) (lf 129751499767816) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (node (lf 1466531) (lf 16644833400) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 1062926485860220940) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 130851279847436) (lf 2040055) (lf 2040055))) (node (node (lf 12550660243) (lf 756690503801831452) (lf 12550660243) (lf 12550660243)) (node (lf 35738222026797) (lf 9298239962830412316700) (lf 35738222026797) (lf 35738222026797)) (node (lf 192420306862110) (lf 936845484885434416) (lf 192420306862110) (lf 192420306862110)) (node (lf 70927023841345) (lf 7231970434992514236436) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912548903) (lf 1080973874818842696) (lf 6912548903) (lf 6912548903)) (node (lf 8657575997) (lf 9371972904725949218860) (lf 8657575997) (lf 8657575997)) (node (lf 68726792478821) (lf 1153051258992459884) (lf 68726792478821) (lf 68726792478821)) (node (lf 3490067) (lf 7674737344151785357360) (lf 3490067) (lf 3490067)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 11208351879) (lf 11208351879)) (node (lf 131404458762415) (lf 102266124582956) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794255) (lf 9372081028500401651824) (lf 1794255) (lf 1794255)) (node (lf 1153054011597390000) (lf 666609713080860684) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 83418980840616371656237074) (lf 3473789) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516147) (lf 6346436649659320827928) (lf 516147) (lf 516147)) (node (lf 12544308434414017740820) (lf 9530433550) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389615675) (lf 891790796242845710) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878293) (lf 878297596391964716) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187757) (lf 7084360464600666636328) (lf 106115557187757) (lf 106115557187757)) (node (lf 8634112179769926238370) (lf 12617932860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358772929) (lf 8707800032884510294036) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26940786663433) (lf 125359359549540) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620096901296) (lf 9372080992216517935150) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 132507057823917) (lf 7231763262812585050120) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178789) (lf 8781541995173441486908) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 8707800060372300988486) (lf 1106053)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 9298276008120105762874) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332567834702) (lf 1062924286098178056) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7379454317793297612932) (lf 3342687) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91882494649641645491191848) (lf 138550545711156) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5302181903) (lf 9127780360) (lf 5302181903) (lf 5302181903)) (node (lf 1728691) (lf 7231916387398939181068) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 13087752250) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 9933086740) (lf 15101255833) (lf 15101255833)) (node (lf 8389500989) (lf 9445615749340171108366) (lf 8389500989) (lf 8389500989))) (node (node (lf 4362313753) (lf 123158390014004) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401632412) (lf 9298194933431208296488) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400242012120989734) (lf 16577511494) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3252619) (lf 1071960072789655588) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 140753327095916) (lf 1409392645)) (node (lf 59926672416781) (lf 105563585773596) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430647814) (lf 3342701) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8855301943827497320616) (lf 136352864600136) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 184725470322760) (lf 882803942651101196) (lf 184725470322760) (lf 184725470322760)) (node (lf 16712114357) (lf 8781532961585907662860) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 878296495538143256) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 1008916278163341340) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253129368) (lf 417828) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8658083951) (lf 891794094777729044) (lf 8658083951) (lf 8658083951))) (node (node (lf 55528357437477) (lf 123158390112320) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 1008911881190506540) (lf 12819325103) (lf 12819325103)) (node (lf 909419) (lf 1112519963803762768) (lf 909419) (lf 909419)) (node (lf 3195149) (lf 15972810788) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (node (lf 13490495625) (lf 1135039062526099568) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107185) (lf 9445795890026731372552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 138553766936676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698586323) (lf 806225706689396750) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 9445804899425009385484) (lf 2039929) (lf 2039929))) (node (node (lf 119859250970780) (lf 900827138461597726) (lf 119859250970780) (lf 119859250970780)) (node (lf 68723570860085) (lf 9372080982320913285148) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576329144584224798) (lf 12013928496) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 70926889590897) (lf 7305793440084505690132) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11745435815) (lf 963886881576763476) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 9298276000423524368428) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930605) (lf 6493884492663606050824) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277077) (lf 114361021104176) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780697969049742) (lf 15033794604) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 806221308240166920) (lf 1925339) (lf 1925339)) (node (lf 1007667) (lf 7305577262904345001996) (lf 1007667) (lf 1007667))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515699) (lf 9297969744653746339864) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 1153019920428040206) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 1152999578522648590) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861581) (lf 1116999921515298860) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021045) (lf 1008911880922071080) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162274341) (lf 891820490371940420) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224686305) (lf 130851816718356) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10920724719606218145828) (lf 139653010145347) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 680003) (lf 1008911881727377460) (lf 680003) (lf 680003)) (node (lf 9298240007368016167116) (lf 9445372551661757775880) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309861) (lf 140750105870396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 130855172161606) (lf 1204359)) (node (lf 7315267629) (lf 105563317338136) (lf 7315267629) (lf 7315267629)) (node (lf 98531217821735768226848834) (lf 9298113881832055013440) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507192058031) (lf 7305703361494888349704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 147336437276676) (lf 3375461) (lf 147336437276676) (lf 147336437276676)) (node (lf 11216124835161333661736) (lf 138550948364346) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448519) (lf 1071955126732570632) (lf 14027448519) (lf 14027448519)) (node (lf 8121131109) (lf 8707655913298387664908) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 14362894422) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 9297933718055750565916) (lf 4362543145) (lf 4362543145)) (node (lf 16711950549) (lf 1071938082557026324) (lf 16711950549) (lf 16711950549)) (node (lf 139105067180221) (lf 8781541969884674048014) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 158333969612828) (lf 1135006070465912884) (lf 158333969612828) (lf 158333969612828)) (node (lf 4362592303) (lf 7379481350381815316524) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846534) (lf 1071965574978715718) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3547567) (lf 1062957271447273508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 125354795368476) (lf 59927477723149) (lf 59927477723149)) (node (lf 12101424440460528091144) (lf 8855464092651374805076) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 70926084202577) (lf 108860778528776) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 113811198828687) (lf 3309935) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080969475564863656) (lf 131955623329876) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353737) (lf 936847138179645452) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443547861) (lf 8707754992490189996044) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268876937) (lf 900827138058944536) (lf 10268876937) (lf 10268876937)) (node (lf 9150449853405299277976) (lf 1026943870812586012) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8389304349) (lf 129754385448996) (lf 8389304349) (lf 8389304349)) (node (lf 1153061709118619886) (lf 1071938082556903444) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88255274414894044227608610) (lf 1135014321366990912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9150539918246993887276) (lf 17114325167) (lf 17114325167)) (node (lf 15906726115) (lf 16577822828) (lf 15906726115) (lf 15906726115)) (node (lf 3326221) (lf 7231970450385677025328) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 15033761832) (lf 61026184060943) (lf 61026184060943)) (node (lf 876623) (lf 1144052858850623612) (lf 876623) (lf 876623)) (node (lf 141303419347153) (lf 6493893502061884063756) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702591025301) (lf 136355548954736) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 882783596854009870) (lf 1744981) (lf 1744981)) (node (lf 1693423836756623416) (lf 7231790287708884205582) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1946329101) (lf 878296496611885096) (lf 1946329101) (lf 1946329101)) (node (lf 35738221977629) (lf 7822194198753371848744) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181475939) (lf 1071953475719815216) (lf 7181475939) (lf 7181475939)) (node (lf 14167680482238421401664) (lf 8781532965983954173972) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 15503515811) (lf 1080980471888609364) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 8412580084404233699374) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314407980) (lf 7674476113383164837896) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408153) (lf 130853695766576) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098481635332) (lf 3490135) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432077) (lf 98415417786376) (lf 14027432077) (lf 14027432077)) (node (lf 2056437) (lf 8781316788803793485836) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 3309953) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023609) (lf 9371900836136794882072) (lf 2023609) (lf 2023609)) (node (lf 5839151175) (lf 792714901700608020) (lf 5839151175) (lf 5839151175)) (node (lf 17114816731) (lf 96766553096206) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080563215) (lf 954870335063883822) (lf 2080563215) (lf 2080563215)) (node (lf 106115557138589) (lf 1008916278968647720) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604253569890156580) (lf 13154803780) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141303956250817) (lf 9445804903823055896596) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 828759099802173576) (lf 1117018065000661092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1728707) (lf 1135030263480287284) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 7231790284410349322248) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3457321) (lf 8781541999571487998020) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p41278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c442d0e3110922268d08888a38f1f9c0d151c587f611ec20851c38f561ede47287b6a3830f4c3878aaaa37f0f4c7fb445d807e11742748547081246f644488bd10890d26166853d069146ee37f8742a3731c5c2ef51b7a14a0a7a8cacf7509d24022400d195100146d6852829aa36701940228090a3631cf413a8630a35f1c4c55551ad88fe131a8d5c12923530b4c08451a787960a6a454c8dd1151469626a86989197232c33d51a3809205cc06a810aa34322f43d7519f954e12fc550519d804611e28cdc543115f45d443347d3915e2394433408791ca1f4a042c087000202128ccc7bb0fd6068a8cbc0f10fab23543ea519591c620fa43ec8dd10f9464e0eb8278a3230b341a4518f80ca010c04a47ed906e1fb28c6c5c50b861a628c5c3cb033d46261fd804708ae104a43bc48d093240623efc7df10ed461e0138478a30b03540ac51838df60d228c0c4010d3145fe02180aa905f2394417517d866a0f928bdd09f115945e603280c4906322f441847bf906e1efa3f5c8bd0fd545de40088e3101945d64728884a2e722cc84b8544a2e305a42a25167805e459a8b7c065018545b601780a0a2d712dc14f9169902621b28b3c45f20ad459618186950b41458e01780828e47011c04b471d8e3a1c8c34c516184ee18d282bd0570141457e27b8104a2bb177c8adc8b511154566233915785a20b3c0155057a0ae177a8aac1f30379204e44a8812a2a722342a15125807644928a8c019229f1214058514d806e452e0af809ea293073c81e5147806e029482b85dc916b225445a5145890602c28a1c6ff0da21dac39f50d18da20eec86847438da21d0a172c2cd06ea0b928a0c04708ae105289fc6eb0d921d343078738a27b1964263513b8f0e147c3c55139834e414a431c86308c544de4208866a26b00ec899c0a1226312c487dc7bf106e21ba3d6c8d50f5923c687d88f0a25f1f0c896c8e5115d1db61da876d07d90d0e1628342a25723cc4785129a2460282893c7c3108323944205125813e1024891c7bf106e2122890c84f11aa1f1288fc88f11c6219288ec13f0125206646e8818a237039c16c482991e620a236fc6c70dbd44667eb8fd1086a3f2288bc1db0b4544561848144a22704542668502a22343a416c510f8da21d0c1848508a21b192c3238641205d432e36790caa1d70b0c35190eaa2171ae42f68728a2130ecc1f650eb8d8e0c7487551078d9e0cec8655105877e18ba881c30704011b9e367833b0dcd440636786e6a0df07dc17a906f0ff520760b88f528f3f1e7c40e42d985860b6287fc6d10dea1cfa87ec8eb10ed43ce8798134a1ab1b4c86a50fb91e6235a878c3270d8e43c2877d0ef03f11ffe46387fea1f317c439750f79076236e46e88daa1eb1ae439650f38f3a2382175c2cb05d543c60fc86dd21df1ffc46388dea1db0c9c36382c30d4606d4875c6dd05ae43a640b88d8a1cf066c872c7b721c723943f350e18d7217b42c2868d0e51437e35e872ca1bb1bd439650db8122116a86cc6cf0d66435417d86e691931b3c35b83310dcd1f7e47587de8f471e8c464867aa1af1f5c3ee50d58aca168a869c839102f23ac40b50d18e021d0a40fc7a3103e0bd2452c8f31149433e03e8e04a19b078c30f85a4a1971ac437348c5918e2312864c6910625431e36082e88fc310d4644479d8f3a1f82862c2cb05c90ba616582e8a18704fc04b50c18446089474f50bf9f1608ac74150bd845621e62d885de8faf23cc43c427d8dea1d0213dc27b060e09f2399c8bd0fad0b8e16582e28e5f1ccc33f872ea1771ae439890b98d1a161a2c7c6bb0e61162636981df0ada16821f7c5890d02163a1f5c3ef05f20faa834c463014a41a442c50b7985631643ae8c5c98db0be41838204985f30bc635874f18d942d606a8154a167012c05550b1809202aa857c3e307b60c4a458c8b110872354421504d80964132856c26705ea202c46e8822885b0ff421650ab8096120c056420983b61692101c20305f60822854c1e30aca1682853c039045e028414c90a58f6e239440750a38186031404a8093024a0ef419c9050a14311fc24f83fd00e200ac05581470185427e47188008f2f02843dc87971086102a84ec32b07d1426e2a290998f76425e45e8888a12b0fcc2bb840a900f0fcc2bb804108151e6e3cd8806a12716f423c50918cc6131a847c04107e6102c0e2908d908e1fde44a87f6a11719542de85fa90072394401508984be02da843c7c10fdd421605b905ba0b6200a841c4a30989414e01c90530141420602081f3086e41fe02c8082a0fb16dc12e8210a0f7025404990798672080243dc67b10f623ac465484b91c6212a83bc7f111ca1eaa83ac63d0bb941ce2d885dca0e30bd440a906f91e6207a836c12f03354166014801b20b141ae400906991c61ed2833c05f016d419623e865520c7128426240f987821bd407c5061816e417e22f8210a0bb1ed43e0c8e30f81416e47287c2a0b311ec2095057916a22543de505588fe02b2829c1c10f721fce46a87f28997128c06244c98992119426540f98da21d8c3a140f581ea03e401550518da6076c189504f89520322826c4830825412e36886272093078c2d3504783b61682822c509023a14e2821c55d0af9410618b82c303760d7416b503f862e0d341ea503d8aba165236cc6c70db1) (q (ReplayFast.packedGroup 6 0x1fac3e350c3808a430a963c07506254b1624d92c3830602d2960c045027e041295fc0b520ba027a95ec5ab0c1a177295dc3b910794ae6951809ea56f04bc04051218846448405a506184b6069c83052b5834e08640de80dd0f294ace2de91eaa563121412280aea55f448c8c152ad845e0282955d2a120cd4aa61998200a54f040c3618104a07f12a481f52a581424a8e891840aa5431f0c3db80a0a53f170494ec5bf0d314a6e08181050d86431294cc6c105d54a5e21182550b2218ba94ac7090a814a4e11191f38b6e069c8f95291843a16dc8b6928f8f7e218a946c21d22d94a2e2db8820a5132084448528787f6120423c5285a1aa18ba8afc04d22bd035e06b84dca507080c52d5275845e07cc93a91d2821b108c8909066820f043400c8106a50308bc0f9916d2386458a93fc53b0d3149f602c802f0f6a1ee442587ad1086108c8e9840b081215740e785950d56229c439857ca4f70edc41e5271a4e2027a93cd1c3013d49de117908124eb470c8b6527382da13a48925239a47245b2938c7b90f5a0202937c7b50f82493a936c4a922dd48c60239230a4d7115c049526991a202420e8c7bd0f6a1e6c3e081d0a4cf002c05b52658072069c0529263a0d641f2930c4e90811497e92787c30f6e028a92ec79124ad496e12290aaa4b31c242fb52578f6a029292ad23f081d1c063c7878d0dea1d1a1ddc3bb0e021d1a929c5650b4149462be889b10b5493e12d9066a49b1d84396524b893a098c472524988ca11c42fd524789ee105a922c5bd0cae17ea921c5710bf549062e085bf247f13c427a8698a47b212491dc7bf013d48e601d843723a606dc2055237808e13dc90a52358d761cb2919c577034e17848bd8210a3fb00fc8fe5231889648be0358092a45b1e6c108522b8ae248a622488bca44f1f0405a52258176416c10852238d7e13ea910c70f0c8e178a90fc01f012548760d38210a4371bfc34c52198822485e35f8586a42b115c208521380d600aa908c70f0c8e177a907c5110855483612d920b0f8602da905c8030b62096c410920980260842903d1ed0815481608286c1065e4312901c4650155480621b8408a3f347e410851ff9106150a8fec5dd1162460a8fdc27b146147e64048862a167120c85951f78e8e1e1a8fac895114d47ce1318210a3c3095406448fb905a23ea8d8c16d006e02928c1c4e90819134e27184ff019e134a8a4c6b30aca161a889c8bf0c31428e023806b08960252837c7cf11ed4116017809ea07f09c4062503d80a602d247fc23722d923ce252842a91d709c4474c4a9018d239602980b691c7129c03880c891bb1c041dd919091ab097c83348d38422002c05d48d183f607f418948cf894e01c406141d1816e002c10841cb83a2072c14c48cd805e41ba465c06521451e5e01d8796918f1b54822409b8916026a451c3f323c1228625491b0913b1b3488948998d96452236dc6cb2079165e36585968b2b1b2c2ca440987e61022206c3f30819101e1f9840688170fcc20546c78d8e1b6a36ec6c70db9140e36685028e731b2439c441f87ea107a212c3f50849108e1fa842285b70b0c16d42d785860b5a210c3f5084121761ce903e907b0b348c147a7907a1e9a3c9c83d0f2520b641e882c8fc720f43f1483791ba21723e7c8dd0f9d1e9646e87a4906b20dc41a4809906e20223fcc8370ff11f6641b87d88f9720dc3e5482191ca208200ac8e500291fc647287f081a32264068487f913221fa42bc89910ad226e46388a290ab231c42a489591d6232a3d0c8eb0f41223e47588e890e723ac450482b91d620aa031c8f300c5216644a885890e3225447f4833912a20ca412c8d51049045e46a81168f2b23543ca484f91aa213a3e8c8e30fa11e46471879090c3238c447467b91a619ea42fc8d10cf52176466867a90b7233c33d4563913a158a42cc89b0ac5134e43984d2904b21c4269446390be118a411c85d08c5208642d84628fb7218423147d190b2118a17ac82505e91f3e41182f48f9b208417a41178fb6045a068c7cf01a11e9e3e880d08f431f3406840638f42018a3d2c7a500c51e4e3d38062802b1e4c00a47998f3200523cac79500291e463c88014a0cf125c83351f1808e104a8a0c3fb228144fe1d6913ea22f1b4c88b427d8da209f2866c6d3219942a636990a884131b4c104443187fa10c2214c3fd08511cfe368873e8e8f1b443a347418da21d0226ec3ff09b910461fd84108e8b1b443a242e785960b9a2d1c6d30b45412636990488b4f1b4c2d3459f8da6167a820c6ad2081411e36990468b431b4c2d045a58da61692217c3fd085d10ae1fe842a8adf10042b7440f87f6103a20bc3fb082d10561fd841488270fec20941b1859e06c2284c6d50a11474625491d0a2cb1a2c8b251ef894645ba826c771220d22f61fd904c9177186c2a988bb112722f444951ed90821eaa8f5c4a508f147a61348312917f225445f51e78e6e186a8f2c4a923c709c431751e1807608f42bb8796a3bf019c0348312a0df458c040832520dd477645885dca3b710d401d91d909651ece41b87b2a3b3219c8ebc7b7013d026e21c84b28133026400b809aa3ab1c5c2a251d380b2458a8e8c06f04e603128e7c18b062521de2498876a39b1f940cf51cba2b617828e4c8d70db1209e17a883d104d468646d86d8a1c7) (ReplayFast.packedGroup 6 0x4534a07d0990a854fae9e48435245f219c4208aca877312341dc940f1e750ee61dc84351f4a10ec70a813f008a10cc91743b9891a12c443387b722ea504c1dc93ff0a8a3a34242817927d63ed21dcd40f07723ceaa07d41308ca34e4274931f0a8610cc21d84351106223470a8fa510c21efc03593ff085610b474684fd0086153c46581831de10ee61f9846908ca42d406a81590772505425888670f6e4ffca078e8ca82b34e4219843b086a38547d28045027e01ac04b8103085610b4196850720a1504e234846502ba058c0b38f3b1d1a1214241847f216a3ed47ce8fad02fa0fcc2d8848d2822219c44884b12792153c219843b1f4a13f470a806b085550462468820a81f12149978fb4a8135024433540d8a1e10aaa05c0d909b92396472916ca8131edca03c22b014150161de8278a80711fc055540188fe13129ffc03b27094ff6049809503ae41e29fdc093012a075c97753f980864c329fbc4a309854fd639b8552a7e70ce410253f1808e112c99051e7893216dc8f353ef8e2e151a9f6d1bd0a8d4fae38b8f92a7d320d444653e7831a062c97853e5890a42c28b1d0fb09692396017805311ca02d48b180810756043c14181cd11994f8e09e93e185ba040a9efc5b104254f763218f888843016421053dba26e10229ecc03b013d4f5e049809502322342901c043240645e2986c48526194f5625491788c031a7c36c45f98bf211ac30053d38c3e078c2d053d180fa43c29e7c1d704014f36015915703ba0c4a37bc6f70df211e2969c04d08924b4a9e5c3ad0e714f2621a84b0a78f1a8c36e53c58de20d0a9e1c37f07d14f0603884a701894efe3758738a2371a9c190836122354ef6035842b0a2e024a9ddc47b23e14ee6350875327194ede22f886909654ed6324809aa76712442599379016d4ec62de85fca75f1bd43a153ad88fa13029d5c039047a02829d4c001013d4e9e32b84a90c5d4e969b4809aa747059c9d0d1d909614e7e1e08746a73b137494e539ba3ea16529ccc5a90e1217f29cbc4dd253d06ae0d381ad03561ff29cac5bd0bed4e4e8fa889890371ffc40d5261a4c242d23fec1f70ffa15f29c8c4770bf51ff643987fca71f01b4857538d8d8e43dc1ea538b82ba151295bc031256d4e268989387805e4e160b3809ea707489c3d4538188c64dfe84b8540a53b18042fd86f72539497611181a724b94dce3ca87b8a0bb417492540dd88b603749b9937d82e642ca9bdd22710c94de63e5886ea6ef1f44432537590ca1f0481e537388663fc47f68e2d1ea6122c02c936d80624adc9afc7ad235721a425847f98ff222da6b8c7b310dd1e8600a82618f421f3206ec45b08663fc48d58017005a01347548e2d1fda3f047a98f9307ea122c02c8223034e4d7c05087bd0f6a1ee43fb879b0f82212c3c887ad084603348e98081039e07d406e81c504c216dc306821084c335c46b68ff50db640fc4558f09104e098447251ab88b610cc9b684f7082e15c47548fed1c5a0fd402c802f1f26088c0d380a10f7a1ed43dc87f70f221eb40e280cb2356020289cc22322714dc61119052a6df016493cc02f24f14db62198ff1091a3aa47a9936d226246c29b6c2231f254dae0d381c0a6d3213c43453678b7a195c13884a923a24a142fd5365a51e02829b1d0fb01414d7e25988670f6e4d7a9b0c5b1251d4d7e8b691b11bf94d763e0880ca6b7126c0c180b8a12b002c99348018082200484a53598f824cd29abc5bd0c614d563e58862a24f00d424b8437207a449c2055205809648129a9c6c12189444e97882a1023246ca3edd1130fb54d46205884710921fdc3d981c1269f002c0415207886e00d4903534da512153a9a5c7090bfd4d262b888bca68f04fc8d9508da11a0702856c3a521594d1624a928aa6871ecc0415207a10215dc9035341801201fa99fc5650d314cf62ee88b50fb54cee3d98862a67301042bb840ca66f16c43e8533580be125c05a53338a0e10aa998c8970f964b12902c0d5240a468a997c5b110414be627b92f8a65b45bc1de9178a657153c27e842aa653097c05c53278b62087c10853258b62084295dc15925760552991c45126414c7698e8408a643129c035842d119610aa844c49d21114c7e2748acb263b46f42a1531b8e1e152298cc31d0d8d4c5e1319066a62b21844415313a62603b28f6c03f00b210dc8f6531380120202988c3c3057947b695b91ed159549861dc8158a10b098c84291f2959700fc9304ac3955e2b0c20d8acaa61f223c38c530d848a02b2965c18325954c2e84b8542a61314f4983c53b260b16042c18698a60745d42a15301a12e118a97fd12d20e94bf62a192c525f71f2c44652f98892104297bc1df0ada06c297ac57720e94bc603291e911a24bc2979c17d21694bc609e91b2a0eb16ac83a52e3808e0fec24091f10822160492092e3247d4bbe0a1813b06254bb635c8586a5d712643e851e9818647a406252e9a5460292973c7d911194b961398275062547a61de91e8a5c714f423c52e18f561edc82252df8196003c08582d3038920b6416867aa4f3057c93c92b6a5bb09d406352db8b6e084296cc4a90185473e0c691cea5af120491b52d5809a4b4e24084f708214b4640f87fb03f104e60a0813906254b3e2d8822b042641ac05152cda0b602e2959c3fd25654b2e962819b2593))) (q (ReplayFast.packedGroup 6 0x126ca67554182b603540bd50618f521f043d5880320c1417e12d905f296d4d0e9a18848aa7f197422a847b20c554a6032903ea7f701948f793fb298918ce1bd927a8c5b18cc238862ca1d354a48749426aa7b03540a946ad8b1612042c346298e8a43441da83968c4b1894314847885b31ab416c553b83a6183436d5539864e1b1aa9bc36503760b5aa9ac329287954ce19386dea3434684476553180f2081287bc3d50d4643da3ccc7f70f3154be34e86c6aa5b07340fb552b8d520b62a94c6a305ad549e19595258d7a43121a1c8290685548e89593beaa433b541128e92aa3f1bbc1a1551d877e1d1298cc3b70c6143de87b9318aa3712442e6c5cd20894b3624e92cd23e554661df93aeaa2f0c3413f52e1805e014c9708082aa2b0cb4863551387660fa2173c33105cd544624b9296906320c43dd550f834e06f282ed05d2089543633087250bf9542e3d6807ea0ef06f483b807eaa13090c2fe5507801a02daa82c22b0149497e10e925eaa07248c0155501889a13229fdc3bd27f54476022911ca99f533c2a754ff8f96225aa7ec339062553ee1c183eaa9f302e49ae829aa9ef059c05154f5842e47ca8d3c22d234d53ce0d3907ca9e300e495646af83e608bc14f405785b21abc354854680ab015402b54ef80e200aaa76c5070b3a0c4aa75c1732161528611694a0a87752dc3e0943aa9d352dc9ae8298a9cf096c14c506d82c641b26b8c059087235c2a72c4a700e2233c21594e382fa13f42a74d719ae2026aa70c32f05c5537e00c8158a9bb04a40d148af915e1512a6dc271278153669bb84ae82ff016c0bf80b4a9af04fc04c4fe99d6a089c7f440218042162421648c190122302a6ac49f089e534e035842ca9a315942cf54cf912e1f2c05a5491893e5242a66c2d5152d532e2488053096635c66b88082a99310e404d8d7123a5531e00b9054a98b019426554c380864152a60c071099552fe3cd8212a97b0cb417154bb82d2462aa5cc0d3026e0422a5bc25b016d22ee06180c502fa095445d54b5a2c64532a59c48d096952c624684b2a72311a49c854af808e1052a56c2c5074e209a5ddc183177552ae25480710b3210b2a54c48f0c7612d28c3c53d068e461aa53c21d014152962d585b524a14a5e02f87c110964a5c05b54a3890a091c05754a187960a7aa41c4590086127c9de9482a42b010c2419214a93f05a48ea549d82ca0292a4dc21f0c9216c425a94998fa61772a4bc03508761022a4ac065292745e499693faa3eb15742d791f50db54cae43087c1258a060c028932aa9231134261548f80b2108aa46c2370141522e2ac84c8a9131a0427d5487a0e2446aa42c47b088e1042a41c47f089e130aa40c1672477151491d888ca8ff503c052547d87ba0adaa3dc7250bf151e60b39477a81e028a856d0ad042551d623f917ea58f01cc9635473820e1adc19890c4a8e3120c208546f806e027c87d94249f870f3c7e1546da05251ae21a901ca6bf012c20b48c7a6be0202297c8c70a5d51a602c84370101015e02b881ea8cf009400d8108a8cb46440ac546390d612c27e1c3d31f8547ae1fe91eaa8c335c4042545f80e2129c215545d866a0fa2a2dc1b703720daa8c3d18702b1516621d84b0a8af123c32184b2a22b0cd488a83e8a8ab0d3c5455453892212c2a28c00b0379513e11c80a4947728e451d8405147d50f635086c6a7071aec3944eab87821d1274acef11e2215dc7944bbb80a64e0c0414bb18456089c7f94bad975a50f47554bad974e08ac1148e94974f3e2c74f4ba5974a2eec5d6834d17692e965d28bb106ae2e9a5d2c35106c22e92a26cdad289710d46cb4f9581fe3e52a24c43b006a0202a23c03b0141511624880b6a887325421d8d7ea883187c216543f99b6014c63f543d846e3e2aa1dc865096550e632993b0a86f1fdc0de543583e6381295cc03b25710486090802aa85716642184f958d860ba27c0c23f047a3e027c5cf951f8608e47c54f95846608bc7ca4eaba8563aaca19c22d1d1d047e08f802aa8633a342bb8ecca85f124405c40bb80be125c05d542d896600fc9ed542b846e08c411a8e84a85311dc23486530bed509e3519318a25300ec8948408a84b122c25954238da61b44315542180be014c70f541f8066507602980828f2f0fcc3cb541b88e60c1403b9156a82f1f04833541399e6419c6cd44278a12109c29c52278942196426042dba8260b6a611c5ab091e1f42606c64909692ff62e587d08b9b014c91387b4877312dc2ee84330ae2105216dc2db1f3a11ec7d684831d1a12047da848d077215145fe87b50f6e219c25a85cb0fa20fd47d2800d0c923e2431d8fb70c6e1f042e6889308d611942588433258a3bc413880710c62413c215873502fa13f42aa4bfd813e028c00385d70ba220e69bb84b48b9b1eec43580a30bae12d21dcc883111a425c3df886b013e028c25a80070b9a1f4216dc2db07723eb423f8e8d02ce426ca0b42db87723eb4a0d84e109d2139c23f8e8d02ce505c3de879b080611f41f78fb51a7634dc38787170e163ee47c98559283a172c2e985d7167e2f0c1c1838906f2308c5fe8c0d05b6205440b87a3107206b442e828b042150765648405155e12ec566541b87723eb423f8e8d02ce503ca0b541989363bc2a0bc3b91f5a11fc746803b08fa501c7da541582da) (q (ReplayFast.packedGroup 6 0x59c84d412382465742548d163013d048e09193710cc6198432b8ca31b810da623284710bfd0b0633f868d0b15048e54882c106d209c425485bd274e40fc31882b90576031c09183c106664142548ca910ae24dc454c93c105720aec199820500de132cada4a998582575412a8dc10b6e059caf24a918bf21c7c39282c12baa347c15d826d0e8209a412a93e726e256b423e85fb0b7e168416195cb040a0cb45498a910c162a6268fc2c50586347aad6c5f9058257549b895acabab09c425485bd274e40fc15c82bb018e048c19983d720a156f636a8125062556d6aea8da6994700ec65155ad9b8200ec3928ca382ce027c3de87b70f36219c65195bc9ae70e4c0a4839a9a871c949d74369807634a4113816501420da43de95ad1a8534a616282c7007635cc69485b7044656d2af4c43b2ac1579616282c70076027c3de879b042956f669882232b79328e24795e51946579e31f94b2abcb10ec9c455cb858a0b1c6a182232b964ffaadbc2b905760ccc102411f80ca2344046811e9b6b00ec7f895b71b69578e35c858aabc30f7415f55df826e46caaedc4a32ba5572e835820ea6e308349b895cb0c6e198c6758c750912129c6d38d931ada05c48ed55cbaba2465cae5840318ea11b423885fb0bfa1ae46898065008a035401585690b154dc61068ceb2b964dc4331863718ea12242538d932bb6369aaeec1672571576e0b391daabb355444325371a6e25742aebd59b08154dc61638c7508e2128c25385fb0bfa15c49f381e92baa4dc469855d5858e0b0c6c98d37086a088c84755d388b255d2ae8c20d19d50da601d809f0f7a20cc16282c30472568c1b495cf8ae2573638485f8ab9711941068ceb18eb465c16282c700ca31d406282550b6e08543cd87bd27fd4f9e16282c3057e347e1b98381151131d603280c32a520b0463a93e71a3d31ce22f8c72a11b0104846525d807249729dcc3232771232e02188caa4670894919520b843e482a830c21920c118a687f8628a59b098c9664bbb89362eeaae4c48b27914ef622893bca40b48149af5265843a4992269c3f509a5562e018958aa2ab00cc8aa50e9863a43a2a9bc6a52a6d54be3ab952eab8f1a7c36e549d805e52727c0c2371f014f8e02293e2a8370c0ca0d53c386564f0a9d3c271274d49ce1f9927290b30fe442c456387f2158a068c2c901a11e9e16487a6904b0fdc4125183807e460aabbc4852aed557623d955cab8b0ecca2e54b9808a52e2a15c4a52855570e23f80aea78f0c749e353c587524f1297cc04d25f147768ee840aaa4f0e04a935471809651c29afc48326bd3e561978f94ab831acc37355bf88e217f2adec2c5058e56ee2db8212a55b00ec9564ae995ce2ab43ac8ae8ab7316dcad555b7858a0b1c11385b72b6b0284ad9d06b042556c689b840aab5f127caba55ad8b6e1e6cad555a3807608e4ad180a0ab570b141638227042556a608c818eab4f0f4c14d55a586560fb2956d2ad045e568e3de87f72b1d568645685e0ab0f098c05b420d841a3704abfc49d07e64ffc0c187b50f8221843e880b90c26154a88fc7b510c2154a646c60f0aa531ce30486132966447c2a94b29880a150a3cac22323f108363ca820d191a2ca42278d929653465c1f9816726e64f6402887bd0fee12846898c731b260114abf842b0b3a1664ac38d6d02ea141c5945587812a34dc0f482392b0d2ca606a804505820b1416193e306260d140ac8b290a7a14ec1708698991b0fcc02f8c8cab3f1d0c318420d80760fcc16482c71926014c24d820cab0b05049f04823846656123cacda710461e52646c16726e5208e248803b07e60b24163805f086a1e4443284b08f2b369c2488c8d1046364a106c7910f2a1ed43e2820d0141208e25293ff26561ed2106c0b7041a208aacec1e92185566e421959790d25582646c16708660fccacb937327b2014c3db8c8d2b33219cab05597ab2e10cc9ff87b710ce514c2288d8cab2f0fcc02f937385920b1c01d937327b14416882862aab2b0ff4ac9c0d5004200aa823c565208d564622890c2a32f00ec16482c3229a13a48cb52af80764abc8a6558f858e0b0c01c81c4a32f05b48cb87b8ab1b0fcc892514580964512ac5c2c9058604bc0755589889647c29ddc4552775455616382c322a9561e16382c3007206f2ac2c2c5058605941e58366ab0748bc2585581891610e4a47557f893e534a97ac23125e955f689b84aeaaf7058c98f557991a20262abbc247015955d623e8663098955ce89191b0aae34bbc04b556f846e55b625a90fb29ed55ae24f842aaad3092c855509590ca1f04433880304b64254a5b55678fe62012848c47d212155968e18084aac703dc0155561891a12c2a60c053258946061ff9180a14311fc05684a3089a01c4a6090a1119e131421681dd077a0a9430f8278a62705f4061515388761f6601a84e9025e058c8a987b30fb24c4a2bfc85b113615faaafd08726d5557624f84470989556e22988bcaab301fcaabc00b038155562858428aaa71974831555187ea124c3e8554f8c5e18b41e085c50e8555362b8840ea48f0134923554ba46a17daa31c543091a425ca31554989364caaaa3c047089610429bac49126ea12c2aa2c83f1092210c3e087b310d202dc041828909654236846840aaa8707cc10c80530066418404154cf8306) (ReplayFast.packedGroup 6 0x48c55a886f0fda465c104808f15b2289436583ef15aa36e47da9035008215e42c98409159a149c2898adf158e0ca436e850111ae238440f879d034204d2af4c1790151465e55a8065012214a456642599fba12a499691d102fa010c032825903d208041968fb50082069c10c95610812219c43784df0fe21fb48d181bd2bd23dd23e6c04300ca465c48d915684b3024412bcdbb25dd04de022813701a604120d0c3c7030a067c07281a0822f582476640cd84ae09643e64061819a01840958501022d583e0ba8158ac1b1cd43c3560b82320c4ab04ce9d1b6a3af424586490246581e433960587e64cba6dac06507fa36d402191572645580e2d882252439580611291dca76f201c02085770462210c9db91dcabff16ac8ee4db5998a11442538db51d1957f631d8fdea897190c81a53218b6e4c82645c27511c5232e465944b19f6322c64884371b21322e21d8435191533ee2538cfaa897232c6d686d50da610cc032842f289557ee2bb95f9846222d42d895f520e557de11a91b8a0e7087c83955f58f361fdc9b58289243957c621a8ebc9197232c6d48403086a510caf88d94abe715dc49255f180ca0ff48ab8043198957be3fc85e0abdb068c4428548906b20d445b55598f5a5562af4c0e901ce066aaefd2eb110545ee11885b122f557461e9819eab7f03540ba8104ab735544adac883293d524eaa891ff82c613a48ff517ba2f6524aad9c17704954b760a192ef239e4b7297ac25d043e4bd28bdd17b24394576a4f871722b956b6896880eab57058ca4c55a38e6e30caab9c0d502e60412231c16308c6425ca4cc4e90a854bd63d2917b25e9524e2bb82310bb95016467940527814c8612e86189197232c25384a92642100c1f99119205240ac2d89493115a4bd47d65493a5d640aa990c3f3086a407480f92ada952308c43248cb919610cc9568ec5232e4bce80a84371c8d4ab6219843b086a38fc75e919780ca010ca4948cb886601c4215842d255a465c76288cb0406100c1f790291fae391c2bb81f314c1465e219843b1b6a393c7118577232d36d6038842d0856232c74e8ecd286208946da52ad9f5a10cc9568071085a10ac4658e8ca5b705cca9e52ad87e610ec7278e23107316c42468649107149fea088866a3670f4c14f5197891a526a6dac6490b625264a594d9382d2527c442918a9adb05940cf4d65879e067a6a7c26d018e084e1d982ba81b3084c0ac80d9253d351e84c80a49a63088c6994d2987fa116c48d4d2388d211dc2fe4cff80de47a267dc6d30daa01c42184ca3814a448c2044c8384463e92640c08d013131f62748f3a98eb0b2c0858c7a910355cc5654831a6c612ca411c3f323f1202e04693c104da09a446784a707fa019402295df2366455c09e92f12b7a047e3698430811b4f0413688cf094e54a403281fd023e0234216842b22ca0494828411f83fa4f041368269119e129c1fe952900ca455c99095bd08621b4c2c4811e8f4b069c96d479382ce150a179c4652b7d0bc61118fac85df088c79c42ed8b6e4baa133c12f256e0024075421385a20b340ac420d891e3dda0e1c0c3031647a203dc07b2ba1048e21a84b280f701ec01d83f3058e0b24031821701421ed43c880510f7a1e6c16295ed099501ee03d8063042e369c9f3803b01420b1c3de879b0fee0b1410782c705860a240de8d3680f7018c10b803b01421edc433807b0246353c6a395c92bd200ec1f982c705921ed43c887bd0f36018c10b820d05e60bc417782c50f4a202cadc8267041d048e03d8063042e00ec05087bd07e60b1c16487b50f2201443db88670f76425c430879b0246070c6da95ab04e212a432b85bd209e18c422f817d0e6a154a0e1c1670386084c21d84b108be56aa109cc7d2b462ca4ab041c398ea129cab084351b25048e01d80a10f6e219c3de879b058a0b1c7f88d29042654a422f9459190501ee03182431aa9018eae8806300760bb40b3809f0f7a20cc4118d6c80c7018c2b8812300f6059c8cb80630ae24ab467d81752b6901ee16382c300760fcc67f816727fe4dcc95c87bd0fee01ec0e18d2280f710cc02881e900f6430c640429d84aa0a7233bc17525e5018e17695cb02ce1eec84b80630cee19e638485448cef11f42ff85a92b6519c629e927e85db048c6aa40639946048c33c88310ae200ec54c93ff0f7a1ee44198843081a14fc6aa88230ae24ae41f99373041a0bcc17885c9087610d43d2806311da1f748cb803b013e1eec3f582f305da19dc33881351532068c1e987188cf3328c2b881230cf2353c9568d308cf315c4091820d0cf20bcc16482f1058a0b1c01d83f31aca572c3de87b50f721e6c430879110860144205843b086a1e4c4408503043a56cc83e820f08be370412a84a901924b060be854e9acb00ec67f93ff02ce03540ba87b92572210c21d840d1902137c9604ca3ab5a048c65188319a9e3fc49ff88311045328e54c95ad0246328c6b2863727cd57b612a820e9acb18dc6a3871327fe35943db865310ce357caf5c48f096957962049137a26e12da67fd19719fd572e01d94a6ab670b14163803b043a56cca5355ad9946048cad6919702ce572c68555d588d211dc2ff55cb82ea353cadac21d145d56b631b93a6a7cf00eca5990fb294d4e9e9ff93718f6e347e43394b2994717e43848a99a7fe)))) (q (q (ReplayFast.packedGroup 6 0x1994b6991dca4af0bb40b89256adbb580c7db56db8b461a343a156d98aee22c2b6bce532dab10dc81056d38aee3ee2891d1b12246460ab68d2eb107d5b3e2bb82daad9b15dc7db56cb89361f42b61c4992d855b2605087bd116a42f638790bcad8f1cbc56b56c580d610bab61c70f0b560fcc9759381115a5b0620296b0ad7f1a3c39456bd8c7240aab5dc8811c095ae626f815d22495ade3448312ad6b326464a8312ad6717245d856b18b5618e42ed56af8f2e15dc63e9128ad5b1b4431656ab8c7216ac38785dead2717242018e952d255aa69398f72ad4f11bc23484c4ad4b220470156138aee584c40355ff8c7257fab51c25505695a86433912d2d1d4a962b892a4ad3f10d47d2478d8d9e1b443c6569d91023db2b4dc49110615a664518fac84cb127402987b50f721f043d680b5016e099404054ed894a1e3c3c586e50e7a4b1c21594ed08595a5e115803b01421ed4248969587e64cdab49c22b0f2d5a463e8883ead1f16ac31d85dead1b16ac31d85dcad17127413181d183a20282933c0a10f7a1ed43cd87c124ce4c929edd3db09652336137873d0c59099608783ab04ca2332b44c46d08ce131ab43c07108555a160b396838e1e151230bc6c90d96185ab40c4e91c11216602293fa835b06b442c567f8c76123c418556583e65594a7844ad84aa580a08bc4ad022e3f5ab3ec4e927dd59ee1d7837310790346068885eacf358c43da5677886e474a8c2d185010159d6b308796a4fb529c249927caca7473c4714117822e594c256966108060fbc11b809d2ce7093453c567187a6068ab37c2cb021159b63dd90972b563db2b35c131034559862bb8facacbf36a46d691ceab4f191cad35653895a40a29f3c6070a9912b625681171fba4b76115848d00760fcc05087b50f761edc84b88672966059c5fe8544895b594c21d93e70c92393cb30965308664f9c32484ad0c9618dc08b803b0806512c2538065085613f42168cfb206e16746dd965f294e1ed43dd8861212e4b74b35850b02ce1e4c2a291950a9a1c2402290c301aa1cd4100810906561e1ab35c5392cd3137c3c95661a7ce1924b30566791e21ce2b32c4d50a1118662478618acc710d421d8e3eacc351acb2953e7a7ce045a9b1d3632849597e2828507094e01c428c86e50dc210b48c6859d11420c4ab2ed59929e1596e01d9659ab320282b2bc32b0625595628d8430ab331edcacc5653822e594601d816723b25582b16c7b72c59593e246821d2269593603884a7085a592e9e081e32809592616e81068fb716ac3ed46198b561862b23d15b0bc5591610c8f3cac870bb44324235846a1c5c2f1564184ba58fe2db81a723f158f69978890a94b1eb484045b38b665292b1dc76504f955f6abe8aca87cf0ec41f3534f89d2276a6b1c3ef286229e2465c6cf0a6d045e46581171ac64d3c7eb48b1881622c42f040d381a600aab1cc5ab25d54d3e723934f205158dea4f816921c558d60b080ecac670fcc3e8534fa69e3eb2b18c5ab092a1f429a7c035100e15dc11881f3109242343d9934eac5f0ed43a25607a7d20daa6b1c1171196581c6b156018c7616ac2bb9600ac0f581cb15c48d2c5558b643384b6ac570fcc36d84b0ac5309543165627959613a40b193ecac0f581c7ee56178b3a10c2b03d6172c4e192425b96172c0e589eab0803510ce21a442087ad292e3ed40f98085010604bc0058f750fe2137c10c81bd05a6468a14ec17d032a0a72b12c1f321d1588e1c58106ac4316c410f85deac3f0fcc176429d853a238a9dbc3cb276d58661e987370ebd585e7278649096e393cb03c48d2c0d582638b8e2ca76f097410d829aa30b037c3c8504382e646126b1ce9d1d9a232c7468d278c924eda44fc34311cd1b6e2d893768343410c36d88a5113d045e08b8dad022e232c0d08d5d2c12358c31d8d27226e201ab04cd5d27aa09544008d2684b305dc05441a19b7e33ec0d0848b1b2d068632496070965045e08b8fd7022e232c0d0960904b1585640380412c295826b0c960904aa585a2c9c5ab0c7a164ab0bd6172c3b18f481556199b52474493680432c3205cc06a91cf01524f8c125561babf2211ab0cd57b1ed9585e8bd8fac90032004b015615abf6211a6dac7350c69096608b8ec4834340a408bc8cb1b6a045c12c81a0ac27211c45a85e2ac23427c99356098086480c8bc8465246756cc05651978aee423256cc3b307060f92563c5b124652afe0208a258aee47723cec36121d1164e02085770462477212cc2590f3a2894afe859309524cb2512c13f091a12bc433884115963d223cec065008602440f482590f391f362d895508b2757f46ab85928f3b3e240d38577044a423212cc64904b212343ce808f0f9a2ad4254866a8f3b192412c81e900ca010c0498079096621b4409919708ca12a48bf80ad0cd6082410b8a2515b20a6414f86cb03a60f441e383d3159a14742938513157e2b7c56395350222235c470881f0f3a0b0c09a8a9301b6566e196838905c5465e32484b310da204c0f4917904aa087c14c4259891a09622c9d1d125dd09669a386490966219c42088072b063cea0d0c1171b6a232cacd81a1008645bc23280ad042e0194060825524da122412c81e91fba512c25991690531096633580431fba512c8cb41a1a03a09647ee866b0916010c03c84032896) (q (ReplayFast.packedGroup 6 0x19488e8257156600ec04c814314e6028452d82a304861ee4550971d05c6210c54e8a8d08160d340dc8f9284af06641368269063203d412b8ab3854229ca12bc099041336fc12b419980ca031418c911d04120664557c21705de088c79d848902be453495c87b70ae2219c924863709650bbeabd82ee83330664542c1fb03fa0194062848901820c6489a965e8333082418c8199042e0ae4330855b155d0666032911d018a122418c8199226a3db20ccc065013204a4060817d018a122418c803b2a52057c05287bb0fd62a1441881990c6e4c42542d02b0b6e55e2104c065223a031424493c1063203d4a94972b04124f24b3796f1150a2acc7ba903502be1834a3753c9ae4600ec0af80a50f6e219c81493c92db95cae032911d063203d4a94972b042e2ec415c82b507c2199ab95c0c5091200ecb91815f014a1edc433956120515ca61bd8158ae4744d47b756ddaac2405aabcc03b07e641a218cc4332af25314136826904aa128caba80652a524474219803b06325b747ba8d191a2a3cecb7092ef03d2026218cc22b06315b760af803b014a1ef43dd879b212e5c8c3d296dd20695c8e63e8792aaf310cc0329529223a55e412a826904da5c8c01d9729086a5c5c7b2901f1f4a41ae835914cae533db47d6902b05e2057c052906ba0d61e92abcc43300ca44749e080c12dc651340be9729086a3d940af914d0f761fac0cd8129031a062cabc5729a7820194219911d007654a47b6902b202a057cb8b80a50b6e5c9eaa887b4ae4b003c0e2572399f6129c640842d2e434594977571fa0523db47d6815f2a0a41acb01437182b605541b88379057d5bc611596f0acdf08acb3750c98d0e4322b8ec2cd23221a1c977571b8d02171ab8cd16301415c5e178843519055c361769034ad9f290451b8755148d5aee4408f3cacb70e2408452a584463cf2031d2a52e1a5c5c03188812cb63db423e96cf2d761164b4595531eed5c5e95292731dc556be22795aeae2b3fd431f8ff6aad701ac227956aae1b4a9407a92731ee95c2e9778098ae1306e4536426785aa099ab79c2fb2e154a9601d80632de65c24b8692a52e2a198c23e80452252137c09f87fb08b207f4aba911d14e611c400f82430bee54940845715807602843da87c12cb65a2c815971306864052b89c4512e231294aa4570d80c600ec95297092de6018c01d97110cc611f4b67816701425c343dd85bd212e19e42fb56f5893e5bd2b88c063007602843db88672e225584723571180c65c2401d970fadf20282b86d68b1ca15c2e17c827eae135bccb84847d0cc6018c01d83f301421ed43dc87bb1086425c205857102ce15141768709272a3caa94ec2430bf21c9c94e57099e46018cb2d5707807605c46a397058e261512673cce519ce1a62b81c24328f55bce03180f500765c0c0229705027e5bcc81484590ff6024c028806b203a125c0508a2114e61ed415687c11542065405a56f380765bcab45c5b72d155c1607a8f28ae07018c07a8f291c9e5b3eb7c916ca5c31ed485ec7c12589099624f932a834b095490e4063842e42f4b67866300c6059c95c85712492574a031d6cf042e00ec14090bd08fa018c0d281672572027c2b8924525e200ec97081b71a7609947db4d41844635029ced39127395bc61118fa6a26f44dc20556cf834a0e9417856afab9a1512b37c2231f5d4bc61118e14a17b03d418cc2231f6906961118ef081eb59bc01d81a501ea059405287b9108610244038c7c81eb03d418c9661298a095485e96ae834b03d418c9661298a09b412a84a32cde42f401d809d2d5e059405287bd0f721e6c4218807008a01942e482511a7a34e4992891125e2069406956af90023e4a07ad66f217a172401d84032d5e059405287b91086102c20488071d2a31f401d966f014a1ee4421840b2d9e201c3da83192cc25acc07a8fa4ad671f041a140f5808a0ff4035844f29aa024caa98a390b1203d2b57c8a31f25598685e803b2cde5abc7f88165014a1ee4421966108155abeb37965aaceb1eec84b949eab2301acac8566fa17a5acab14c5912c5109be1da863084d709ac137529785a259ba85ec22b0f2e0c6494b9675094600ec11596cf01421ef445a90bd2d2711642625675845659d418c92972a5208ac01d88a32cfe3eda94bc22b2d5e0c64b78822b00765a4c45180a10f2e0b6c3de87b50b6222d43e090bd2d165b342509063089e3e9424b9335252e05f423b970182ea42d2b78c22b2de15a2e01d968aade300ec45180a11de25bc47d654d787c20afa424c66529151fee22c94d684df09bc18943a5a8a60d6e87d93fe8687017c9624319ad320a0401d822b0b625c042bb8807034e200445888471092465c847879b0f7e073418c93df014a07e41d2835b0dde0d0c3fd5701ad323852b7fc807108e1e6c25656fd880215ac23c56df8ab25402b4cc03b045602843dd90970f7a22d4451969905b65be477884a3217a131c2ac96851f7142f62d8803b0c6e42f4b6f56f5889a1302b2bc2cb2cad5a66b7a9698adf70fcc97556f98f6a5bde3e094c0adeb08acb2d56f381425bc63db886728a55bbe19b83e8addb1d2c87456eb87c20aeab74c711079e0daab73c11902895b965518753159d3936b72901b086e3932b72c43508763912b71cda9086a3652b70c5772c06559c9b556df8c6e) (ReplayFast.packedGroup 6 0x21c664194c51a8221c4a614d4182763202641c13b1f5a320c09d8d410c76010c89a82db015944d62d58217048245747c94d418276034cabd8f3c990706647628c831a3b18ec1f99643096d320e06981992af639f2104cd1d1a360c4a09dc13b00860194a948209190610cc04a808d1a6232d48154d31886a407a659c2410571320e6418cb31906082409d80432a521194056821704823ddc2bb81a7211e0b547fa4c838412034ca949034841304ec0218065041210cc04a8c83196b530c15094c4990704ec0218065041210cc04a808d03d2034ca368cb504aa320a65ac2090276010c0328433012a02340fd81fd01825b8ca2691ce841304ec10494c3298a21c61508459231d0826104883d10e232ceb7f917890e316ac2bb813b0086010423280ad042e090445887171fe1082643882690276010c13680d300ca08246df8dbb1966024417e82a1015a11940e14cb3841236fc6dd926890e304ec069920302ba21c2510d57b1edd21c67ba804109d24c7209dd52903323b3c09d94c504aa21c45468a21086602640f48c8380820894b704a21a3de0464251819902862882546c0d303323b32438c13b298a09540698199190504ee0cc8ec5033204ec04691d701a621c209dca8d086602640a1813b0332475c2538a20990720047664a8d833247a4069819910e33b3441ec0412c011d7e344858a856b100423384750bfa578c2fd40d3a7f2034c640421384423a9a069c0d3042606649fc95d31d89084e0cc93f901a6084c0fe80650186062c51042138956034c8bc826d04d209549fc81992a52084c15a843323ae026467d8cc525dd0ad67678a8d10e1084e41e82170cc20afc1f1819927f2034c171821300ca070c1108cb28427088465a40d388060ad49a381fb03fa0194236804522ae4fe441e82170332034c1548d310181034e9a381fb03fa0194236804522ae034c136821301810ad6641819927f254a415a875f1d9d0ad615a81fb03fa06649fc8065055203046628d319992473a15ac2b503324fe425184a723ae350215ac19927f2128c762819927f254a476782b504aa06649fc84a3094e475c3af86370cc221c625b886d117e479c768475f833220f410b84a7094601049fc91d707e649242b8840b05da20fa15ac19927f2128c2539529107a085c15c86370cc20ad41e18e8d23ae3b1402084b710ce21b4420887108163b3c76885710e6e0da4384875e944301946628d30907b20f49fc8065226a45e4061826d268e06640c58a20a26b20f42018065268e07ec9dc826d22694ee641e8045268e019406081fb03fa11b48ab80d5239e00ac34481b0a54b202c9dc5135808a11b48ab81fd05420aa4069483da26a10cc41e84a32ae92a76421840c907b44d421980652a524a948bc826904da4f2441e8a9d08594f269fc93b98332475a952d13527f2066425391d7abe23b1289ad5db03324fe46a093f9033254a48eb917904aa0fcc89a91e9091e58fa8ebc19927f247a4a94913509120fcc8eb82552c7d47a6abd8e78a3af0194060817d2a5206649fc9135094e12241f991d71cee069c2db9551282221948fc8891191a12da8ebd52903324fe489a83f30b6e5b445655135aaf639fa6a0d57b1cdd34c666491e899074fe4640c1991d192a3631f8ed09443331466488d0907b1144640478ba9c2026218cc5fd0bf216fc2c54199863203d40cc8a210f1620f42998d4110b3116442c483daa520c6407a8a210076059c41e80a4950b046494d478b88060664a628255063203d401d952914422a143c596bb0f4a2014421919508112a16abd92a49443576c0cc483d87e65c343da478b91023dea177c223044e3e4a12bc73715a506660cc825704aa0c6407a952905de202c542803b01421ef43cd8fb50f4a40d2299c2231a7d0666546821704ae09b413481990632100c032952908a20bbc022813f268e07f415482a7107a320c69880d3018605f4ade8167042e00ec20188770f164c742ad84df0a66475c88385f8907b085c51095dd0ae217e49c8883d07e603540ac96b902110bbe546831905de320ea94819908a20c6443b803b27452abe3db9384951b066418c803b07e654a42288877226a02843da82ed20551e2e392970305821d1c3c585270f0d034e236924905e61ae42c586890ad2034c1894a21a6a654942fc42e384860b8a05fc46f017e056a12bd3c104ae2884542d66f2de20d6e1ad95c89443095c10b8065018205f4062847108ca12240cc831900762a140478aaf151a089c7f882f11442156c0b3931d09be475c2ff8709209a15142998c831105475e2b895c1081614cc41f8c8389fa2ace430854e951b0c640cc8065018a095c5428aaf011e122401d8a8d05e228842ad8637056612d45518a2310ce065c8eb4a8d863201940628257150a07f410b847108ca00eca9482812bba15c42ff9249209a549431b82b30cc2156c87f8a8715462b3caf28a8f15a60d741cf93b8950b095c10b8065018a0c6415c8637268e0bbc244835b0965095e54282569443090c23782bb05e603541b9960e85e3090c33096ea84af4d1c18c8065018a122489a969c83330c640cc825715660234153826d04d200ec1788a8d1906122c5108aa1032e4e82559c257033209b41348a8d01312a763699720951b088c69e8d3925dd0b8e33094d684af066413682690632))) (q (ReplayFast.packedGroup 6 0x2fc6f08495017e00e40b3809f0f6a1edc4339125257a090c24083f51ca6198439285fd0b524baa95ec039017e0fd4716823924ad38467089069817e3782708c0bf1c9e08f431d84952ad920d605f88351c223e6c79a90691d0d20d641a8d7b1d6610e49b78f5a9af735ec2b151258c7e12d2834c43926dd36ce21c9002944310dc9b745638ac6400c2da8a21009232047f882210b6e12541fa80d502e642c4234886302b220241a08a8c944336cc21b8a21090a0914057817702ba3fc421b8f6d008204bc16a8acb108a1ccc27480f29b6702fc7248485048a16dc05680492926380a2dad0030ac64af483485b51d8936be1fa82ec8b6b036c6d7807b00b210dc06d8041092a0fd49c381670f6a1ee495c912510961eb42bc857309c2523c04080830d9616d26d7c059086e010424a83f51b5e36cc9c38167257244943da87b90af215cc27087ad0102020c2dad633025a06cc2da80d181a21e42834c041017e377c0b3849507ea16dc1119068a57b400c20c92bd086e4f5ca26c7d91cf14f5e21b936f1ed94af605f8ddf04464bccb52506f817e391a63aca6d29c2285a411c2d5146653845094563a0de4f5c2b1882329725132411c3f5017e384c21b80f51d16012464094d71fe1158e9eb906f092a158c95e83f5017e208c23f8049190242c40ae91131c59208e11280bf1bc2128c02080db0b5612541fa80bf034e5a4499c84df1046095426580c7003e005c03795bb2a0a05740828c750282473aaddc3f52cf155e606a960e8ac74f5c837856300923204a948ff091631c5c458552987ea535e0b491128ac7125405f92bd00820fd4a6b8dde835306a42b153d7a0de3e7480193d7297311fca7553d7a9723acc01993d6a9af08f4b3c80a0a97302fc6ed946f80724f5e11e85ab02ce5c9c052506fa0de02fc9eb8e15086e513e3ec8f3aa89b4fec21b80f51d194fee05f8e14a7af125405f92bd0b56524c70253b98e1e5ac295ec437100e20fc425948f044a201c42388b50aee4af4400506fa00641bc7ad83f527724f2612081772b854ee67f3816122271c5c5624835817e38d22f1d6e9106a178a837cf5b1f3a089475983f52cf246c20fbc32703ed2b1617688830a891e9635e82ea87930f2483740bf817e1e94a948dc48f4b444c56280bf0f4a3322562c0bf0d1219f49eb47a5817e33ec6cb80bf1a7a4ee48898065017e011c1fd8689061e06c401580cb0446069c01c83f50da61b5405087bd0f6a1edc3cd879110ce1e94ab094b30c1a107456253b9a2264f2405f86890cfa4ee466093d7a7f2120c2c39188a77302fc67d911327924ee46c853c9817e1a2433e84a308aa4eecaba8586a773444c023806507f602fc344830f1a6a06c401593b901aa34429dcc22300720fd40af80a5268f0bb43da5113817e02346c140bf811a0194a9480bf22264c446c351e988665392889d113017e0234a94900a817f02fc03291e926230fec0239156a3d302346bf506b88ae44726a0c039289d02fe6a0934703f607f4022806501aa473c0e180c108da11bc05f826d005642d40d881750d1a46423cac5b7034e1e526a0d06b1a8202348f48f9ca0d73504021906b24d311649fd5203915a1772835cd4120d647a6855806508ae463c0fe81fb0542473c060506b9a82010c9fc808d00ca400c804863b0b6e069c112906b018a1194056824122ba3f9a835c06504aa09a4136932525de1e6c049886d086612da6a0d06b23ce128c6a0808d08b255d4804506ba0d602340328eb3008e47a490180c0a3d302348f48eb2a0d741ac046806524d203142328f3b1f3a011c22b8411254b137ca0a5269811a0194134826d22f23e72835c22320d6444e8f48065222547a6032826904da45e6023845723d1444e0608047240541ae0468eb322f2123c046906b00ca03040be808d1eb6444c0af914d0c6e1eec3f5818d0316067c4689310a2f302348014d419a82479c8bc822504563a328f3c04708aa4fea8bccd4122f2479a901c18d08ae4f5a8f4d2ef0125479e2d58e8d1e763eb416d803702be18ecb3f9147086615c48f851799a82479c0fe81fb00ca45e431d91cf01820a841548a7aa2f335048f381fd03f6172403291cf018209548bc51e7808e019422b8094a2f33b1401c971ea26b3acc11e8f9c9a8302346a081fd03f644d480191cf23dd41ae12a8eb31eb641ac7ce4d41811a350480191358c76123c889ceb3296a3d6a6a0d4c504d209b422c970a996b00f40b082d501d52a360d395ba901708fc11e8f8e8fdf0b540e241998486578209dc7f10fcd034e3e9968c811b0234022880b01a654a409d87ef03322a347dd8fa90b625544441949f1f2e320612095e8951b01043f7819901a654a465a81e9206a5b3440388470fee21c6112936a8fdf02340328870833306643f78d391a7a320409d81990fde02345468fac996b4d1c0464c819a3a0662546d4c523de128ca61826d22251fbe403961f107d06660698fb501a602349a38dbb027636fc02081e9011a034c1f995292e1a1fbc41f840909be0664468826d02e6480a0ccc1a7297204dc1698179037a08847f9413baa520664767808d00ca2a3409d88718866447209dc13b298a09540cc88011d1904ee0cc8ec503322a34746808d254a20f2046d529027602344388fb6811b3204219918f011a32d4641d69f1f59) (q (ReplayFast.packedGroup 6 0x1f82480c71715a1099e2468d57017e0bdc18295952ac2219c432886910de1edc8ba87ad0fda32040a295df2bc2099c65392b720da01640be88cf1975099e8ba80bf0f6e577caf0808712024c342428245002e00b402580af207e05740bb826707e655ec1768d2084cf34b468382671acd24068ba95e31202012c68155e386060c0417b830507e655ec99782089203341c6c2812f12024cba681c30306020bdc18283fb2166455c0bb8051256e0824a4f8d02abc302fc34a868518f631dcabd8163190e150c855804b0906137c1228587082d32066ab95952ac2219c3db848d017e57846408c9b2bc631dc024930cabc753dc1118c7e990345d43db80bf293e4cbc1f980071902501c63b55e19aae5654ab088651096219c8ba848d27125784af195f1293e320465d960187ea4cba640c04926fa32046b355f1abe205cc9be93e51b0957c62558cbb199a12bcac08cd30b2257a613884a90b7a195c31755e39aae565424693892ac2219c42082cb292e137c8d18cc4abc30b3c16883fd00e200ac0248cc4ab2b02fc16782d108665654af184390876578416582d11aee013427b92d52346042c6cd8cbb02ba05d482296751ad157861fe807100560134a215595817e0bdc18281452b2a5784af1c0bf2bb15786219848d059610e421d95e11a1235dc09790ab143634bc12082d51ad1578616782d107fa01c4a7288cf0056225c0be804b0fda41b46835595ab2a3312aefd14d270e31eaacac0bf2b2a5766181830105ee0c14b5a559582ce10cc246904508721ed43dd88610fd656540be88cf1b2956562a7906d09fa517c68453a1806e4e82909c2cf05a20ff4909559387fa0b3c16880452425562e0329310a52f011409f9296a4af0b341658a3514660d3451b4c23848e453a57ec105065e042a40ac22724ad16d62da8afd095e308c75e45b595fa20543018c2326ee02fc6f094a910ce210475985c9087600d42da4c23a952219c43287b7184555f6b2a842ca0df05f44674c23a80e001c6114afd895e405457e906ea9af1ed49ff546581aa0d1cb074afd95fa3b12a04c16927dd4fee97587b495fb01c425383fd102a180c57e804d0892564a9bbc4a7089201c4026959495fb059c017809f0f6a16acb7d9002902b12bc05f8815091e18ec57e93771c0252d46ee537795fa12bc40a90691d792bf640a8afd258301c4253863b091e1124b43842d09fa1644a59886d10ca22fc430861904aa4b044715069805e5024a5448159eda41a483740eba29a1eec84b87eb0f721f543d687b502be00c409785ab0f264bac2a284e309d6068c1fc800d00221c2c3d1807f01d6205418f82d6a0d341a4762536589324a3a834cafd080612bc6d590688ad715ac2d0485590aa216a9a3c6c10d314a3e0cd854f10c21f92834c15f229a1ee43ea958b0f76425c3da85ab25d6150c2a283f9001a0fdc275870b24f21e8c429843c95fb2bf483480bf1c0a18ec05f928f1bc141a68348f5b20d22bf431d8eb3251f4dc48a6506995fa10ecb4c91531cf52bf680185ab15fa3db2688d60d0a992bf61f995df2b551c462b880dd1179158e0178439092a0fd405088310f6a212cac086050fa112be3888d1126fa34443888049261a158c05f8afd106a4d1c24a83f52c8612ba688c5630e2202fc9478d11086641bc96a8e4f295216acaec4d118ac6125405f8d1120d2059c25888670f6e027c01c8e14a51f158c05f8d1120d20d6c71a4d11a0de158e388928f26fa12541fa856308724d922b1c5631a214a3e9478439092a0fd49b2d64309614a3e24a83f50b6e3b140178fad04464d926bdc43325a916d6a18840a8ac71c442b185b515ff012464045b5a7f616dc201849507ea2bfc66085b51d152bfe94793868ac716dc21b849507ea4ddc6bd871100924c342018ff10e2205a41fa80d502e62bfc858856308d20c2c34394649af735ec9fdc5b7086e12541fa9377a6ee12c26bdc5b7092a3fc4762817119234f64b1987b4907b1fe40e247119af61c4405f883d19224fec71a925b1c9d4fee05f8e0526db10d4abd4c91a7f64db46488f7524b63d6aa27c22114e54db621c84190806116ca278f75090a09140578a7304424db2a27c4390fb14fee9fd8fb524b63e729fdc439289d20f63888d7b27f6574c41e80bf29ae10ccabe8e352bb7090485554d7817e1c446bd883d2ba64fec24a84190502089471a848321560904abe94d701b94fee9fd95d38c760fd404d934510cd20f605f883cab7b05dca51557d87ea02fcabe90ab117a085c2b8968d05da22b2abec63b0b5638a4112915ca9af18ec38b96a1095d20f621a94d72afa20f46fc557d8c7616ac24a809b2c662192a6bc4350c761254abe53d787c61e3a9b6c1771ea54d1e21a8e349af71c441fa8afd216642ac0ae824504823fc4889902895ff444c7d74afd9f5a36b42b14afb95f62bfc3058afc9a2335ec7cd4a9d953a1ee2648c43900b212549b648358c76393a388c0bf0e2220d46488f391c2628847454c9186b63a3241ac711080602fc41a8563192234445108cc0906b1c4441a8435092a560c73d483586b61c463888fad017e3854746843926de3cea388c8350e2210e402c8495268e4db473d5347887212549c44711a68e3b122f1c16105aa08ec38885e2a68f20d495ec3f5268e4e1a708c7b7270d20d641a906f1c22) (ReplayFast.packedGroup 6 0x31fc67983e5090a329402186950d221a14167869705960b446738cdd086a0f2c67e891925862a8401585f5011642f45524cfd808602b2679c35519cb010cabb4c7f85020c0c1808c7f19c209dc12d951b05020c0417b83e51ace32161e58a8298ff010c140830105ee01948ab957707ca359c63cc3cb1231257e1aa8ca5008620f4053828112be36146bb85b1091631e4670806522b248cc8bf4c798432069c12d818300be48924afc0a7050212ac08b895f1b3633cc21a8aefa49e1f04432956092bf1924693917b086a096c6724355907a029c14084ab06aa257c1238aef18fe321c64d81170c9231e412d917a95df029c41e835512be091c14084ab15de34b469f843b022e33f2577c83d014e0d544af8247042e0bdc181828103fe35fc0d381f3050212ac18183010876045c8cb8277224a33ca4afc35505ee0c0c053828103fe20f434a86850d2e0b2c4af8c7f190e08645288a6d037229e42c69577009231ec27d84e914e9257e1aa82f70606029c14081ff107a3214696843b15de257c69f8cfd99b650fc324825b27652bbe0bb8aee990b07cc10c8a5086ab35bc05383cb014e20f4642828106020bdc1f2830303fe0b341658a8b153629641aa81f324ae34b421d81730fb233f2642c28106020bdc1f2830303fe1a5434282cb18fe321411683cb14e242f49618aa50bea1632683c3cb12e12bbe18082f7059a0b2c1c883990e4a0fb24afc2f70606029c14081ff107a12ac167830505a2045c6c28d2d190e192411881f30066257c6b88d7700e200ac02481451a0e04bc577551b82ee329a9f5d05b2c052be60978a14907b42cc0bb883c83232be40c88b34a6eb096c54152c3859a0b2c909ca8b15360d5c5554d45993e07cc6a2483d814e0a0418082f707ca20f46b7512584b6294a41ec0a7079634e4053828106060c0417b8305107a07fc52c81f32d6920f65d5828106060c040328277107942f652c81b9151520f6541825b19d909fe22b88bc84cf20f42f040a79aae099c13f80a719d92eae1fd804b22ad14ce27b9470814f14cc5d5805f014e124485e87b50f824b0a85ec0a302ba329a697c43500c534261f087308a67029c115853297572eac0538ca71a121ed43e094c12bb134260ae914d208a028c63d8c9b02ea08fc6424bab814e2eac3da8ca702ba027c0168039242634ba5d5c7c1258a029c181830105ee0c140288001175634240b3809f2622564c3dd8d85041235a684b95aa9a1300342489336975701442558d9b262235dcb719660814f1a543428cc51a12029c0219213217a014402f931122ae366c697858d2be635da053ccc5194e342416782d102e605dc85e805100be014c6448c7b193632141fe802b0096029c6438bab18fd342666287e510ca220c6848ca728a610cc0ae817302ee35a4a388d7b89be150a6b4c4911ad235ec683945918f535ee6bd818320da321a6bdd15309d250246424d6986060c0417b8305041236148a98c9a9a13219466286910d0a010c9098ca702ba05cc0bb87311af634246b48d9b2b923612684cd092b92341a6b4c8830fca12441658d690306359c0cd87172812039c54b4d69a7d613a4a048d689af7115c34a86850b0e22f265bc1a70fdf00f43f74ca58086484a3f0d32f0f8509fe9ba8d5704ce1f8413f8cb71949335e0238410996f45343db88670f76425c0af817d01b60b341688ca702b605ec1218545196e52ca652c183194909fe13f8cc4996f1c2431b8d2284ff1f8413f8ca786020c1416682d118ef063c0a9427fa29a1edc43387bb212e1fac0af80db06060c0416682d102f6090c653815b08d232dc13f8c770922335c31b84b499af090c6918387057532de12186570cf24ec2653c301060a063a63bc2cd059633d42479125033e33dc1e1872507251f866538cd71a2a1f8463b8d7b190e32dc9acc18302ce546a63bc7e1086631dc96a8cb698ef35ec0c1959318ee35dc65dd3590f6931de0b38433013e00e496a8d2c8fc31f8421d830306020bdc18280452d691f8621d95df18ee1f849ff83fd0f6a32ec8ab55df8956564cb714cd799ae35ec670843b2bc5329eaef8ca72c1e31e466b8ca52b26339424584b110ce1edca7b822319b5583eb07945302ce219c43287b70f82027c00092c4ac1f31dc65b94532622219465dc0512179329eaf1806318ee329ca29959310ca5acc65d55e38d2a1a44342869718f2335c652804506b6484c67355dfabc23294ac1c48d27114dd61338d57048a4fe4aef95e32b064dd412293f922a6560a9bac2cd05a2583c8a7804919ae4dd40be8152ac1f05ccaf08cd6ab0731e424895832c6631eaaf1d5df0806578aaefd3f9048a577c219960f18f2321c1fd804b228a51c48ab815d09be014497e560fabbe10cc1228ced0922583c0c1903d0f8e1fac8368d072c6701240b9914eac1f014c8a2947102ba57c626f92fcabc74fe4a2155dfa7f2577c6708c872bc3060c9ba55dfabbe124467655df80960fec8ab805127f2577caca8c78abbf0c0c18293f900960fec8ab807700a21214aef84b110d21eb495b92f919ad577e02583fb22ae0144acad2c5299b1f0443294529757172434a868505960b5411d85770b1a2eaa938c3e1072548e638b94cc8f671edc42087b32471340e02682cb05a200bc27b8109021604a40ae92709903122c9c447e18876))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb4433917528e210cc2248fa500b259047c992c32cbe150ab20c247228a05e4b20565f8ace219c8ba85450d4e4e4c432884b084213fca47805907ea34dc69d870d2cbe13bc43a87a30ac31584a08565f8ace21a43d692b6a30b00c48c2529589be13dc2a1816f1e751be69af85f709be4a52370c12f2595159e9c982db1a7a34e4ab08433087610e47ce8fa525f23cec2b38fb9096a18dc32586450c7e3e247da8fb70df21b8474646f98b7a51c412292b309e217f437c9655a60a22f2370c2db229a05b43dd90972e0a15147c9870904864ec22b3d56108763e7416d84391f4a4be479d843327265954746965f1f6a52a47db84a5229a52cca0a816d0f6a1eec31b864909be218484b8f89081e10442a28567002e1c2438b86e108563e4c27e83e11a21597eb2a8e8d2ac210e47d2843b1f3a10ccb308fb72ac210ec7ce82db08723e9497c8f3b086634f469c914d282a1ed426f87c1081e10442c180172cbe59bc238929f0a0a10aab37d287094e492c778565f9a7a34e4237965f0855598625282db25f23cec69e8d39282a137c2078411002e10ac959965f8a0a14f49825655aac210ec7ce82db08723e942198d3d1a7251c445e84f509e252cc31b85671f6a4904982871b0bfa09147c486431f6e14f4959456788723e9421993930b9252a42c38fb70aca159ca5584a50c5e18ac2148ef104aa1cd427e8053016e53fc2a65407805e501ab21c04723e2104435f85670b0d590695b8f3aa4cf08dc12d92669b37004c83e44d58b8211c403595471b361354215560f8f82219425a51b584ba087469f83d3236957de409829aabe7005c03a92530825578e2f784c4abbf05e485855ad8b5618f4afb55a789be31f490a8f9cab2f114caa955938cba5572a77c4491f49425612d80b8896742542595443896a219ca20c7b71a7d50fe7d6828127263ed4324949b096a15c484a88bd1de2045c7ce543b848e1c94a1c5425846e53dca0cc7bb212e5a129c9d3932831503610f825b242256b4ad3539389323edc2468fad272601c424482db278211349f2d44120c54eceac492172a8d4e9622684c4a727124c7d2535d8caa131a961c15d02c64f9479d52518abe173c3769250a4af190caf5456d83be15b42d15233a136028a8cbc2192c811e763ac879ca2f71b2c2ae939298bb45ec613875518b945ee3ae87511855046e08c811b018545de3a58aaaa2b35b9456945bf8b7e15ba892c523281942f63228ff69b374c14ac44d79818a0ef40614d6782c6059c73d4c81887232026a2c4a3098d34fe10e94f69a5b022c6bc4d2b80725a6a693d3a52b01346e03884a70859340e2c89320993707cc64d4cf3a8ae190c43388311006336e002907c811b02340314a7994a25c2453c4c9b80a64184a0e4c87843a5a2a63dc05328750b3e16782d107fa53ba51ac4e9282920f63de879b1a724a4c6e14355817e045a104c7ad2b2d029e8bb8298811712ac181830105ee0c14053828106aa28d408b808b1b0a0fecac58c9b107a455c0268d3f03fe08240a281f315f120f61aa808b146a029c14084ab022e3614ac58c9b107a01440388d9b08724dbc6818d1a8117029c1408355095628d408b8cf30116562c696408b814e20f411b828106aa12ac51a811705960b4404588670f6e028c8d8916d0142057463d8c87005a13dc085408b814e1924a58808b014e0a0441e82370c920d5451a843319b60ff403893c1094e10b48ab82550b2200b405087bd102622fc14c86191a8a187c1268a7a99b73654053864919b628d2679c0a7107a53c466ec7b710ce1924a594a6b849a294251acced014e096c1aa808b014e28d410f821d199928d604580a705020d54181830104ee257e1268a6a8f03206447b435586aa4dc46794355814e192c6e480a70c86370c69380a70502337418182f706aa0a2c149820114a50d564af8cdd014e0d5414085c90c961c943c08a3506060bdc54182890402296251ac5bd0e4a18dc1c18a7705e61dbc318478186960b341658395148a28d45198a3d0d521bbc3c08719148623b446d94269a4f059c41e4cf3907a0d54a7b4cdd907a0d54a7b8cdd04aa0d543de87b70f36219c69c921d08be12d266dc41919b65092673c435257133761aa808b19ce337443387b729ee3312673c25506aa022c22f8cc529ee1ef43cd921d1a713376053864b1b920d540458cc529ee1ef44af87250962029c31b828106060c0413b835501161fdc66294f70f76425c66d83fd00e2455c0168cdd1afe510cac995ab1a2933761818281060209e42de82f7060a120498885f71a725ad42b881f326d5336e255830306020bdc18296e31b2a35fc21c958b2d6932169ae829492bf029c140808b0492257a63fc053296d257e6b780a706aa0a0418082f707ca0f2c538435586aa20f60458cc486ab0874053408b8956029c140883d06aa022c4af951b014e0a041818301095620f41aa808b12be09dc17b83e518fe096c66d4c7f990a34aa552c6490922425425a495f80860bdc16682cb00ca45648ab917f015a11b448b891522de2b6448c834d12be045c696495faaee34aa045c3550086029c140830105ee0b34165895f011601948ab9577122e24541f28919069a35ba045c0a705020c0c180827712be0bdc67983e50116096c54183cb1add022e053828106020bdc4af883d06aa) (q (ReplayFast.packedGroup 6 0x5b4c80651118c4e42a25f8c2cb065a0c4a1b2c3b3031d0d661b2835917e143060979634a17f11bc2388706985f1dbc3a246a38d464444a134b998ea61d545cc4bf5a18242fa1a7c34f06c60d745fa48e1986230bc4708c3297633fcc5d882251d095ae617d830d05b60512b58c06b0896011c91880950a22411cb6256a5a58a5a869bc94b2ad3f120c8bf507f806607cc83f569d808e112c0358096ad3738b4b4cc1f301d55a467f3968d8aee03aa7dcc47b1f7130c639a8c30a6bb12849ae5323859e4c8a15ac3fb0569587632296bcabfb1924b0e544b8c92512a979c6492bf90606b3192f280c30604030520582e648129a2c3f5268953ce10c94f2ad0f11fcaa9526181aa4982a1dc4852875479eac591e6a7e3562c9f8552f8cc25c0a0d6c5b9035947d6193952e9b63022c6d848bb893222ea2bac57523e94b7e00192dea41b087c906567f8dfa11e2a85ceab2a3a031a913c559244d421e09782649937493c8438c9aa75307cc01794f120a61ee4005950aa6574caca6787b5275159f624192f8abeb0864afa567988a244729bdc49100a64deca2c410d8c6218ac12a8591021959be24d87c10fa2003496246198c761862b30c3f52c610ee6a3b87bd0f6e137c45a88670771417e000800520bd4d8e01d843526c5483eac494af08ca483a996c065095247449969178acbf00cc0f98082a693102c8de85449937326c0f9821908664d249b5541f83e6507a9b3d03f00e24d9a9c7d03f23a24e3a463c48b0872231a89ec4a1227958de26485ef1179569e8828276a81f18ac88291baa79f142ca2f539388b24192994c45924d7197c2ac93aca47b1994219948a85b7013416d521f893a4ca27dcc45509853ede30f90a89f6b011c9354fa58e1e1c5c7fb4ed78032487a60fced7183e30843ad8c4c983f1d343aa8c1e9daf311460e874f188d3a8e76a8ea30c7a3b5a7cec4e902da503c8d84f9382da426c8d84f8ba0123f24323900c9f0305c46a04f3b8c420efc3a04ef18032007c04a4e8d9f023e2a70ac16d2b4e46c269ecd7904f134e64708c2f186b238469c4c31986a30bc4708c30986b1d443aa874d186934e63ad8c7091c31d743a988e098631d443a58c3091c31d6463743e7854e0ccc1f3485790ae238254ec03b153a0292642c23d046e3e0a206c03b247a103263ec2a9279d159e12d8c85296d03ae2b38fad01d6128c778849f1f4a017c96287c307ea12849a28fb685b7114cb2f426582c64b2a075cc7d1e7634e470a812f01d63a341328f9d0096159c7d682db08a622f4a019055098613140bb85590bde3e4c7dc8fb5079e58da69cc2651f3a03ac74685671f5a34f469c947523ce1154a41815d1de251c47d284df1f1142560bc94a298fb03ac746826526fa3e72132c0eb1d1a0b6c13294eb1e750996abd843301b603ac74685671f5a34f469c82651c2a51d40219483292a05747d28ef118fa3e2602f92fc84cb55ec2199393086e3e94ad5888310c24caca728ef081d742547ce93ff0f6a1f047c480eb1de2159c7d6939303064cd41328fa49f1303ac77885671f5a10cc7c487b50f821164a608e149f1342547ce80eb00c6572c7c450958ace3eb422990951e76159c7d6804d2cbf13dc8e2509581d63bc484a8e1500a6519e970914ca12b03ac77885671f5a34ee22a8047238a34de26f94648c471f0c84a40ebacbe3e243118f9d0ace3eb422994671c2a128c16d8d371a76059c9c387bb0fd6425c3c984df238a013479d812f2ce2068c7dc83cb0ab2489c2608fb70cbe03ac7da565f8c463e742b38fad08a6519c70a84a305b655d42618fb50ab2059c9c38fb92b4f1eeca77d0972d05188e0b383f328ce385401793931a6e34ec9ec87b50f721eec4308843212e1f442a185450d4e1384928840b086610dca728fa48ad7188c0f1856aa8cf159c7d68d3d1a72479c7ce946729de4f643dd909718fa150aa77d46702be3ceaa33c5671f5a02fc03294c5008a11649fe54658f26059c97e888d000250fe3df9384a80f14f4a324cd782be439c8a6456785b6159c70a8cd7246e3e74a038e8d00760fcc06a813f008a4e4c9c2816706b61ed43dd87b71f4a1f4484b886707fa564403585a90a861514a59802b09be1c242e5863728ce04147da832d02ea4d4c2fb540785b6159c70a8cd702e645fa9eec1830a86220c44690970f821fb443580b9033e0a2ca594cd78ace38549c98d3d1a72335c74680432b4e50fc2a18883212e21aca5994071f6e558421993dd1f3a5a7c252949526563bc2a1fc2db02ba45fa9eed3dd0a86057485953dd9106425c3e0886b29664f747d2943f0f9a3ed2a1fc5671c2a34f469c94071f6e4fe49718f890952493c77854078c76190c7da93f91f114f7684b886b2966159c70a82db23e201aca03842f0856159425293b31f6e4fe49ee5407a42a4a56288923099af3cec9c982db282a05b49d084df18fa10cc66b8f9c8acf4a547da856710ce45d43db88650956501c74694ef287e3e741f99393265d53be0bb949f1f2550fe8a28fb5293e3e4c1208f890b6250fcaa894eeac8305bcb3e52c38f6e501a94ac56710ce1edc94a93871d194a562b38867108245d469b8d3b252a3e741f9843b006a102c20486ab09c24b0c2a2925128214a562b3886722ea590426f92950a863e4c0ae824722895906201856710d2) (ReplayFast.packedGroup 6 0x30120fbc28f0c1e0734327822503ed2fbe1058beeaa7b43141a593c4aa4320a49e246ad8d5a162aa57c3b50e85503684a914507dd07861d881e127994e5e1fd840108ce4e5c2c64c3d859643141b6837f168e03dc07e832f187930fe7d882231d9130f63678a74968f055c19790c6958331dcbb841579f2a055a55ec70f178928ee2d8940c82af055c07e90c506fa0dfc05480f714760db419782cb199229d6a9e95792eb6473c23784732ed9055e862837f06fa0e0453a832f028a52bc55e90c506fe0e040ab83b3187e2b042ec85d7168e30f2560cabd065e0514862837f06fa4664ba88a3b07022b0261fd0c506fe0db4197977f017e0064bad4157957a0cbc0a290c506fe0df48cc9751295e28ec1c0977902ae0a0461f8ac195825dc45224c3f8bb2175c3879521168f5dac61f853f168d54861ec8e8102c628fa0abc32f218a2af451d94af028a5d44bbc97550bb2175c387815707b20f5c7f04157a18a0dfc1be832f028a4664ba88a3b02ae548474b8e712ed613a461f552186fe0df48cc83e12a415d561bf837d23320e04baa8e971ce213a40b18b3aaeab0dfc1b6977f0032054a5fac21f17e952be51d8157218a0df41bf832f02520b4c0a2975123323ad473e803f09d2058c07987d5110e56aa8ccc043015128ee55e8157218a0df41bf838107860cbc0948a75295e051407e841502ce291451f8a3b2332176401c8f9ea95f43141c0837f06fa29d455e8157295e059c5228a3f14765d528ccd199013d29d653f8a2f0a7e29d2060c3b307620302bbfc2cb07ae0ba433e88d125dd5df621b80f4957b43141bf83810a522af2bbdc47f01615de61bf977587022af261ecc3d167d2e0e5c18b0eaee711cc0154ac195822b5c2028ab8aed30ecc1b280bf07d9475e8eb8eb298ef057c7ad4369843a2fd20abc32f218a0e041b6837f06fa31dcbb495d506d217e40ac8157003e0ecc0c780bf07da0314329827883b306c40ec5769a18a0cbc0a2838106fa0db4aea957898ef43141be837f29465da463b80fd2ee531de862837d065e0e04aea836d18ee55e40a24cff861e33fa63bd769060e0c3c19782cb23be025409f8307065e0c3c16591df2eea02fc862837d06fe0e042fc82ab0cae5da41b682e908a21a042cf81e7004a31dabbbc22f1d655dd6862838106fa0dfc1978f952ee95db6037976caeeb17e4183976b15790e9e1d3889e957b2af451e577381d6359c5168a3f036e28babb6c307061e5db2bb8c1631ce95dbe23384750bfd5db69e680c4882f120420b57699f2a5da28dbd4a7043a46dabb4d0c506fa0dfc19783810bf20c1c159976b2ed228f2bb5c78307d95c5eb8b91d6aed343141c0837d0bf20acc183832f07da1e0c55e57679256244c144890c818301940605765948a291c3a58a42aec70a0c51657618d421a9c5a957558bb24022a1ec32728794316a7090c4ae93215c22050c5ae9243141d9975498a312142fb4c3d987a14fc6284abd957a2b425c1cb830a7e2e4a862c32f218a0f9296cc27725b209e20f0c3b103c2595ab0bc075094a585aa70c0fb29c15d7e33284c6811b5d74baf808d20065b347fd575f9d8a5b3475e575d817e399c0468f10aeab54f4a7050c5865e431433e94e101f603dcba4832f05965d54b2b953d02b25d74bad56c5a8623aca85ecff3217a3fc22c4d6c5085612942c44db38d9e1b443c24b3d83022cf46d98ffaaebb11bc67f53978bfa348c9cb575b876631dabacc5ed0b095d5e1d886d303c6595abaac3b32a795d4e07d8144aea345040a24ea584523a92ba5c1df2e955d2619783af2e924312ba7c53f13b15d360318f10ae9707940ec4b3d830238d255ec53f15792c165828b3d0a962d12ba4c67f23215d1eba38fcd0c763f1aba3c6490c7a401aba2c06f0181558e28d842d0a11076607e956283ab07640ea530f8dde0ea49df88f5043e4c3a356c6ad08211e660d3879926d55d0e9f2964cae83188413c543fa87e2232b9fd303191b060c24887c310ce224405c8c8d09695cf6ad58163111a1fb40cd573b82c64bf2b9cc5cb0a891716214842b0aca079434c92530a7a17148f5532b89364caa9f2c071093e4f949e0573780a6533ab9ac7cb29814a8601d92a125895cce32f8ff28c0b1814a4752a3806a4a8c8b657318b7a474413895e921aa031c31880f90bed043602f849702195cbe2519090ae5b4e1c0b39198ae57200c997825d264f004c99357278306487aa7ec4a900ca474404980951af2046ca7e41d583aa00aab92c6df14851a7e34f86c6ae471bf439f54bf8b6252fa0d2c1a50c615c8632f96f4a75b19549d6571fae4a03c2849c4a921255c7622984c4ae1b0e1c39741c7806601fa0dfc1c7000a06fab85c55929215c2622c948aa17319fc85c5703a3961512b7fcbff069a30a2b6cc0412db15bee63682bca33b128c8ce84caa1a70ff424f84789033206416c485d862e21741a690d305b123c6478942691f31ce432888c511f148360dc80ea9937126c029920c90e300cc64d47f990e21fe483956eb8c6218ac0f185a2add31204aa356e589fa5b8624d816726555b76aa496d38f6a4e1a850c04921415b4622a9064ad9b017caca40d381a652a2463c059118d5af62d5823d228d4d7623e935ca5df026404a806925dd413e13a904e913f1bbc44f8718ad7706e43ce5635a06e))) (q (ReplayFast.packedGroup 6 0x111c45e4a9f8aee35fa47dc68b116e355c47d8c94935b481c07548fb8d2a1a142c380eb240e556c6bf468b8d1626b434588b70c6e23ec6d88ca50d2a1a142c3827f01d635fc2d896e3157d1a2e34588de94eb42ac140824a8d171a2c45b8655194a36546dd831901d51a2e45b808b1b5233b417b86850cb24404a6194750caa0a04021926d27aa1a2c0328ad90c42373c8ab891914d724cc518c753125d22de45b88de918b416ca2248b78cba355c0758637118a19545188dbb0d0a1a542c393bb198a33b46bf8577116d28c632c8655135a28c46dd48b7a0e622b445b87c1213e1efc82f948c9463576466288ff0f7a22d42d892111b91231646288df135b19746ab48fb8cae022c6a848c5918a23be32a88df811636a2462c2810c6e36ec462811711be562c69648df85ee0c0c1408207022e0b341658c95198a36a46bf802f22da16c43db905710ce1c249da8d95059e0134415824d01d634548db8b5d05aa0f0c1c98d6e918b0a0418182f7118a237c140806522ae093448848df9b7600b432c86371b925b2466248c5840e20ac535468b8cb249b4342947529860bdc1408ad90d160c1418082d100860194a6293cd0d221ca46e4870f07a626fa415d6992bb11ffe23d84472e85194612d8ce88c1f177caa888ac8b2f2a5c1a68a9e8633096c9f5924e851f0f0409287430d1e14220abc3ab021e207a07fc66305e64242044d0c506fe055c197814501fe0224bba420b80d202520fbc3fb0802162a0f0ca312ec628ba0abc157065e04fc86340f786320fba044c32f01ee43140ab80892a2a0db429480fd2af25a9c2ad40fd8566440c1f640f7811243141bf836d065e03dc0a2852903c103de07e90c506fe0cbc07b836d059629d4197852901120c2c18781f707d907fe59e8a5a83f31d2c53441f7a18a0f5c07e852102ae1b041b696570d12162c20884692af10786bb48ef102a5072646b81c883b30ec415583ec83930c9c36e40898a4230f4862837d06da1d241f087830ede082c2cb80890a7e07dc0e486d303b22d7c5e08bbf17662ef48fa83a90c16548c46b41d98a7e0df41b683810696175c0ff8d5d02c6348cabc8d00839307dc10580890a7e165c3b790c507b21d242908c3d06fa0db41a596570392078403c81f90bae07fc0ec8b73181247d419390ee83b30a3c34e8c4b03b24f14620882b2eae23d489f8be0851f1bbc38c889f11da0ea446d8c4b23ea2e2a0ffc28f050a2e1c5c58b7316d21a74bab930f0c162e120fccb5f17822efc5d991f5064e1bac34e83a911ae237c46c912b0ffe223c39c81f90c7a1c620f0d0c507b2595c1c0837d0f061dbc1f081f70416022429f85970a42055c360837f065e0b2c0a2851701fa03dc9cb81e12e9618b40ff8b5f17422f04144860f1fbd07fe29f85d703fe0a3c1428b6883ff3f740b3914f1d3907de86283e10406055c09f951483b30ea430593c511f64efa044d0c507b20f84290815707020cbc0fb89e30ca22e24a8a80fd01ee0754b2b81ff0d1202240ec4651a18a0d2c1c085210e9207dc1b68c0b0ede3134a9088d7187a54cc62441f78b2e1dbc8628749187a0df41b683810ca22ed460b8c19118a07dc5ba48c5a18a0e041b68651135a0f840ab832f2a2a03f407b81d511dd19462cb876f218a0f643a48c3d02ae1b041c0865118e21a8446296570daa1a2462784cd0db2236487e8b4701b613bc201858a91df04fc0ff48c5987a43141c08c7106fa2f640ab832f03922314a8a8145173a01e414790f0918b0c3c862838114220df45ec832f01fa03dc0f08bee8ca3165c86283d90e920d2c1d486f10ca2235c462873911ea20ac9e248c5987a43141c0860f0c162314a1e8bed2eae31a2462d0c507020cbc56d82cb2eae41445b54651905254f22cbc20b0ede1e0c2908c3d218a0db41c0834b0ca2165c46b8829118a14fc637953d1829231662393c5180d1946635853f1885165e862852107021e0c2cb87490db1165e350869d1889082e862834b06fe1d243c1838106da0df461e85210ede19441058b4d16a22d3ca9088d71611082e862834b07020db41bf837d187a14843a487830ede19441058b1d163e2c8434e86ef0752165c46b912b0e7244fc3058b172eae2c6a2cbc6d91639082e2cb90c506960e041b6837f06fa30f429087490f061dbc32888c516a62cec5ab976123921bc41d4912b04161ce4593860b2eae2d2a462c6ef0bae1c64bb0869d1671165e862834b07020db41bf837d187a14843a487830ede194447688ef11b623142cb8b11162a47d41058b252eae2c4a58ad0c50e92148461e837f07022d4ca1e8b3a96270a3c8fa85d716922d54305864e96232c748fa8b1e8b2f239c89582cb065e43141a5838106da0dfc1be8c3d0a421d241ec87830ede1944588859716422c1c1d493bf20a2182c58d4b1196262d5c82883a90de21ce43058b4a8b2f239c89590c506960e041b6837f06fa30f429087490f061dbc3288b19162a165c1d493bf2eae182c5884b1991ce44ac165832f218a0d2c1c0836d06fe0df461e85210e920f643c1876f0ca2414458c8b4916aa0ea430593be963323b446d8b098d3a1b62328cb19165a2cc45998b2b165e175c375976123421c622cbc20b161107de1478327287a235c46f88a50ffe23140fb8bdd2eae304c0e7860b0b2e07e432884390a52) (q (ReplayFast.packedGroup 6 0x46025efc845212e05bc9f74bdd8e1e1502259c649092212ca5e5c3cb16692f2621d8bbf806a4d425dec48529d52ed6245843909612ece2fe85fb0e1215c49a4411d823a558a33ad12b0fae1ce433a8502975f11ec2074ba38d4a1bb42af867a97431244a6680b4973b13a41f985431106221c3e888430b52490c8c14b8ba2ea20849cc8544971309148a74b87802e2e1615280c496f71c3cb23968296eb16ac248822b04c607440028001118a4c9255ec22b15792dce26f954c96e3154c12a87350c612dbe21c927496db014c2488035087655125b5d6a32c052da635292508b3b11f4845407580ea16742164b638c924d8a053c0a729e52d7e910870f26fe22ca5aec5b1045246e25abc4532ae92d5600b842a96a71284331847d2e5e09c49e097309697087466d94a6948328b45208293146d0e8616183a120e22d2a5a8c33722012d3e1da91ba969b0ef4b054b4b8d520d8416b4723808e07543914b49871a437a173c6b705cd049e35b833105d104860938120968f044409a4b3b82221334073850321ae04d259cd72321fe17f2599c7172d1d2cc64158b2f84fe35fa595c58b0bed2c9e21b8062963f10dca4744958b6e1254431427f84fe237a58ec245249109fe16882cd163a11bc182830104fd2c7658e8b1f1aae1a541818b2b086611342d18b271b76018caf48dc3165b587cb694b27965610cc5938cc49657355c58f95751b752c86aa487b4963f2354181830105ee0c14b5a88df163e11fc59088df163e2c9ea5c957b1a292c9624f93a496430a5c21984372d4e13146ca847121a52c7e58f88d51aae0b341658cc5192a059c9c387bb212e1514a4f96830e1235bc9388dc8963f085c46f8d57163a331401a829701ea10cc05087bb02ce425cb41948b1b912c7646a95d8963716ac24e8862963308a457bc1a70aee16c440396d9211e211c1ab94be953f088cb454a9784c600e411181d091ab022c6d48d5708b20c1405f8301031e0a5c16682d111a9257e22c968691ab5a9c0ad482b9aae20ac13382db107b022c6998077017e00e441e8ce884cf01dc05f8267011633a46868037107b4e143da87c1258a01449884267817e0a5c22a8266905703ac46f8d5700ee1cc417b8303060a0c04b5a803919da014c9628aaf0f851cc623d82970d17114c8414077811601dc65f8453011601dc65f829708f613142518267ad4e0c0418282cd05a2099a03bc29706020c1416682d1090601dc22984c52d4e09fe2518267831e056a03bc04b00ee02fc855930d048234cc7f88db1191e1a4434282f7060a0b2c9be87311a1a051438b812f05aa2bda03bc68b17560c0c182807727f234cc8558db1034e085c12085b11fe24df4686827f0e2e00f416a857104cd1a2e0258483015a090412286910d0a1cc42418297059655747f88d331b621c5c54b82d529d634322e3c47f2d2516166188d3918710a5e2c28d57052e161e10c80ea8b0b03ac2c38225052f0a5c2c2858792be237a2c2c2f706060c141808297107a02fc2e4858511be1a2cb5a8cc5005e0a949e08d950cca37242e38587153e35fc21b95fe8b0f17242c288df0d0a1a542c3883d052e0a94265801708f6114c209468b89561a5434288d50b0e556a2c2c5c90d161614333808b10551d062248d1a8b0b20f434591650b8e16ac2e486370d2a1a143a085710b0a2c446ca83f52c62480a3a0c2970cca372414b883d017e0c0c17b82cb040a0c04348868b0cca1d0458c8bcf175e48345b14b198e6e171a41ec5c7052e1a2c34a86910d0a0c0417b883d11be198c33291650e82440458c8587277636ec6e48a9f17922f3c5e586150ea62e8c1558bb89633237c14b86631b762c642e3826319d92c6614b82b1054a237c41e868b06021a4433287410cc61a54342858727762c6454fca9f01d52c6617b868522022f7c5f48beb0ea6372258ad29320b6492a4afc6631b7520f618182f706021a2c4af830519da5ad4662883d22d9257e14b86950d0a0c0c182895f175601dc58a8447117a198c2c34b15811634cc0458ce912be171c24e8bab00a242124afc08b11ab35fc14b88d50cc636a246ac0eb10561a2c2e386370cce52e46dd8d150b5615dc8fe482b852e19946d445c78d16370a14bc68b1b860c0446f868b11aa0c0c58a8d5705ee0c0c103882b11be171c32f8dc906021a4434588df0b8e197c3a08d57052e03aa2e3cdbb0d1623546ab85c711be0c041818279298a331418194050b62257c64f8c891a7e0fd49fd495f860650142d8830104f223fc3da895f04ba55446cf45c791be235434586950d220c0c180847f04f2171c8ce88d511be128c180868b060609e406384cb002e052ca014b1584f25312589c44d1a352c462238d1a91f700bc47d80a091ab355c46a868b22c9235667688d5192a2354029868b0c6e370c4158ada91ab237ca6a868b1b8633b46ca80eb29e61e6c3e488d495b7097c24e94e891f7470cb3b48ef915a427ca7948b796de2dc41ab8b7a852f1a2c31b830306020974a79827916b62db484f85f1101a2dac3a782968d1723bc6dd868b0cba237a345c68b116e18dc18182f7040e23ec6ab8adb1b512c26839912f296d2b6e64a86950d0a20ac2c380eb14c200cc2bb8d711afe48a46ca48fb91f622dc17b83030d16081c34a86851aae3654415858701d629842bb8d7f157f) (ReplayFast.packedGroup 6 0x216642c8ff719aa02fc92c4cd5a05a0fec4b08cd51d7210d4b668e6c99ab33548fa4af7a11e2bda66ac8591fee0594816848b06ea11d4233843523b64ae431b85710bf60d54031925090b340b44b0808b07f6368c75c8cd510b2341c7404da387f640341ad902c95ef3f841ba8af71fed341e00e8027027e05d4a0392a723012bde1f58d0690b34db4765437592c23b4457b8da507fe49c41fe91b70316142442c8401003a008c6d1838f06ea116448f80951236106c88b89269b47059c483437595ee368c26f837510b247d4726843509d23dca726d1f51b4a49c41aa8af71b46137c1ba8859042e511c3dc8843007611d4233840b0ae217dc31b93632d510dd6239801d004e55e40ba83750215369610b91f5288e1eec84b879315ee39348db817d042e47d4a2387bb0fd6007401384df02ce13a47058da50335393657b8859042e47d4a2387b90f5a00ec00e8027086e2884a3491290252137c6038f789b4b04a46034859842e47d457b801d004e0ff442c8da309be10142748f6b180e04a409f8e451c9a409c7f093a91f55368e8fa8217288e2d8e3dd90970f2521661fe8b632036409c7f091f5042e511c3dc88432252137c6d28da324e22bdc00e802715963dac603885902523914ab28faa96c747d401d8217288e1ee4421840b0ae249c405987b710ce11d423383fd095612dc31b81672476478c38485f716c549c69879248a04f409c938530f9e5a085c8fa94470f6a1f0457b933502fa46de23991b69bef0fec4b081671d7134be92f8f1695ef0fec8068d2f08da119c57b863724a237dc262843308024c3c1fe904924ea008c03180c31d5638ee96890389bef2bdc31b8d2f08ce11b4b4980231a5e4944265927524923fdc10b8e3b1bee018a71dc3fb1c754c3e93a925115ee18dc69783fb201a4c3c13882a1264a018a987c3fb201a11d4200802308da0ff4265862f00c6445c9924df7886e37dc970c05f254138ee71d8f17261e0164970534987d20bec2d1525187d649447f0530fa93a511c71d4af795ee3f84987892b07f60abc8068961264a018c7685325803a008c1fe8433264949c61fe89611d860fec800801d00464c3c031927108660abc992c0952dad4c3e5c2892a8b4f076c2d350278c6e1004011846d07fa49c426580c3207e4124755902725a3249c3058932a4e30ff41fd900112c23b0c233846d00c610cc2624d2f87fa4084816927115ee3f841fd900d12c234bc7685271a05a49d47fb816523c649669388fe0a3c7085c05187b5109611d41fd846d07fa02fc5c29259200238ec2579581202616448f1525981461ee442183fd0076393420580f524b12e16011846d170949662b880a30f76425c23a846707fa0d6c2a29259204949d64b08ed095ef3fdc140927092c349d48168af725a22584977c467003a02b4055930d29f54b4657b8c79048a091c7f083cb1fed31e6233801d01592586233801d015a2bdc63c82451fc2080c4b096991ca54a4e36182ea95ef31e48fa8467003a0ff494980ad042e09047fb96d715ed4a4e1fe8fe11ca640844d6903698f3007463c8ff72aee0fec1f79635124931e6a3a94c3252653ec63c8fe0934b263c1ab89a4a527530c10b91f508ce0074236930d25260abc262843315ed4a4e011801d08b2025257bd03715ee03aa93ac4ab0052007401180270ab6540a938c3eb18f14586369830b061e1b448b0526788ce007405683830155494663c8ff6a49f246449883611229048e3218122a4930ff48104b639fc2045c7908b631e61490e23a846704862fb2903c1e902520242901c3fb07fa2cf469451ddad1a47728fac3fb201943ce088832921e61b1a8e4c0eb047a08ec75451b988d6590a8dbc02702aa0de40ad4d69a30635a442240b58926017c0c180b523434b248c5519d82d25c128bcc03521ad458e8a7859ea2af589c654514f894244be68090d50c5543be27493ed2305435e21d95d689bb005c00c850509ba11bc21550d3886e3d92862cfcd04b63c52847cff704663f82845d74d1dfd421618385a32209417e10e92a2a0b741440fe81fb23be45e2828c04708ae4bba5a6c33916993bc60738d2c9ce70ccc159876c8d470ca407186a29aa3058c7384cdb84563dba5a3c16719b5206e1d983b1018d1f7e2668b470fbe13ba16bc6a9036a0b5c40d8d508eeb1dd45a84dcfa512154a6cfc77721f135be19982ad07c90f561cf83d49abb57042fc4d51850654b269cc6b516a134b618d952a9a2b043ca564d0d8da6078c1894d018c56078c3184cdb82c605a47394cbf8482530a644c481082115b62b685a3080200aa638c491191a5044304860718df02e4635d4ff0aa531a61cf81cd063e4b42108c45308f64fda002c23704b6499c2d880050002084482d94b6989f01049b54c4d84b63f22625c21729860da25fac04723890da61b48bf51d99232e36a88ca969b075c5a64c4980765232623c4912e31311662a8c570eb23092621c4510b32534a620d16329e130f6a4690fb181930e63e085ab0fa200348444c198b4a43340f284ca982f1b543698428982b08bc9d44c138cae4ec2605c2fd05f2063a604c32f2ea517ce19c833b0a6d179e2f385f308f1301eb2d8104980b069c149908c97df11d4233824717db2f842fe4beb8b6208942ee431d863a1a8a5f4c71b0e4246025f0c71f0e4e)))) (q (q (ReplayFast.packedGroup 6 0x445c295895b0bb23fcc1c9831f12fa255c4e68991127e1b2c0e983170376043c1d0495b93b6260c4ad89fb133225141cf86cb03a60b0c18b89c1a236043c83842d792ba26ec10b81d113165dbc1b185270786042c29588c90a3e27042ec8ff307260b5c18fc40521a2279216bc36312c625f44c8831f05ad27064ad8195128925760e8827d0eb625742958195128d26fe29389ce93770744293891b0a3e042c488891d080a24942f78fe8936f0de446e497187821d0a15ac9fd080a277a0e8cda504f9042e13e83fb056a27844b8900902161c3c508410b84fa25c46978c790e9e042c0cb894a8217042c13e89e112e20744295897793f226da4b8c10b0d6231e40ae82b508ea119c236872f230e1ca2395c6b11a562caa37dc9f50eb627ca1bbc6bd1655042e0138c7902ba11cc0ac8c7902ba074415a827d003a009c8688bed12e21d6437d83772706042c3958977141125c613e81d121a22fb463c815d056a0fec00e8027137a26ec4e0874b137e1bec1bb9383131e042c4d880e90e5e442c1bd89b9204e25c2506c039188d1d6650687590ea628424bcc6d10dea0a5c8c0472b84fa0fec1ff87531ee631e44bc872b13c331e40ae89a388e6009c868815892f30ad41fd8f5d0e5e31e40ae847308ce00740138159068a0dec0588e7504564ebc4bc472b93ca03a44d143778d7a1bec1bb872a92ef278415a872f18f205741fd801d004e1ca488586bd13fe267408580e920360dec4bb902783763cd280dc15d08e6009c0ac4d2f83a2246263ccc79056a09f41fd870f201131e64838931056a1cbc1c783fb1a5e0ad4397838f18f11636360858c9fd310041fd86b30b193efe35886f50e510e061c0909c9d4b11d4236826f876209ba736c17302ea0fa4a8983af2a81368e15883ea9a83007401381030a42042a0e8c1d11a820e0c239802706de05626a0c1d124ce0ad41fd8d2f9222313689a900897c3119c2369689170b149c26241d187f607441f58467003a0ac405682b517c224421f3c40107fa34ba0e8c2b508ea119c20083fb003a008c23683fd1a82074488b83e7055a031431780ad17c226244b741d184fa0ad41fd892b1a82119c00e802307fa40247fd8fe70c72402c5c2903f1e223134a2e849704aa0a8c04880ad1c6a16c41148eb3005e07426a0c2b507f63e2c4954c4d88ea100423683fd170a4d243174be19fd208ac752462192da280490689a086eb0fec1f742b59a820fec6bf8d831b460ad413e86210caa0fac5f0837512c118866d182b507d639b413e83fb2006192c6d18c4d076235046bf8d83056a2f84498892b0c4224cc3a5892f066e0fb2626c2b507f6008c23680c5189a244a6a0cfbf1cda0fec8058d411e22097c4894d41804635047dfcda3056a0ec413c82fb07d93dce35d84fa9d9710041fe861f2091368e6d189189cdb0ad41fd8fc89c9b073c87849f993ea1d3c4fc4a0f877e18843a2437588ea119c20083fb06ea17da194c3292b8d2836507874f141938ee862826304ba3be26fbc3cf07a63efa6d2c759125d368e15a83fb1f920f4c13e4d4188da0312626cc4d1e2134be30e859e9a5310041fe89fb222e25a25c2c475080211b41fe908496571b4437a918095ef11d42368e730666076431a4a0b88b614a4048498b88020fec1bac6b30b150ad615a837515ee0fec7f3866307f600749868eb307f60ff4113898b017e2e1422d8b3d12e5262e1fd898912220a9448949878a5a024215ac47508ce2bdc1ba82b50bf609141fd83f11fce402c0758eb30072205215ac27d06ea0ad420083fb0b1617d43598a0b1b4a34bc4c38989a016098c7884987930e26243ab898a86eb2bdc13e847507f611b41fe86572846368c6bf8375225e34a45958a0b0cfe52ba1bac3fb15ee3f9c23a865708ce17ec2fb824501d61c247598375213635026d2c47508ce17f41518a0a965711d4233840107f62cac8c04da388da11d432b942308ce10041fd83fd1a56368c17d86e30b4646043158b2b8dea2caa6d1c47508ce432c88086b30bed34ae17b8685220134a637a90f495ef0fec6c1824308ce0fec00e8af70c6e198c0568da31a5634a26d1c467003a02b41fd83fd23ae03ac11189109a8f088c6234d2b87f6400c0758eb32eba088c6954af787f635fc9214a0b95ee282c5048759137534be011846d054603124b0c96112552fb65f687550eba283a5f6c9c10ea226f257bcaf7137e1d5c4de4af78eba1d6c5064961925e1d5c49848599a8e15121bac473004e057495d427d87f640344b08ed117da0a5c42c827d1fc20ff4b6b8d2f06ea11d42338e531b9a40dc57b8be10bfe15c482f4bed84fa34bc1ba847508ce37246e6903717da2bda13ec27d1b46492213ecd2f04fa198c81b427d84fa0ff442c96d708ce420c031427d87fa2164b6b8d2f06ea11d4233840107f6008c236845b206e018c33185fd099635e45a9892b04fa412471d4d2f90b20ff4697927523ea5b5c07a4d8b83064afa697c9611a5e3b426c4c5cb2aa134be7f0823706ea244242cd24923ea21646978023003a119c1fd846d08b255d42618093223a0fbc2908f792c6a4d3a697c85908b23f846978fe124ea216400e80231a0e3cb4a6291ef012602546e68dc91699341e10e803b1a0d34be93a885907f600746c48d8b1bee49a46974d0784b64aaa66ac4970009) (q (ReplayFast.packedGroup 6 0x540c3b7895312320e8c08e808f12060fec1fe845b00f2038c3a481b508ea119c3be85130a3a24bc48f891d0d3a54d40cb90f311ae241c06d80e7225624549df959b2a2a180c2ff866a823b1dbc20083fd222e0a5c39a847507f60074011846d07fa249c48d92030126256408e8b4d0c6a244c30a81d9201504761ff802308da242408e854b123d25661fe86d5123e106c6cb495381c61e0e014801d0046009c3bfc7832a051dbe07189330ed60c6a047c3fb07fa023c22d46d787fe0ff409285088c1b119c23683fd086613140c042a987f60ff44a942a186a24e320dac1b51262038c15482a107c7254490142a1836a24c407182a912a202fc0da83fd0802445c49880e3055224ac23a846707f600741f182a1122202b42fe85d720123b34a36806287c7249c495847507f6007423683fd122618bc306900b205634c40318ecf261a0fbc81a85d312490aa623383fb003a008c23683fd0cc2199415482af018a24440568c4d07de5c5c49280632d8906d649880e3036a24bc15192030cca2f82151c01d00460a8a0dac931036a038c48682810dae1a741f1878f0f0e15644ac920300f243c21f1c90d050210041fe865b0cca167c901892700f239320dac0e307c606d449743e3803a008c3bf8be124060a8e4c38094836b038c1f183e10e922434140869d2a72235c89581b505620a8c4958913039a44fc878893300f21dbcb449202836b243448880eb036a06dc48a93531249256620083fd039a073c489904b124d255e1b083511319254e22d89518ab25a224a5c0312181251601a94689287090ca86449587ea12524a0c4a32ebd16260358588927f02fc716436388fa5c821acc36306b10a3e3aa828e927300ec205479f894a310a3bac38f1b3d1db625093ac8eb30124ab947078ef65c3237dc3b5185d1be635887748dcf11545fa4075894a01d235ac3b52c751a9613f8d4881c71c240714621890a1be230ec78d29d915d63f992b48a5b16ac2ba44d588d61352291c64123690f9e1f9937285af115c971428f8c6e30d20f3d63721550766698902a81b311dc06c41c982d2359207ec93101c70c6c0718529051e24cc0e880fd01c639cc25f83fb003a008c1fe90da81c7038c07ec27d0a462582071c1d101c60ccc07e40e38a460744162890d12360f9c1da86d1052e042c014802301c60cd428b81d90eda079c1408313023224bc34e852105ae14b43eb81c88a5b43c421b891f1212227448e40e387ce24bc34e83270a5a073430e876d07d60cac48193d10dba0a0c46c8817069624544888d2d0706038c483461d85024f44481452d8d3a14b414082ab127226140e793d08a5b0c9c34e876d07d60cac1a5852d12f624e436e90ed11b225bc40b83831a5a038c4a8452d8eda0bec1da97408a47042c18d851f0743262c293831f924a246c202891c863700a400e8023004e540a16bc1cd039e2612162c28f12650b0e389870f1fe507460e88918856b074c489428f851e24c413e874b125d0a3e39a827d058a0a3c161851f063e0b5c15a89a102160ff428a85270a5627b44e9894b080a0c6c50095c121b225b41d08a0685af147c16582d6856b09f43a6828f0586147c18f810b07fa266c28a85270a5627ac4e78947056a0c6cae090d912d628141d0c07d08362cea18fc9e30e9a277a161c9f50e9a27ca147c2c3051e149c4fa428f93160b0c14789d28587262c14b82c50e6a0b0c4f7851f05ae14ac4c589990a4e147c00e80270212147c4ed894501ce272c1fe851513d20c7c694841b1ec90c7e00e802303d2025c86742c384fa262c162833708ea119c1fd801d004e0b0c29685270a46250c28c88c913b2279c4cb810901ce1cdc2a5974f0e1e46547bb895912a617fc32b8ad885870b14161831f1a72276218fc297058a1cd428f82d70a56147c4c9801d004603ac0dd81b912ea2594158809304050b0e37582c50d92042c20282c313910b5e367847508e60074013852b0d6e460438383af06da4f0c08282e68587042c20286a50a56232428a893f1322271416184cd05ae19ec2b980ea85af0c6c08584050f3e54dc77889730696368a162c73503a2042c13e89770a3e26c44c58527137210144d741d1821609f41e181d10e6a1d3c4bb87590a4e147c4c589d313c6101450041d183a224c2147c8c91402042c20289e30d6a1b9c31041d184fa074414782c513f21bec79d867f0dce0e82162c28f03a2042c28f898b058a149c5078316858b262c13e875b02160ad44df428f83a2042c16b828f0a3e0c7c162852713160c5a162c27d0eb6042c28a90d11d5625c4374852b0a4e262c3018941139e258c4e189cb138a269c30e86a7099a0b148bd89cc92830ad430e8941080a260c4b489fb128a27a44ab89aa928325fc4b289dd1282275c4d48957850e1b2c03e811112ad0c7e08595c10a4e0c5c4b8867f0dcd0c5e4ea8a03080a2792147c27d021610041fe89f913020a3c1cf89e70d9a0e84ae088c90dce445c4f789970d6a27c4161831713b2074c20289c90a5a250c088948685af074416b898112b20c7c1d0c3a1131627ba4abc2c518d10e864b388c9241a265a18fc39f021610041fe95c111921b9c88b89ef132e1ad44f882c3062e276436581d3080a272429689c112850b5e0e883c3021610041fe895d0a4e26ec10b836313165dbc28f82d71192) (ReplayFast.packedGroup 6 0x24cc15181b50b22009c18d80890ec61ddc3a483a30552023c0dd86f112562454968854a85530a8c3a482a9122a23c401383a305460c8c0da8591063602243b187770e9224ac96889170e72509c87b867311ae0d7445289110b2a18cc15a42a9804e0e8c1518749122a0c8c1a690f685470c6c0448773125d06d618d80890ec61ddc0da892685231bd4358924c851b163449241bb8112245c49586330516244a07ec38f21f1023e4888291125500a635e8914804f007448c402392f224ca00ec923003a02241fd83ff011e1aec27d95271a810076044801d004611b40138387005203f4491870703764bbc14693c328ba0fa4084833301221474aba9202805302241c3802907d50a361c38473075e0eccaa0408f811e24720ddc0890ef60e1c38392ef02f506d620083fd0376167a047c089011e0ed407e93ae811f03f413e80891266023c49587510369023e044840107f6023c35c9758811f137c07e89230216023c0f483fb003a008c1fe831f097e282a0e8c3a1021506d637c892e81fb0224014c029003a008c01381d0811f137c0448029003a008c013890d01fa1ad4499808f125606d40e8c77b2a0506d6044827d0ea2441c497408f81120acc3bc808f02160c7c49184bf0cd903f6486808908020ff407e91170ef22bda07ec1bb1d4a0224071c765275d023e2f686688113023c044801d0046024404a85291245022607e808900520074011802701c61df4a8140e3926200a400e8023004e0a8c48c80e3120e540c29f8197123a148448140e3811e243407180891262074448982a312321d24497869d064e1b1c46b912b036a008c23689230ed624cc37583a30e72180c1468351122e0524061827a851b248c3b5893303a2244c76589270e921a7419386c711ae44ac37583a30e7218440ae828d12222364447863707f60fc438c92eb115a219444190752966150c2b896bb09be24541c48ff1097e0c7c7f342a38f0602220e8c029003a008c01382870efe246208ed6091c9d038e04481b51262038c901865f07f60fbc4928fdd2d1a3f22044c11d240602240e8808f003a008c04a8091054618d208ec08912a20742044c11d01120db4013847306fe0562044c11d065606d41f583e506120224154425380764ba208ec11d04a603aa08ec93101c60b141ba808f023a007401183e301220cd40da839307ca0ec4bb343938706175a1bac08f003a008c1f1809108ce02ac09f8d67120d0b162b881b508ce0fec00e83fd0bae085c1ba80ab07263f24162895122321e5a1c9c1b51d390dd61c985d7036a0fec352857102ba0e0c0e8891b06ea2fbc74e8217011e06d41fd8fc9003a008c01d80a50f72210c49c8433012a18322ebc47508ce17f41ba42c593460b121c9c1b50726175c15446358a521e3a2ebc1b51f820ff4927917d060e3a947ef90d522fa0ed448442a9811e119c00e802308da024415484c524050e4e1f581d084a7023c4868915037224920ddc475003a008c236802707fa34042b6862a823b243449582931231023e0dd811d0b9224c404781b50726094c2eb4393837604742e481b508ce007412580ac8377251c31a81bb072604742e4879c8c6b023c498811d0b9206d44ab85d79256175c488458d88020fec2c641bb865a256208ec08f08ea119c0dd85f70d460474150c32d26a50476233808f08ea06ec49880e3128e17dc4c587870d4623744a987690d4606d47e08931011e11d423381bb0bee262c08e8947123e0a840718787077e17f410b857112361d240eb840107f600741ff802325b2464c45486d70e761a6410193fd0d7e01e421986a90c6a03ac6028fe6923f0b2c166808b12a63fc2351c2a1011e24c4071894708ea119c0dd85f713161e1c1df85fd12361d240eb81b500460d2c96c91930dae1cec48f893d072a0b34454892f122a240c3518906927b10041ff82cb268d247e4db8201071204741a580e30e9210041ff82f706721a6410186bf00f218d448b889f873a227a31ac93d131e26f44d98635136106ee4a38467003a247c4ac832d0f3a02b40dd839a8f3b06d44ab824d02ee0e520ddc15d011e24c44a3895906760cb43b481b512320fec1fe892b12221e7448a829103763f4c7e58e9f19ce3f624acc2a103ae06d4100495788ce00741bc80ab0499247e0da824b123d254e4ab89a4923f119c00e80ad123e24424a3c2a103ae06d4954491f9fe63a34a198ba68f3b2464497879d1229246e36786d10f0d2426968892a9153075c23a802308da4b648c9942316991da649880e3011e25423b3ce372af6381a354ca0913d6251c4cd863513bd169e08b90048a97599ca1342a1811e11b423a82a10c62169c4988933122624ac493874d227e23dc45488db2a7624944c5892f284e245436081f68543023c2a583b503a20c6c3b38931054224622a5c08f1262038c35487690a951dbe12e82631df9152e489892b125e1dbc23a840108da0ff42a5476f8d3a038c3a483fb0e8e169c49386d911ae2294a9d82c11249169e20083fd0b4d1aa649880e3011e00a400e8023004e246415087672a050a86489892b05160e7c23a840108da0ff449782a10a97445c31742a186461a74071874907760a8448b408f9262038c04785590a9518d607390f28a97119c047846d098611640da8202823b1aa434e899c811f00a400e8023004e))) (q (q (ReplayFast.packedGroup 6 0x572443391751082102c2b88c510e1212149c5917e88cf03ac0208435091618dc9ed84df26da14dcb6685d71dc50e2e02194fc81d3048c21a8403095603a474e80eb1bc2080c22d838a81d303a4075936d2b9238147a494a510d103a623390950c0610d4075860d1c463f046aa95c900b205a4433886901d245d442087ad08161024041857909c21c32306c0eb212a121421a95c910ce21a48ba88410f5a102c840857102ae38b46f881690d6a151438487132852394a2f6c75923460cbca9241238246119e02080ea8247048c07584352b92219c42084090bda183474e812301d610d4ae488671082102423385ec8c1b4db4306872b1e91183621a95c910ce2104306472b88da57222f6cecf26da17b47bb4157886a5b32091c48b02ae00d4020803f1c1a38646fc8dd50c86048c84a886d1c1e068640993b682af10d42e495c910ce2194434884110961eb4205840909ce055c0d0873b1c46137cae4886f0fda190c6f29681212a38bc0b483cb0e56068a39dc4352b92219c420840909be21a43d6936d118e42040948e9d0eb23d220d0c1a11c1a190c70c41a1886a01644639581010604cc2ae81cf0342190c3fe4157ab92219c401936d01d61cec0ab8e0929e637ea0abd5c910ce200c0ab8dd729e637920abd5c910de1fb4436881310ce200c9b68e23212a53cc6508c9d1c5e05a41e594a1234e52ec0d181f103d6055c08787dd02691cee21a95c910ce2104204840b10d21eb49b68d711a4e42043b4873b268a3d323b4d5c910ce4d14750473bab92219443487ad21021384273886722ea42547e081692c3e357c386d17b0e1a1512395c1290eb11be632b86f8868f0d1c85f4723844e028a383c7bf07ea16c443146f984861c7c9d846f7a47655442e594b28deb29143d28a328dd7115c09f8ed722bd1ba63de88b520e51b7624585e781d600e461e401d803a179a36bc01d0e45048600e812083ab00740ea46b5803a424a355c01d0ded11e600e847880570074015441789be105a354c86529651a96b5587d32bcd1a8e3e98b5c8d3f10d4b274673844247ca31ad4bd0f1510062d882210801101e9f68406823311a408c4633848205dc8cc4625916a21b4a594611a5ce03c2306c4090bdb137c2ebc13f0eb1167e10d859590ce219440187c120fa002c844458d97161f0a2b0c43309be518a2a5d437111514de00e926d090a424c23ac14b22fd11ce45c932088db219c233c80329e51006af78cb687ff221c3ea800287fb16448f243fbaac20456019805907ea21941638865022a212c365958087e31b4cb5643e5909a1ecc42843ab822a55821b6c03310ce219443488410f5a102c2048083036646120e9c22106d904560198059091610e41fa886710ca21a43e0884b0f5a419c99a95810842020c0e983ab022a07d441388ab0ac216521f1c221196d0ece00e805908722194434951107661eb423786250dea020c0f482b70eca52ba071c3b501c50ece02c87c110965114b149580875f4ed4433848b2c010e860d382250b6242b4b0143938682410a1c6c6490b625362159c43904120aca1c5c1f314b50dfe00e8481248a304c25490930dee4c1a1bbc17123a90dd6322870f22ce12d21b6c263118a47ca195c539063e14da053c25d03e6086405342c9803a0354026802a858f0b1c1648790864f1b0c19682e886470e2ca9241db83b643520cac38b26a5064e90c91f0832306440ca819315d90c7e35f91a485cb55aca6a93bb0dce411c288969c82330354024904302aa49840c78c0b02324a9c172810281e7336c73c40ef8e9e1d4c572400381e6000c077431ba6f25c9a18bc4fd2ad50b666058a85031d07968ec95e683bf00740ef81e500550b1618380750e8d0ad600e91bb2cfe1d0a159c43920fd0aa66f0816d1c090a8e23d8453244d0a3624f847b088e10acaf9842884fb1134a2f41f7ad323f220e8c02f0377059c6c541b580724afa085c18318e103a624595c926d2108a072c05f299d023eab08089ac3e2192014c333220635ba011c2f70602008a013c28b07a9008e13f828107d90076047831b0052008c48e801d052e022435d8b2b004e023c535827c8053147c0e8402389be023c0858029063603942958023063d0396014831b01ca1454074802309be009c047810b04fa249418b84050ea62742074c08f01120ffc1fe86f5221d008e013808f04fa28c400e80890d72008a072c02909be023c18d81d10a6900a6013831b0a4e14a4014832106462522014c0890052039435c892481cb009c00e808f04fa022420083fb01ca1d4cbac89fe81cb007414b8089165607dc50140298d56009c00e831b011200a407280e901ce24d44a487750dba24dc46c88172081039601480db011206d44ce89490d7a03944aa838d05d506d6013808f04fa1d4c0dd808f04fa009c3a981b48377007414b808912760ddc4a641b5811e02240728933120e245437a8b488053007414b8089036a24bc0dd8029165506ee047827d004e1d4c49941b5925e1aac013808f04fa1b7446c8817079e0b6200ec08f04fa00740448919125606d43ae872b125d06d6047827d003a246449587551265023e18d808908ea10041ff846d0e921ddc3b18027036a164431582a30646023c16586bd125624cc96883a31b8a2fa434c86e90e7223dc46d869f0519023e18d80890ec6) (ReplayFast.packedGroup 6 0xebc255878308322bbc2198285167a4b54154925e850b385c141d26f29e10456428809b8756180c21c809b2ac200bc21c805f09160fd4433886510d204543db87c1058e1eb469288e4813700bc21c805f0916026cab0886522661f0414280b6813700bc21c848b2992026c41888650506505a1d5c4390c061e0c1fd8e83195e32c41d543fb81d610e4aa143af87f60ebc71183fb075e20bc428c7831bc10ebe0ae848b08720ebc898904487f717243c1841907f602344178e0d02ce08f4426c24d145d20be2458004875f1e0c1d78e9c87f7180c21c83fa8f931f2412d95f6904f22bca5948179ef64fe470443fb87f603aa3b4c5c90ed11ff670c8221127d1f7649f8dec8fa7597c07547b39bf202fc76c47a5a45e55823cec0eb2a863c423cbc83f15951e3e118822d1fe51e2e0bc940c8f0702743bfc419011906860d0886c8ef70954474477989be4d7a36dc0352bad1ade10d8ff28c4302fc74e458d822e3ca21e2c1eb1fc20f3c7e042b3818235ba130c22105aa04bc63a41cf86d6402a046c08d0b1a09820abc13f01aa05d48af408d811a055c13080eb1cce073c6f080bf0d6e3a720e7ce67198e0fd4255843900b22ed4159803310ce21944348e9d118e200c42587ad095e04cc09695810106073c1e24261811a3b340abc1570b1a0982268c5b104521cea130c4d102ae098407586b7044a16c43108eff2bb63c2422b873a89a3055c13080eb09a21b6c7888aa51f9218cc3668fe68db702fc35b8fc88d471a8c25a415784c21b6c0ab805f068656543e18433242a14cc8ba84df1eea1dce0b1854282af1b6c0ab90088db70984245808b0db603ac6df8f29017e3f743b9932d28951dceb4f815d017e3f740328043096a21b443788130fda1dcc3bac1771fe51dce1e594a1240e068a36dc26109563ca41aa90088c4342acb4f80bf2b65098613086211c9e16362d8858c84c303ac1308e4f09a238d42d895b91c5a1adcaed8e228d6f122c1fa86db18191346b4686b684c3122c1fa84ab087201645da82b30066219c432886910de231c42587ad0fda04bc099812d2b02108404186cb03da09849a286cb10060f1616383a084c30fd47948fdd1b723dd4257903515fe23ac7f981a702fa05a400a819f09a20f14130476988065a341f7845b15611cee38b804b090651c420984df0ae2472ca04472b82ee42ca366c34325f6527a2c6c48b07ea4d541a1441f84762cca1f8c27107e10ece38b8400836f1b2c366841e81d316ec410408d81d206dc9fc80bf1cce017c0468eb3008e120422b92371912359caf8408d8956100c21a808c836f03a40db8de1087201645da8865109656042c883b31d9e57a4aca8e6687672ed443287c1095612bc98b8e66836f1214122848b07ea06dc32b8467248a15c407586b7076638d46f8914502ba16341a143b3890a0914922857101d61adc32b93b10e122ed41d98867228a45d49c546b7886a572402095b08767121432b82452762119c2de843900b22ed443487ad256e1cac01983b3177a3b7a0dbc245095603ac0db86b70e76394471a8df100be576c0e98e2c8e7712ac12286b70872016401988c7025e56545de8ee28d6f12bc855900a836f022c2558403086a4db4ae4804108b6219c432886910821eb4205840909be06dc5de8e04836f15c44258485048a122c1fa8059118e020c2108129036e06e40d984fd17521e4429a86b701961b3c464866127391cae5de8f3488cf1214122936686cf137c3ac413d826e0c4c09e964883d70f2c8df40e98916022c074846701d607ac74e8eb3056612046f0804708ae48dc6448d6709be0d9c9ee8e6686cf332425482d683d712140f58367048e33f21b3c48501d60d9c22b9215246e47c426f85710c1a1c6c3958f891dfd1cae38d848b27ba150c7848ee31116221c116803d05aa1fdc3ea971e8e37058c0b48f528c1b010c03293fd27a90d9e7e48fe702d214dc05a8f1083d703ac306804b2aee03ac30681eb21660d9c7118eff0c4310e402c959486cf05741598e2d016a37c20f5c0eb0c1a12142de848b011612a435a81eb0ca6508c1b384330962219c8ba8621225e1bfc98343678b7a508ca3888bd09ea13c42c0921b225d07ae38681eb1c463d24019836683d7122c1fa82b31926325c7168e531c0a069c32581eb09691c3627b92048c1b3f241598e3488db05a4b03854486cf04bc46341eb85aa08b41e5803d02c6219c43791750fe220bc41087ed0a8615140e281bd06ce52ec0d184e3174607c40f58d1488cf03a4245846d08ce3b3c74e8eb30c86011c2408457246e12d46448d6710ce137c981446781d6121402184671fbe3f2422b91f129a2183477f805f03a655dc7e0460da42a115c0328fb50a421444561446781d6119c24280eb0116402c6e28457242a48dc8f884df09e249042b893051eee058c242848b0432069c8cd84b50c6e192c81c871b0bfa091c7fa87ef26161fd2236c0eb08da37841598e9c88db03ac2368e231f9200cc4638129025e3d2427b875888db03ac1598e5108cf11b492b436b8c86029a091c22d05aa1c4c1b540e9886a048c07480eb0082119c9b695c91cf6219c022813f22ea210420584090ae2137c30680d5020a05740ba854504925732306c4df22ea39ec02286531da20354082815d02ea5c14754446781d601042de843508ce)) (q (ReplayFast.packedGroup 6 0x216c72345a7914a169c418859d049211f42de8655106217dc2ce84a92846479c1018725070a0e3c0758e9d1bc23b440f98d6707a62c32418c4a90b7a195423e86b5083220bc32a84190b7a22a48a7481d91b637822d3d3931d6639ec8f68de081f303e42d3881d011a399ca5c8f22903b023435b87e39d9a52e481446b796a602342338ec48b4f03e404685a70d6e1f8c16d8f248fc70b6c40e46b7842e20dc10b90ab011a10643f182db1d35169e07c8217011a169c4188f011cd23c94024977b02f21ada418c0f9042e58cc07c85a71136397a40ece65212a20722d3c217011a20c42d38ecd00924152418c2172c6620c242dd6991fad214610d8fc69063085c20c88c71062167402c857110b6214446dd6991d39216e42d8e96918f023474582191d3522960468ec481f3085c04680f9114a231c46d90ab1cd1236e92d8e66918f01dc85580bf04e20dfc763865d23a256da1bfd5e90da60dfa452c21701f222947948217083216f432b8e67090a491460986b9115612848a79091105e1d8c462c77f21b922ae0468f22914b02344528ecd207e005c82a9028914b02fc046841916a62cf42338eb1289a377a07cc0f9114a085c45590ab1cbd22ae10b90ab1135229610b90ab06d2085c45290ab09021ad42de84a9011a106474d86550b3a453c41788a9854646ea452c217011a106485587e38b7a120425482170fc619542ce93b1229e20bc10c821b1a863a1244dc2191cb920de85583688fc7086474540f9811a1f8c07c8f29011a3c8c41b8efe911f10dc7884837842e16742b8969900b220dc428c4370f1d20de10c8eec8f1f00d49a1840a81f3016410b883701f23b3423f80ad015e00b44288fdd2d321e3cb224851886e40223c7c0830f5621045658f9f02ee1e3a07cc4a9042e106432a847d0b3a16f49d8882f0d72162c2b2862f04e6214405680f9002e4b62428ce9d00b25a64428803110b610dc9a18aca90b75ddc7434851843239ba41bc07900b2023420c8b3d1fae5a6441b803101061eac4208acb04323e6a41bc2191e711f8e3f18f23042e399ca618de9043237aa3f1c217083212a43f1883108fe530c0568017018603e470b82191c4920c61b482171062375410c8dd6906312a407c91ee8fc7085c3f18ec5106239241aa90049063085c2428cfd0432384a417c30721aa4412412c7d91ed9207640e8efc81f3195423e859d0b7a4d7489780f92761207610d8ff08fc73f647108e9b0f07121467e477f8caa11f42ce85bd225e350c9d8477b84561c8e05196b30f691c667e481171dfd1c1e27884108def1edc39146f3843a33ca20ec5b708391b7605f975d086a3c42354c16d10391a7e69e80c48cf708cc5174605a9760f2c09ac17d0ef60a52087c67b0f461f8c473871907a659c40cf810f026915ee0be877b053515b63228ed083bf077c2b64563a60a103a245c48123110d0e6f280bf1cd5033e0678824841f386405f8ef48137194ca3d408d88320234075809b041e088ca23420f886a566204dc0eb0446026c2b1803901421ed43e08343013600e405087b710ce122c25884332ada18dc64081670f76425c3de87f70f6a1e4c2a295510dee137c38485a9041e15ec7278e2d090254222bdc0bf008e3224794420f8af6083c727457b817e011c2bd420f89024b542fb820f1c0915ee0b883770a863ca426f8c888ac700e49c28c810f6a38d43e080bf06863c42269c71724650d6e796863f1e55083e2b88cb682d70b540b5800281371e0c107809b1d390a161fa828481370d6c04d420f8832023434f809b8f06083c04d8e9c875f504468f409b841e026c7ef80eb041e0ebc71182230ac510e638491750a810ebe1d780ea883b4bac35443af80720ebc023820f08ae51bc9c281671fba1eec64490971af50ebe1078fc8850b1f444258604841f1dfc07594f10f7a1e6ca79809b20161dfc07594f10f7a1e6ca79877f01d6026c5b78e51050a40d4240804708ae48dc64492a51eed03863db8803169503360b38a9081371dfc0708fc901d653c43db88670916026c7888b6f0f76425c14184b1086608bcab68637075e40240b387eb0f7a1fdc71a8065007236046be87830f26151426f8709034e03347ad8045027e0fec82981bd0ae20b4c2fc810702ea0922066d4f10f6a55442dc87bb212e059c2a286ed0f261a9c3f587bd0f361fdc3df87b9045e134c030820f112a0a2cb3580cc841f069c01c820f243a1bcc2dc923b0a861a9c271883710b623b444d87190af632da1d7cc850c9255b2070c77f013603846ab8d5b1dfe12a41d78fdd05ae122c711843927110ebe075803927561ed43db886702ce1bda070c0eb0f0653c43dd90970dba03840238457075e107464492d509be359c2a1441d88ae011c0458dbf29f90fee0f4829329ba025a1d7cf292cd23222070c6dd01d62dbc3c18df11c9e0ebc21980e0875f597407540e1a5aa0aa470285bd09521204a7887b710ce1ed443087bd0fee08bc01c848b07ea1064a0a94b32ac2137c31b840f0ae244bc39a854d034e10740e280e124b90a16245870729e10a0e32584b481371dfc04d82831f9203ac0238457050a3f7496a8c89254a3d22142c28527563d243dd8157212e0ddc7e043ab82e25c12142c48b006e05b48a694b5247636243da42838efe045614180ea8137026c71181150136) (ReplayFast.packedGroup 6 0x60c66b43e5813640541f2809b0d523c6c0758fd104b6223c6728ebc911f53c43da87c1030650ba354c09b1e36026c1f28fd11fda096c0c194bb259250ba1f2c09b202a026c78d86a901d6090c1408b3127f2195c04d8d971d7a22940d382230072059c9c28ffb0f7a1eec3fb909707ca3d94022813f1156035444748ab8ae25aba1f2c4e907ca4aba452c4810916193437c93048d5303ac04d93f904263fb475e816501461eec84b87bd0fee00e40d38491274610cc3548ffb29323d94022813f01aa2ca4447c039153a071426f91a88d53011c64484df0d5120de41b8f8504363e4241bc22104323f02419c16327b9084e1098e89044e3e42109c223042520668c191bd293108ce11997068fc7526473d47c9a33652ca3cbd4151ec91e3e04d8ebc8ebf0864a7346a982e208e4a3b468f889648c4851807520f11936023845709e23222306c67d0ebd15ee160882f0e8644ba2bac1d50401048e0b783cd0e2615149f4812287cb573c2a441df807200dc79c41d197161f9a087d26f294d03e60f994b720c2077c3e2409b81f2026c087805f092e02342ba81d11c25043e1f292d7021d0f9607c83e5013515d60b380391b15026e04d810f011a3f5c92d8ec4821f043c07c808d2006101e01d805f092e06ea087c10f011a2ef4762410f821e03e41f2c05f011a519c7b6410f821e195c07c85bd011a10641f28b3d20063db476284e90c1a091458e82f3256215c4384815d080d10967ac90871c650f9604693f91d89043e04d808d1fad03e604d85bd0b9202341fa80f9021e12044158fd71e46195c1bf80bf03e203ac1218e47248e17dc01c80590d523db4384809f034e1ed43dc87bb0f5a425c2a384df230a10cc20741f18cae12a42de9423022712042d3410f8b9203e404d808d08323f5c7919003017e57a4723845b167a16440898ff102e24f643da884b021d044e0468f231fae57a405f8e4700b216441388dab1b4e180c1fa824301d60f940d3822302ce4ffca47842511f62e7c92e87bd08be07b40fa81130f3642b204dc1f1013615d4046849700be012cabb857a8aeb026c08a88a483e3026c04681f1114a341c80141f18136017c24b82810b7a02340f885750af73fc4a5b87c70fd6060ca5d4575811a400c242805f0832091cabb85fb008615c47238b3d10621e3a0f8c09b011a106407581f11c8e2cf4aa141f1811a194c81686370136017c24b80432aee3fc41168135879a1f24a5b409b8d1e172407c8281011a0fd404d8433026a4b547918f6d01d607c401b914d1c8e20c43dc80590f5a077e2ba81c6826b026c219868f0b9203e42de8603011a106459e8f232006019401d80eb043a53c43de87bb10261fdc3f59097026a56ac7b690c3008a077c0f482550c0a0a5485383d10c9a069c9b588c307f720640de413582ce04d40228f6d09d251da09ac16700ca15ec1e9819f07f604d204dc68f0b9203e40468f23013607c47238059250203aa0f8c7970915026e2e480f9011a180c801803b0136391c93b927c821f124ca47409b811a172407c900324e63c8c34780eb043a53c489487b909be139c2708843127203ac2b9857129e21eec3f587bd1066204c046821d00760274140809b1fe209240b885f90e120f2ca2d8604813753c43dd87eb0f7a1e6c409808d1eda04fc02280790b920d2c087902d01360354603410f9b56369c0b383d3033e05f44748255052a48740f885bb021e48ea3cbc4810b7a12a435a958b28464c220efc4a90c5e03540ef468f8b9203e40468f23011a194c816863701d608bca7887bd0f76204c3f5857b82ce0f4c2bd819e89f71a3c33f84fa8eff1aec91a909509f50c8e19185f68edb0354015460daa221e5a23ad5a70c5d03e623a8f2901f2195c30684850b7a09142fd93b10d7211d420c88ab0942453c41786b7118903e6306847501f222acb68804b090a16f425084790832506c32a9423090a169caad40f981f211d430688ab0caa16f477f8f11272637c444780350fb23b8c84a80eb2d3242045df87ab0ae22104628840909be17b2306c4751ccd169e984847888eb023423a87e308ea12a420c860d04e2169c32e84cb23a2031c00b8ecd08fe500c263814b08f2170c2d185592a9d183623a85a71d9a18343b690b321561dfc1c182a3040603ac7ee8e4f206e07cc463477f8eda42ac85982a329f61cbc81b8ff31f8646ba3b6d0091c9e47b47ba46b78ab244f2306c4590c19169e046902888eb11d435b85a68ec75a6c7e045a7977a169a0ffc45b03fd169e45282db114a4e4c23e85bd0caa1dfc3b182490e4a17dc2b88eb31bc210dc2d347638efe106432a847d0b7a16749d88571229e1d8c3b6477f8efe092474e877f0caa11f410185bd106e17dc1c28de11da2236c463c3d314b120de32a85bd0952106441b477f895216f432a8419106e16723b6c76d0866169e7598de100b2236c3c744758d6e03e420c85a708ea4194229877f26ba474432a84850d6a16f42548559106e3144355872d0d02168ca074837a29e0b0441787428eff19542de84a9048e1674417877e88eb20dc24286b508ea02347f880eb1fae391c7b681f3006601640d382d5025e41da44dc89b14cd22a635d86ab0e59226e52a835714ad20de41b885b809655da41bc4850d6a023420c847508b62cf4418928288eb12a423a916e9063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc24086b50196080c41888cf02ce15e60a58a2c837f01ec0df900286db01ec76281bf00f6032c1b68e330cae0a0459884178892105a1b6c07b06d9105e24084a50b7a508c2d392870bee104c20780170d7610b41d2c5990ce10db6111803929b65c3c79141bf80f63b1403d80cb1c8e01ec0df836d04133f5c1048f2286db032c0df820300f620c47eb822f22da1ef43dd88130fd60db47f88fd702ce15e40ba8a2c86db18147eb41bfa9b601ec03184331e46062625296dc830f060c0b28d6480f703ac0df8189030e01ec06580391be20bd625281f5892223920f8cb21270906fe2468187031200e403d84a50b7a4e242198c17087612340b381bf0c6e2a420dfc48d01164e140b393a30f6a48ec21995490e123c4424085a70bed06260c3807b0312032c01c94db091a388ca78822f0f6a0f94899418980f6061c9e08255031210cc24694e51c2222420c4c039034e088c8b6913303121ef20c3c07b094a022c2de818719f60db40df8433087652ac75992870902169c29e9254837f0db403d818701965584433886510de1fc443087ed29b612340198071094a233c9e094e502fa153c27e84310c3e3a7446d820314c641b4a5d8a5f034e08643258527037a0c74532418988be48b20c3c0cb030e0db473381891d6610ec0d98cb1195e033a0c4c053092200cc74e820311b606cc485843325aa03e473d418786da061c759848d28b2219473383f30066014c1638cc7019d061e03d848106da022c0c384331cce014c97c81bf1cf63aa40b786e0830f123403d848106da00cc25285bd0cae508c045809b2ac2219c432886922ea1f0443087ad1cce330c663805303e2507405b8187031207d40f6825505ea169c318887f0bee1cd4384854d113a15021b6c0cb1bc107c624887c110c22dc4a1741bf890212942de86572846090c37c9245260a16042c184f109ba1ab203dc09b01961e3c03d81f106da06fc20181ff9fa2080c0f981fe837f1e3c065807b03e20db404d848d00723fec7e8848103e653c411787bd22661fdc21992d51eca1e5c26f840f0ae2305407381be86ff090ca3e41f186da00e424681f108764e8a0f8c08b0cae026c2de8ffb09020dfc0f885f7042e491c3848f931ec90db604d8e3e80f7026c03d8ebd0136032c71f8f1b04135be4a7841b38412507a03dc0cb01363af40d9807b01360db470f8efb1a96033a1b6d66300c506ce04d81b31fa10d9e02981ba8367026c7fd848d007212041119133014210cc3de87f725aa3d94a0a8f9309be1c242078c130ae2090c1f18fec819f10ec1f9803300a655849bd886710d20db40c3818910821eb4a4b840b283a13840fa81ed03661e82065c0cb0a6e105c1b383a5019602fc06780d527fe1eec84b80450f26137c2289591027e042403a8573865a0802067c4170ae60d9c0678579146a3ce22bcd66d29e115ce06780cb017e3f5a20bc0cf1d890d9e1d280cf019616f4254836720050e9604d80cf20290a0e04d9014819f03ac0658537019d06c62199560830b47a4ab040cf874a01040658417111e0104067807b29e21ef43da87bb0f6e425c433886102ce0fcc03284a90c06123491d87932ac21f4414186ed09ce1384202843329a623cc2c884fd0a9e15340c286c90e7223d40d68894819f019430184510f3e23cc03a84fd091a331c66183f3036222946b38e7b0fc613a440c8883110e1f242bc857310c21f44325854f0a9a16ec0c2873911ea033c44a488f80ca02fc74e848d274628d42198f490f3e01d4478441781960e943c7841729e21edc43387bb212e08bc04d80652b5655843c981a71eca10cc202959d20a5105e04d80bf1fa10e9606580bf095216f41d283671d663f2401c94f1091a1ed49d183e590c247a21d2c0bf0952026c2de808b1fa2365c75e8ffb045e059c24080470b4e105ca3b40cb87ca0e940658f2327f23f5c2528ce51fe205a40c1890c874b223c06583e5094a03ac7918ec500820e92478c1b11149223e06583e5111e329447b9002911f032c1f2888f1d623c3c7cd84a500720e969c289090f690d9e0358481262223c494340cb86ce240c1f283a527f23bfc2de848523d6010c04584a500d63394784816908a21e7ca6988f301963cb4389864b104d032e678853b0a7a1a64075872128520c7c36092f7234600ac77180cb0c2122ae3e088aa921b462c22895490fc922ae12d942e86cf0f941d293f9120633941b384a500d6060c48694530866534caa487e5110652ecad588ab1ea52436486886486cf1244252806b1f82060c0b4845111e6552427e8883251e56ac2a1812906ce3d22488c45111e52436b8983e492131144aa4490387ca0e94481808b11ee3c42483d1692965240e1d2808b07ca23dc9fc8fc9094a33947f3818302d2462c3f287eb2a9221ac219945291f712440c1854e91ef16f424291eb094a23c6ac4844b182e4c22476c4fd11e523161178c46874b23141d283e511da01ac9ff87bb212e1144ad5911d1dc523b61d28e6691cf01acb3c48c5874a223c78843a591ce0f9425283a5094a01ac22894d32a92220cad588ab1cf50e969ff88c50749239e1f2888f094a01ac22888f309fa5b8475948e5a70a4e8c462c7b508665522455c04525ee1db2452c0450ed9223e1f2806b08a223cc24092952a8d18460b4804105aa56ac27486108d53) (q (ReplayFast.packedGroup 6 0x3c8a0a6c50d0861026e9849228803703ac065809b035e38fc065807b0036022c0a681af10b650ec2428247212a16f47118e530c9652cc4339175108238d4702918309d215c49a58540836704bc0298264835f01ec00d885b035e01ec00d943b0196026c59e845b0366080c7e881f30ab62dfa0d9c247090a119c92285710db6578478641af80f6006c42d807b003650ec065855b011605341238203035e07dc5b082191f9106be045814d090a00cc12390950b7a10ec0d781f304322d820d7c1af0c6e2ecc0b18f48835f57942748f48829b121495984a52876091c2de86571826508ca0787270749006e00d814d0136032c71f414d829a006c03d80cb01363fb40d981ff091a00cc24290ab042e06bc2b88f1b00a63f440f9955f296d06be019924726be22f426f84332ac2518c43481af02de1eb4a0e8ee083ff2cf47e895431e3506ce04d801b1fda01ec12280cb24b62cf422d944e829b006c065809b1c7e053404d801b00f6119c41b84a90b7a06cc0f981ff079612a40b4808b090a16f41488433117a365c2d34291811612142de916b0c6e508c2d3877928c507fe03d84850952022c04d85bd1ad6169c9af88bd09be10cca318163248e3d420d9c08b090a35347e085a702d24d7c2b088bc829b026c00d80cb1c7e006c03d809b08ce032c0ff401b811601ec00d8291082d03e646e93192321006e06585bb01f2006c03d8bbd1c4638d46f88e050e36124427493dc803733ec252808b00f612142de81b300f6032c2dd820301f21214959801b07d6156c1e28b770ec6388c0b486e11795006e065807b01161214959845d01f216ec10185bd0ca6053400d847518a21d8c2b88e23286a05bc40c8e34829b194c2de88a100f612149598cfb00e21294a1c85fb0e4219c42b294ab285618ac31785190eca053223ac08b08ea006e24292b30dc2194c2de85f50e42006a23ac4852566194c2de8c510a76488c101857914ce14fc52e445d82e611d21b6cfc105aa3b6a0dcc44928bd04d65198a3f037228b207cc0f900f604d4148d0ab0bde48a20d9c5a7245106beb4c81ae826b03e4329863700f6121495985bb01960a440d9836d026a0e9a1b6c45d042e58cc1b6445d887600cc3c781f329963cb478483cd22d506ce31b81b3026a40347f38fc902463d6a09ad633042e3c448068fe71f9212440298134836718dc28d9633087600cc89b85712baa1e3c38481b309d21174a16451b840618dc2f8843b00661e3c0f98a6729963c243898f2c8523032c2dd80f90406194c03d84852566022c302829102ba1c6c23accfb00e2129423a8671295650ac28d850d0eb118162ad83eb03ee17b61e28b76852301ec24292b301f2194c2ad85bb01961294148807104061b8437c847581aa0124953977325ee55f2148c07b090a4acc07c86530ab633ec03880cb0b76080c0458671295650ac28d86e10a1a1d6437c40f980f6022c2dd84170b7a121407c82910ae217b423a86b90d821afc2fe91a3042e1af41d344758bda01ec24292b3094a16f4a11808b052215c42dd841701f2057406586710aca11d42fa80ae88eb121425285bd040617f410b86bd08ea07dcb0b80750a2614345c145ed80f6022c1488571082e03e42f686c10d7e468c33c83a68bdb01ec03880cb0b76121495984a50b7a508c0458291040615c420b80f902ba19c42b294ab28564414317862b0a1a146c2898507056a14643ac92e505d60cfc3b286790d590a460458417052203e21d3cfe702de3d6a1b6c1af087606cc0b78acb16da3c220d9c1b31dc50a462de807b18a2057424292b30116006c35d85ed0e3506be7e0816f1e9103e625285bd284601ec24292b30a7a16ec04580cb01f217ec69185710d721c2487a82030ce21594882862f0c560a443b2814d06da18120a6c071295609cca15850d0a36141c2f6831305d60cfa07cc4a50b7a508c03d8485256616ec2e4808b0196085c36481af0ae2080c2fa87970b3219c434d86b30d821afc8d186bd03ee299c07c814b029a29945318a4914ae226c3ab83a681f307dc246894f00663c447e48f5b00a603e23cbc4a508ea01d421986bd0f3a3f2235ecbc92d321e3a0d7c6c900f612942de9423090a4acc2dd808b019631440d786710e421af4101855b151e297c0dc8ac88f1f35646aa80cf1dfd06be25285990ade06bc23a46c980f6121495985bb0116032c2de86e10d9217d400d87210d76156c2f682030df207dc58746f988764c7c58796991e91006e25294230ce216642b7801b01551b2603d848525661b8425285bd284616ec04580cb18a2080c2b886790d9219c436086bf1fce3f248d181f31eb60b5458546e18296233a364c071295650ac28685130d5b07dc5c146798066435a2ddc07b019616ec95884a50b7a195ca118485048a4acc233815d090a348c2fd86b90116169c0b9814b05d619e47148def1bfe060c16a822116b119e66f88491173a38122ddc07b2562057403d8485256612942de8657048a348c2fd86b908ce1c242dd86058b7a508c04585a70ce2159431782551e22124402980b70f8645d42a245bb890a16f432b82450bf615c49598d2306db00cc21d840b108a425c33c41bf87824eba03dc0eb00f6026c0df9014841329b4537834d14e106fe03d8ec5019601ec723836d00f606fc10445798af2233a0dfc36d00f6) (ReplayFast.packedGroup 6 0x3f6c1e980d91d92059c54c8a3527fe1c247b887bb0fd65744b38817d025205d406a97010322054c1b78d2281b3006c6db8485212a091c7b88163103215c42fc85fb0e4e05dc06c967b16690d763a48fc7200e19041e987370ec90ade3a4855b030e006c1218677056e1cdc803835d1d9212149fc90950e350d7639b8167168228d40ba8f70856f1d243b28c59078643fca8e835d1aba0ada33bd5bd0ced1c6e1408b31003636dc7258f7102c656acabd8819110610cc21b85710f82406494e94c10a0a517c79346778e36061c33b8ec50fc7587ca6b467780361f8c1218ec90076059c3fe8f27017e392c9c38a3524761eec7b887090eb61fac6918677033d1ff624d8183223e4f623f1c7370e9a1e7654c8ec88e37090c3a4855b030e006c80387370d7a121484a8b391eb2058c0bb8b448d7b006c3a4855b1d62059c80384990e6e1d242db871b017e38cc35e938724761ed43ad87d113ee58bc4da471b89323c3c0c1826318dd1bfe59c8bc68cf333ec6d04343ae461cfc37f8478830f061c325874903a3156c56641c980363f7a0d7c87b0a05061e3a4855b159a1d242ad8187003618fc0e481d106863a8424286791f820fac1e28713185243fc0d786b10e5a1aac253808d1fa919e62428247212a33f47a691531c4d0d0e31f80bf01661c6c33c8343048a1ff453b4679891a1d24a2c917910ce15c48ba879d090a091458e8b390cf2353cb77846c8f3b4674756471b817e02cc24682430e361f8c1a1471b84861d248bc85710bf243fc76794a3070e11b20e8c63f091a1d2475b8fcd090a4fe4122930d1c7202bc59c804902ba11b47af892117160f0c09791c6839318fc38d81d11d423c0c0c1937b1c4e33940e48fc083a30fcc31f8825108a07449fc8e6b1d5a060c0e4c1690f3a0722422c48d28b2219c43291750f8253048ce8f0a83a312347178de51bea0f3c0b48485048a060c0e8819e904b12341218845104a4fe47674845891a10eca2c917910ca15c43e085f929821c247359627212a3b9a412cde50fc7121484a8e090f43058c5ce471b891a3c5475b8fcd03064fe471c903d0f8e1fac0e4906d1fd642547af46ad8f6e4f620c3c7490036156c0c387370c7e0eae62c962f21fe1ab41ae4187891a006c0c383ab274e3f3405f81671c7200bc54843ab8036402c35980bf003600ec24693a3087639420c3c7490ab62b343a4855b00361c6c0c3816727b21eec84b874907565c520c3c1671e2a3fac0c3879d910a5c1238dc01b20161e7438d816702ea28f23cec24300c610d480f803b1e561e5e0b3923b03ea1c24179461b84ba186a070c0e111711e5612a87948f1f53cc74447798036402a2b3c1f30acd186e2db861b29e51d9662c962f18491d5e07088668e4300e4462441d87e6107238dca351e991be615f82bb0dc3075cb7982048c37230430d45858e26161236dcf8121320eaa36bcb7917322e6a364c2031062298a359c6b31fae190481546bd805e00ec71946b38c9618fc7ef4349869211e2356c7450e7e0be433f91008d37094c806467995a62b3c3a88acc8caf33ecb29465388de503a1a8d6991ca10ab61a8889e80530ab401444db8032136a18fc6d5063d16ee18185ba8ca3196c46643638ab20d8a302c56522c517d61438c688a5b1b2c296406980d21b5a2ddc30d19fd135622584d48b2f123424d8f188b0b05c491d40d789e6035a2bccd010c56168c2b0c6810d1a1cb22abcbc7176e1d3c5e2454b94fa29fc3a58a8089af1b4437f869909b2135c29a44db89b604821a6c34d1571048609085088a7f23245a880ca823f1294035811f08a201d4ab8451b80d6047c22884668a33129403a850d982e119a1abc357205913e627e932a88eb2b7c571874b15c111b65518acd0eaa2b4a233d2c726660c4a22ec0ef1b99109651b8a430ea6291a13bc277084a1d743aa8ae6884b2b7c3a98ae284130a3c1044417807648ea1dec09b1fe10e9625281f719150d76622835d18b61d74614435d8eb61d5c613435991023b421abd00d0876394a077cae901de45dc55441f994ce07e4532435387820ad21a7c03b19450d3655b874b15750b3627c810685230634827411f8daa047a147c28f06a65152147ca8906ba2a6a141c2832dfe303a141c28306c20d5c600428397e60d445fb4277954e2aa43a88aac829b01c40a68d1a83ff484c2cb835106c22a220fbc3c1077a18c204dc09b1c5906be62e90b718aa1d4c61240cb81962e941ac8bf906a6300a09dcc310b0a23841478757186d032e1e1834f1749026e21d8fe680f70b54236401b80f6006c141407b8196006c723807b2b7a03ac00d80cb035e20c410181f7027601ec855821700363fc404d82cb059a0c04181882b0ca22eac674827700a2126c2b38b67069a2d9204dc5bd094a01ec8b0848501364aca09dc01b035e3fc400d80cb106201ec5de813a83ef01ec24292b30a7614f400d8ff1019606bc0388cfb03ee2eac224965483ef20c4a75813b806607dc7e388511eb205a41e581a705aa04bc0d1813b037907de0198f6d2b56069c11082d50a9506be03d82811662006c2338485048a491460986b9094a16f432b94232566032c29d867126121664317862b0e6a06bc0298255048a58cc1408b31090a126c05b87c7112607dc21985c509fa060c2ab41f780a6209421241af8036))) (q (ReplayFast.packedGroup 6 0x6a403486a90da61124a3884df117a15c435e90b32156057410b92fd0a86034c02988832e22389a35ec3c9035201a4224947109be1dbc0b187c90d7a4bca3b7c48325f23d22354c3c9035201a477e86a91f9e3bf40c1849b0906112497c94711e8e137c0b185432e76220c00695490ede12947ed46a987ea1aa242dc4fd0f41214641f9338879301a43a583c88e33010c99143c980d20f247eb871910a23be4ba396a5001a1c6a428c3f3255a3f7a38cc8511f921c640c1937b1c4521463d084fd1f921c641f9848d108b060c2d8934c8f4301ac488476f9dfa2c6c3e5876f01710eb624d949f075a220c2d5966e879321143d043ad8306527c0b48883111a1f04430966f0fda4b140bf80b90aa616bc0cf805d27960eb41e447a180d23f1c7e783f3022e3bf4354c18309261f8499a43e59dfe3f7c8f980ea835301a474e87fd00d206a436983e508921aa4467945f02fa13f4246854f1122384471143e5891a1aa408b83e51c391aa62468e2306ce3bfa0d4c0690f421ff435481170da61d2c0ab85d108a2346c2c8841900f212347a48d671ab235548a68037282a4e8407587bf247613ac27184410e16174c2e5885303521e8a3a5c1171f9117460b3848d2ada2a4441385d10e951aa636988e710a248c40948f490d523bfa428c6d311ce214242bd4a921f64eaa428c8251f91211603486d2907308f45064825946a3d223d0c0690f411b4e0468fd0885f1b4c21747fd80d23f5a3d0cfc11d3a1e76115848a8f0b045c6f846fd811a3c6a374c5772c364ce209bd0b524c204dc0c7413d961222b4005961080d301a43749009022e1ba403486fd027a1e740c1937b1c9d04f6374813d0b190c6e18d9256827b01a43748db10dfa1e84167845100d61ff48ba9037027a56ac7ba413d891a36fc09e944b206a0c6c25a413d83065644228806b094a01d4479954904021f9417c833329763fcc0bc87850a1604f23fec867112252cca2588ed11f51e8616788e71d9a4654a32479d9be63a548bc46fda0521ba637480692006045c79186238936060c9058622846b527c8ad82348a375a3453041f589360d9a034c1f50dfa01a4167c08d203907d60fa804b09061bf4034848d089214cc45e94710d7e137c81b8f75059e058c9ee8f28874b1124a3884df216605743e4432b870e054a0fac6fd1d9a01a40fa844b00d61bf46d8832b289640dc25288f302ce13f49958f29089601ac47984fd00ea1294023848d01d646e4a788039074a1ed491d851b023e218438486e506663442195c047159a0cac918478580d623cc3cf85050ced0d9e017836683eb01a437e879d0f0a512c7668e4f1e52129401781f48f0b080c3c28a628f3b1bf4034848d1d9a393c1f2d38727120f943da4785ad32393a3b2caa51ddd1d2e00383ae8e3716c41d746ff811a3af237ec0690dd3192449488388dbf517ca7188e28db344443c346c984062942195c521277a1194aa3406980d240a2167ccfb059e0caa33bc71d0c3911ce24c972b08e518061018a62891705c4269406980d21804241867708924be445e947109ea40b46d48dad1c8e3db4195812f02c63c8c02992ca8657129c038945f1a36449428585110aca122c195467780d2180480a8e4700b2124c1fa8e47106203ac33b84df09ee3db40978163038e22242a14677a8e210ccb2f932f0f550e2e0978af280d3180403495fd1b5a36a422b92150a661af41c584df0ced1af6241844b00961e7c0c94525818245f20cac4572166012c032918f1f6a41e49fe81d5028e5d12034c601242a01e420184572156085c0ca85250a1e147c76b80990be601a410046ad8306364a33bd0151eda082c79146018c0219dc76286c92bfa391c25288ff0f7a1ed43cd87c129823c8c03880c504aa580c07546779d8a18042258047046e19dca3c816729ee137c3de87bb082a425c2a285cb0ae203ac01c95f48cef19dc26f823728f119de300844b008e10542b882370c9b1ba4a7b46019d8a40541fa82370926151e9b094f689b716ac9fd420b80be5cea0edd0d503b6082a26bc05f28cd11160179480864f04bc60a43159f2a0c9c04b4195956a29ec56f844510ae180436f86d9278e1a7456a8315152606545704025804a136a1efc449117a51c468d8565242d0f661ef83d90a31122e355850b0f0a1bf426b847881e303c49738546882f3ea47608c411fa90eae24095892d625ba21aec64d260a122a15bc51f0a4e51c212bcbd30e962f420c3c7490755048e28f8527081d03660c387490036156c06c8ff1079e0adc12b83eb0e260d74614848521fe30ac39b8fdb1f62048ca758f7086bb0f3c3a48713185243fc61587370f39095e0c380d90e92156c1ae82450e92006c2428b391fe2095c38983cf00364c347d88049044201ec7b8435d856e061c06c8ff106ba0fcc0b4871315890d7600d8ec902d21c4c20b42b7830e03647f883cf0e92156c00d900706ba1cdc3b286bd090a091437f82211f3506460c194c12592359206cc7490ab6061c00d82b706ba036439b84990322121484a82471672316432087a11e8d06460c387490ab60adc00d835d01b21cdc0c8876507a61f8c74d41918e92156c06c84990e6e190474d803b02ce064410b8629814a0dbeb0f87b483233a6c0b3801b146a3d1c35688910a9a154c27e817d02ea18a458240d98036) (q (ReplayFast.packedGroup 6 0x123c9c3816727122a443de87b90f76079421986370fee1e6c3ea87eb203a408424092d501d63d94097906d02fa0bcc7f68239196a05ac00784df2a9a1fba179c0eb0902365c12189430e4a0bcc2d492411912088c90e801723c10e8e1fd84b483a70e8c04681d31e350fee43287c107f5074e0468ebd01d61cac029808d03a63fb21d1c3a3270d122e94f85a6874702343da87c124963c6a0b7c05303a603aa039c13300e605bc1d1848b270e06163db88670f6a21840c2448b88923b3c20fcd1b00e2120c02580ab25ee230446743a38dd205be03994db026601cc1d1816f1662023425484ab0036107c24584151d7a42ac241804b26fa02ac1cd82712042365c0758f651fda196c9c792392b360af2245c15d02d242cc753441fabb63af220ac70f0c8a209a1d1c13300e605bc1389387005e059c3dd87eb0f6e219c84b87b510c20374254848d0f2655842e8923b09be10cc31b87150b961f441fb83a302fa032400b806f08221054235928487471234046906d0336067c1ce855309de04b41d1867510e906c624687b50f6e218443381b10dbd0f5600d82ce830b12340c2439d891a153a1cdc4830d56163c1c9d0bb26bd05be04694db0956122a039c07302650376387923a80e7037403983d502de12441b38053011a3b0476992d3210e39fa0b7c49106ce12ac00d8ecc80e703740b7807309220d9c767407382de124406e807306ce1bfa039c0dd02de06cc9ac84491cf6330c66392f908d25cdc1cd84fd1d5223ccabc9701068a01cc0c7416f966203740b78f2b0dfa0e4c3ce8e6687273c242528ee319e2112497c804d01aa05d403a846906eb56141c941cd844a39720b7cf2b011a3c6c06d80eb039a05ec784871702dd07361a58375042e058c07581a71cce33ac67792cf025e5cb41ce81cc86eb112403a8163083e0d2c1ba8e67275604bc3de972d142e1e6c1e193f316d50dd620f8a2f0892399c8a6812f0f6e29dc50b88670a56145c1ba8a7d11e643a40398c0914d9107e1158e6681bb037420f95db09560234256846700a614948118bbd1ed1149600d8ff31ece05a4af89204895b12b481a8bbd1eed12b624184ab00364be47ba448b80364072233cf1f00363c7220fc1b307ab12ac795801b1e510e6e0b48191075909a6224947109be150c44187c129823c2206ec48d01ba1c5c0b484d1086622bc25842618892134206ed5db090612ac046826102c609a406e85331ea109a697c8f5284c3576c04685b11fda576c224947109be150c441966f1e1104ce71a826904c204ca1bfc48f068318ec351426187aa0d0425584af06fe4024122963301d6123c2db839b1fca09847ab439b834e4f0412a839b0916088448791f887371f943f5886110d606121bfc177294640221a0c0eb1e220d0402981d31fcd0d0630183d501d6107c31b863f06fe023424785b7034e0fec13187c30f82200c432821509620d042198ffb02ee0904804957722a2005c0ac846f2722348c21685650e4e162a1bfc17704823c4c78b8bbd0e4a54bc1f0839b218e5454b79837e883f123c25a88650f823c441fdc05304c651121eac4ab0c760f5425783fb08ce107c43395ea883f44b4401841f1fca12b49e0446787f618ec24784b510ce44b4233448b9fca23747a7446796ba3e3a1fdc63b0b5609040bb8aff07f6089448783ae87f73cd40b1890525590f56788863b091e180c4c480532c1e5112134c2691c6905be16a816f0de909a61ea826920150e4e930846684d304cc13480eb1e22014c0468ffb1afa3604a60973703065654b5287c30f8e13f4219864510061fac47983ad20da005c7f38f5b048205dc05881a7044a4f7c234839287ab402c25583a180364022134c08d1ff6536c80541339d6638d409983a107aa09a47768f8f02e241721eac3a1026603ac247808d07aa3e043db88672bce4e241ab8ffa87ab12ac1de9388874304cc25587792012202c2458fe6826704cc71a4269962a3c42099c705095604cc24785b527122cf40178133091e059c9c387b510c24e240f2860304d240221abd3870f761fac3de879b0fee059c01785b70446069c90e8a8d04aa238c0be819f20da066c03e913910ba06f2134c4331a3612ac1ab82690dbd04ce292900b201204cc35441cda70e1ed40b3802f091a48eca3c93370d4e1c2ca8f83f907ee20b2099c271270e1eec3f581670166238447180db02fa067c0cd8133025a4e1c3db88670f7a1e6c3fb802f069603ac6be8d81047a0dd411e81a72c060e841ea81cd10760fec89c48e191c605f48368f5a91bb41bc83648db8a52145ca2f4705a6b23c421abc35724a654ba292c4ab0ef10ace382847883a319b40e8409180ca0acc2928090919b05a40c191a12e4d231699b87b52a0923060a3802a91730974795489f97be4ce2337c41b0a99186e39b861a8cdb19bc00d866c913b12648cb478f90ce200c3c74329ae920ca244dc72f18ad2256b4683ef18c52226323870f1111223e5f8839491134cdc456962090f71cbca0387288ffb3dcc35d96be8edf02347b58fab24724092374c08d203d1af6321901e85c3010437442cd85c20b3221ac435263d105e04684168d5302347fd45738f9602ea1e4ccbb014507560219591027e05cc06a81d50ae6040a0d4c0691fba1aa40d483c900d21ff404683df1fa11aa60348eff0792) (ReplayFast.packedGroup 6 0x10c421984fd2af608349a6409b8222023c0078403013606c40e18de102d212ac00d8e4f0456134a0d8c08d04e20ef46ec8e2b03624ffa1decde102d209c420184ab00360ef42dc41c38b1e376204dc08f001e100c0e18dd91c5e00ec247809b2745070e0478de1011e39440e1800e8c7f4f9c97543bd9c9e12ac1de879d1bc116e604680f527b206c4720458f8136018a258c5b1266e568211dc23b2c25070e01d83f3102904460478e2281d319ac0d4408f8d46023c00781110956045c21d848d28b221943e08119298203a208cc04902e653ac08c80a882231a8c047800f087612ac00d848d28b221945de961f2af63d32074c7a51db5033e00d8ece811f033c007803508760fcc255808d0cf2023c00d88eb29b640fc6cc8d9d02fa0144246956110ce2194434884101d2208443087ad081216e42a7944909ce138442f811110fe140a047c6790d46033c007843b09562cc40e1887709622194047930d0092587c31f408f811a023c81141c3838612341228485015e233c25383f3029611e42d4927f28b1070e21d848d029a163c369414d894e01c467d814d03851b4e8a98f7a8cf3033c00786790876536c25587688cf3003c35180cf011a10ec5988d1d0cf21b5403884a72782070c12a814d22a61b4a0a6c4a700e201240b980d515fa1db497b814c8dab02347d4857722f11b4e4008f3e8c7f0234abd8f68819f12ac31f801b019e1b4c79440cf8c7e003c36984ab003636f46dc80cf01d51b4e369800e8c7f003c36a863f1e551b56007805308765652351c00f0876560c00786a30956006c76686d3887658aa351c00f0876594435146a5a516219a351c00f1d9e18fe247808928b1163e04484b08b0708849664563895e38fa287c03300623cd212bc2570e9a1d445eb442f8b6a3b3a20ac22b20ad04ce36a842e801f003c0998e22869315c45f543418c6e18fc0d44133801e1b4c099800f1f9104ce007813302de112468d84ab00364f0430f81a90e9207440f28fdc8653592c21842f38cd606a43a481d0855312042e092410ac505be224964c8267003c0b781331dfd098600d8fdc82670984255801b1fba079402984a50096120c598844905e222f4a388c170d7e485c8c685c50b3213f424894b3026621920b7c00f04c242ac10b816f1e060aa4780922b01a50aa61308483009602ac0ae90ab048e0bca0b7c00f05520984855824702dd0aa613090ab095619ac10b81a91fbe1a947ee416f9f8205bc7ef42619d3a4d6477f41e5895618dc32281a882671f0443080b70a9a09546da400f801e04cc0f2422782d210541d641e5811a38fa099c00f026609841348133001e0794a6d826083cb2cc4099800f04c2089c1308b3105520ca415484ab068216d42478de3106a07921a0c48f094e33ec224945f0a0a0d22154c07105924bdc3a04227844e0aa4194ce091bca06148a642a99c5e4b4c2c74227844e12ac2da4227844e05ec5a382a91c0e3fcc6f1803706810aa6113817b168e129c67d841909021124a2f8505074a103c28785110a162d0c5768b3706522cfa113c4ab0b6a123c9698ff31bc6089c41a956c84c30aa42c1872b1ca219d41308e2c8ceb12ac00d8e4e8b070aa42c18de11c9e37c42d8822b29ee59bc3da45d1ae7259ba2d3d6cb0f69163e6f2879d1ca9160e255801b1ca10aa6154872b0552496c2c1458b82d2058c6fe4583acfa123c41a84b510ce45d42c1844928e2137c3b945839bfa527c70344dd8ce603aa0b5c7c1030605acb3742a99bc20aa422492d509b90aa60758df10072123c154809f083e1ed2292c0391a8d137626e8df310ae37a226ec48f16ea385c245c5b7152d10e62d58263044a069c8fc800d244908560098214883f1f04131950705d90d5e0858df283cb52d4703416b98e650ba039cc170749003e0998073001e05ac0f282698892107a0f2c13300e605ac0078b3104d24b040f242b38e060aca0f2cb310872123c017938902ce07941ab80ea88731124a2f8505094e33ec2478ecd0693120412183a50692103c31b84df248212d42ff843910cd0d2624083a5253909a625585b506922d1c0bd88cf02fa122c76682691ee9122e22484a70902517c2828cfb074a103c2858a3c874b12042c1848a8693180c9bb4269825e335a0e9d1910e060d220b5c16b0e56003c0b581d3074a18ec2478449117a15c425a80d310ce085c8ba9145293e057413444ad844a03aa1d2c04b09064be4179815d1712058c77242f3889251c426f848325f2150c44380eb1e123b8c3ea82d5025e000a0e9c00f02d6074c31d83a483a71cac029844928e2137c0e98ff302d24bf20e9c44928e2137c029804b1712057497e416b801e123c0e982f3005e05ac31d80cc82d7003c0e982f302d600bc22481671e123ca496a817b0683241440a416b801e074c0b582f3891e0bcc73084ad068239a2256ce6102d2112496a817b1cb63974097882287f72d1c0bd8a44874748fc26e82f085e705bc75442f188921c1a0e9c1d320d2399c31d848f0745074e00781d31cce112476692d500a6421c73d41d3805e123c0b580cd0c060d6c79482f10dc20b8a0b5cb1501d5003e24784ab1662074c0b5863b001e42ac241821704820bca007cb3103a605ac00795d31d790bce06986a30e2105ae25584af02d6496c80e416b9d7a003e834808d005e)))) (q (q (ReplayFast.packedGroup 6 0x34c00780bf014e3ca40b5c0eb01c300e45578c8c81a7003c0708ecf001e038405f80a71d9a399c007844b2dd2137c96a8d672e7d029e05380d302d608ac0b394f701121ed43dd90970ba23caa0b5c00f01c23b3a069c0d30c7604f6115808881c3112c45e96b128e1034e053848d0c7612d443280d3042e42ac0b581cc81a7003c0698571246201ac225920e811353dc3db8867096a117c04440b189560bca053d3f1001d0226007804729ee059c1dc400f801e02240588e34801f1234044800f014e179c070808d016238fa088c25b027a41ca070c4490162029c044800f0c92378445e857106a102c6044800f014e05bc05880e101123aca058c0a70112003c05880e1011a05bc75e40b186d602c40708089001e029c64d8e6681630444044800f014e1924058962d11fd02c608880e1014e022400786490892346c24694b10b22219c4368865117e218436f82550c323b3c30f85b101610dd68a48426822304441b5c0a70112003c0b7ccdd11fd04462198d1b0b220384044800f014e192414085c909561234a59886710da219489688bf10c21b7c12a86191d9e187c0d4821f0b624842070c089011a04447fd8089001e029c324969901d600cc07085710ff1038624181110112003c04680a70c9222f492384331eca04bc0704111814e02240078c9b022205bc0448f1086a31894839416f8112003c05386492d3203ac019922b0ff10446044800f014e19249e08255296616c443383af10064c9a070d461096d033e03e8a12814f02340538e3f011a029c80e84ab00360234053901f0112003c1b580ea814f04440b780cf014e0dd4255801b01c20224007837f1bea38641a889070ebd0dfe255801b01c20224007804b2aee37c41bf84d329650dfe044800f04321654a594375819e12ac00d80a7091a02240078def1c72190c114d4b3083e21920b7c0a7019e12ac00d80e10112003c0b78df51bca1c8470c416f8956006c044800f01c205bc433880304521654a798de882df022400784b524ae12446fa40cf819e04460538e4e819f033c0458111014e022471a40cf814e393c255801b0112003c0b780ce8453087410c8dd481c3022400786431ca1033e255801b0112003c6ed8e3901c2033a053c229014e02240078f2909221074b508c7e845302240078281014e12ac00d827b2d32080c529814d84b622e2053c14d014e0f7c0a68089001e123420e84b510ce3b343db928c839f0a041b4824d2d321b22088c04b022105be140816e829b02240078281014e12ac00d816e82231124a2f85050902129c0398412819f123c321856b0de502c64949410814f02248048089001e12ac00d81cf01d5026e053900a811f0a04b4c86008113033c1148aa506fe10cc045814d0452023c04484030956044404d8241167a394464c84a500ea552444195ab1c0a01240bc80b108d203541ba437f84520dfc25980ce86ff026c088814d011e55ec57f8e04829b0534067808f1bc21924114849100760332067c0cf011e393a114c0cf011e12ac114808f0222026c0a6837f1be20966120903f002e09621bfc14d013604440478089019e0fcc72a848d15fe38242d88462830b00ec1f98167270a48ec5fe87b4829b02340478111030a12ac067814c811f023c1bf80cf092210ec20e8c7a86ff10ec047837f07e612341c6441d850212ac31b864b00d10dfe067808f09560a042c64357832e2862044c089019e0dfc7274089811252a2114c2810f09033e067808d1c7e08a4255801b06ad08a61148643083915ae2198d031a35134e707859f1bd108a611495bd01350d5e0678e50845312ac00d80cf1ca2033c6f08185041b1d5c92b40cf819e023c1ab84ab00361ba2067c0cf06fe12ac047801b087608341148b6d1596550c79f42298956006cabd8ee6841b12ac00d8229177a3b3a067c4d306fe08a4255801b019e3b3c84a91530419033e01a837f09a6033c114843b0956006c9ed84e9077a10c684a8f76819f1234047864b0c6e08a421d84ab003610c42b880cf048e42542fc87252af63dfa269c37f011e10ec255801b2ac221bc3f68ff520de52ea218c0350876102c42191aa877b12ac067437f811e0d5e21d83f3091e1a94a2b4229811e087401a843b2cb106160478de1001e023c088809b045206140318433091a00ec1f9816727fe03343da87bb06ae425c1bf84a52a921f442d88df286ff39542e88df4830b003c0c293fe8453378411484ab0036123401d824327fe03343da863706fe1e5c6fa437f82d637c2114d651086612ac00d8e5127fe1ed4a2f84fd00760fcc24780cd0363218431f414d9bba39040c080f48137023c007809b0cea38b4246871707e616c41149337270222b443285e1080a558204dc09b0222023c0078b31029a06c4246837f1caa38bc6508c9d044e37d21bfc3f306ae12d4432837f02d61f721bfc16b06fd0d5e31d835686ff0dfc6f941b19662003c0478111013605342e48245090a58cc2c5848d0362205cb4087c90c6e2e720d8cdf102d647fc702414d811a24fc0d8814d1c860dfc720414d87e605341de8e552d0216c438b848d27010ef6467817d07e6123c1de843328be13f42db934c877b100c1bf87668363023412284852c664c3405780170362390c70081c3ac3e47fa0d8c3f3094e233c9e0817d029611e42d4856b1a36) (q (ReplayFast.packedGroup 6 0x4c425581c9000904c6098852501d504c60b7800f000a4fe41de40e1800a0224255801b01d60384805411fa7f20652002c005059d034e2748832800b001420e802781a652ca002c0051fba089c00784ab023e0d5400280271e52003c0e080051eea011409f805d82ea035469b8104804f003c08f84ab06aa00147948227092245343da87c102fe1edc43387bb0fd621840af800f05ea07041a5811f000a03ac6de8db903064b14a598cd7285e067c02e8131073e1f3c41d8027153e1d5481a885b0aa9070608f800f09560d540028f29023e00147f9816527b21eec84b87bd0fee003c255835500c60bd4130803b1eea03acac88239254207a400581c1080a1e4a130c491023e05949ec87b50f8205fc3dd87eb0f7a1fdc01d8005001e01e40758dbd1b7208e416a818328ce50bc1308d6c85eb047c002800f09560d54a35806284c317d4a284227811a089c17a8261001d0bd6002901c844f089c167c11f001e12ac1aa80051e51089e08f800f2af610cc1138043059e01ac049812903065cf2130c8e704c10b3e08f800528d509860028f74844f0014766411f800a02248044005823e4b74002864926e2047c002823729ed06160448f10800b022400784ab000a02fc3a5400581123c4408f8491000a06120f2c0891f91061608f9697030a047c04480eb00724eac3db886729520bd48054185823e023404484ab030a3e147e291191145061608f808d092202240f281851ff507962558227007603d40f28c82844f023404488391f31079611e8c46823f047c167822703ca0982113c00f09560d54b4682271ad2046400786331ea5089e00784ab06aa0c6c08c8d131dc6345c113431b81d60c26274889e859f047c04482cf050203ac118824d1ac50b3e74e800f11aa047ca18808907de12ac1aa848d07e60b3c31b863b0c8a15b47678cc91986399c66386ff08a212943cf87a1075a060c03a954909fa141c2828ea911064d34857871d0cee172c61685170a8a065c58142cf823e09861f9871a823f047c0ca800f01621c64044848d154a3a54a4d411f823e06520d2d6831fed047e0078089011a06940f28fc529661c64432811f1df1069600780bf011235f46c08f11044e18cc7f3419581123aca08fc5b12cdd03769f1857481630224354408b8612545a044c4ab0116006c0588089083a1234a214089811203742558261011502c600780b127e20652058c08d01ba047c0458603095602c423340dd8162065418d80dc832b003c04486ff032a023478d811f8162047c25583d50115047e0588aa501bb02340448fd08163022c007868f011312ac045801b001e02fc0448f29001e0374035844b011623cc27e84a52dc202c206ec08b0956006c1678089811202c400784ab107a02fc045801b0456069407580390b624eac0b380dd0f7a3cb43cd811e834b003c05f86fd011302c4007808b011204ce225806b094a5b94479411f889601ac09988f3094a011c08f408981620234255808b00365bc40b3808929ee1ed43dd90970ba1047e32d811f23720694075411f8e7a141c08f40b18956022c00d80b12bb60d04766411f91a2047a1a0c08b001e02c4aed80bf06821e8424684fd1cce060ca67839d001a58f21a0c0b12bb61bfa114c38f2e5102c600784ab107a022c00d80470452120c22b8533117a18d40c990bb01621a243cf85651fe6416c328855b15a21c4c3b740b1801e115c45e85712156085c241917f02ba12ac41e808b0036011c0c990bb0d12159482d86510ab6240405842298956022c00d8ecd001e02fc7548cc3198e089c73340b19fee42f45bd40a7816219ca045c08d001e029c05f8195091a003c04580a7017e08a47ea86bd082d0c6e324823701110bce05f81948453023404580a7001e08a405f820f091e12d443280cd000e0bb2114c08b014e003c05f81951d321e3c92b40b1aace0f8a053c0a7016106863de879b09ba3fb20b7c48f0451029e053808b02de0bcc18d808d1df63c1c10781a124ad0c6e247808d041e12d4433880305e60c6c7c8859f1f090c6e046883723e50bce24782f3011a3bec107831b18823bba18dc00f19ca398a179c48f011a083c25a88650f820bcc37f80cd000200e48448f8485e73394007420f8c863f420b7c08b014e1bf40b5808b011a003c9fc8ebc827b0d7416b871f068d029e053808b011a04f47ea8f1f154a408a09ec08d014e022c09e8fd306363c7209ec08d014e022c09e8f1b2952219c401808d041e47cc10b816f2289083e3b28f8482df05dc41b413d8c76123c04680a7011604f477d956f1cc504f60458b750dfd029e05380b181161ba2053c0a70c76022c16740a78116029c8558241091e023425a886722ea02c478e949f1e0d02c624784b510ce200c04690ab048202c47d386731fe502c624784b510ce45d4046949f1fd9029e045808d014e123c25a88650f821bfc06680012b0d029e78e813d1cc5022e04583ab001d022e04580a7001e02c47f1841d27e252cc79780d390ca060c45540b1811602c42558340816302c4045c0a701a6022c00780bf00f205bcb7484df28ca083c0e6c22328f105be0b3806b08963cbca3284df2a8e119427c842a8117034c00780bf091a022c225806b026605bc26a96e90902137c0e682f306b603ac4a1947904723c22179c1670f91073624580ea82df) (ReplayFast.packedGroup 6 0x114604686330bce1102227c55b15a106b60d68703089e11342528b210c41113e38181ad2ad613f422784a52dc110360c195d0877b07ac5dc41ad844e0d7420e83ef0e0606b4b46809d08ce08f4b3941ad8e0602cc0318427094a1144a6985912d1a10648a6815f0f7a103445a87f70f3613942768467047a563c2d881a7035a4f7c2f086ef088621541de47038e361c0c71a871b0e06393c38d87030e421134b4387068e431c6c3818dd51ba61c762bb8d6885c313a41704703a9063acca418e7b089e1294381471b844e0d7420e83f30f4213f4388c49b10891c1e3118e228e0b188c74e4703aa9247fa37fce091c320c2471746fd8036128423e856b0b7a1bd22bccb4f070a15e237ad12f105e0ad2379c01b094215ac2de862b220a350a374c2d517fd1b8631b864703511b76b46835c8dab1a0cb5f44158b6210521bbcf8121320dda369ccd51e911b260f48cb28d87006c23e856b0b7a163c1c785f68d7b006c250856b0b7a15ea35cc2452b8517162fb912f0e86172c18390d485b3126c1b38e4281f316f400d847d094211e429e856b01aa05cc07c82d88173126c2b587c110c202e42a982550e6a171216cd2db03ee0b6235ac5bd003612842b5942308fa250c121929d0b96167c35c933e8d5316f400d84a10ad6508c08993ba8d4b0a1c52f46a389be1b9a347c49f2a9119e60b386428cef060caa487e5297519d644295d08ce7293c52482931499025e8ef8575012d195651d8e808ca70f4c38795ec8c9f456c98d464b8e260f7a324ceb52a7e3b4a322c033006239ba321d0e7014518fe0b38d50862f0c5c74c463ba4be0daa312d6711cad18869ff914d1bfd122e24580ea8c334a6417586c326bd1846a7980ea8c0318dc88680688bcf109c075830908390e0e3c6867681230e0c04845d188062252047c079011d10e624e843888e718f4239448b893a122a216c447085901a614080688b9711dc329450f806a143a2e2c4b526ad16ee25b8c128b730bec2dd459f896e4ec22cec53b281516565a9801a8b1f167400d458d896e1ad22c4d35d003515b6832801a8ad7195400d4555982e1712292c6412c31140e24e8c3889f31aac39444dd84c658fa26ac27b150d134e8ad93b888df11bc84844b788fa006a25ac4a1003512ce1e5822d052910b624f842d2aaa005ca4244ab8ae2029a002c0051061077e00281de81e700140794491800a336a247c005187d123600288f888cf00147d64463800a323a22fc005205d112e002902a888700146d54441800a3fc221fc0051d9110f60028ec6887700146c74435800a3632218c0051bbd109e0028f6c883f00146db441d800a40a220bc0051c9110160028fae87c7001480b43df800a40c21eac0051edd0ef600284428773001421f43af800a10f21d5c0051f8d0e7e0028fda873b00146a9438d800a38ca1bfc00520090dae0028ff886bb0014801435b800a3d621a8c0051a1d0d1e0028f7086830014701431b800a39e217ac0051a150b3e0028f46851700147254265800a40ca130c0051fad089e0028e46841f0014816420d800a369a0f2c005203107560028f628393001471e41c1800a3e8a0d8c005202906560028eba830b00147e7417f800a36420b7c0051f3505ae0028f86826300147d9412b800a384a08fc0051e71042e0028e8a81c300147d840d9800a34ca066c0051a6902c60028e9a811b00147624089800a3302035c0051e4d009e0028f22801f0fcc9ff81b10f69001601384ab000a006c044800f00d6402c7958065011a407c25380b11d9e00ec9c287bb212e114401095ab114a3dda058c06b0956001400d800f004e3cac0468719203d01ae058820d01620014255801b001e03840358065017e02347e88451094e0084452882480d70384058809d004e02240078eff21161b742198f1b004e003c03580b100760fcc2479385146a03343da8ee3036213f42c488a48163123c05883f301b2465c07540d98162001400780d9090a4fe4085917f0e3205747e8843529d63d2206cc00f0c420362085c005004e003c06c93f91dfd03660138e668163003c06c80b10329038600780d9017e0792058c71901610366013818481a733ec65e4027804e038406980eb29e21ed43dd87c10fd6060ca17828b02ce067a069c12b0262034c002811f021612ac00d843102d6036408f800f03aa04ac09880d3021612ac002801b02de3d52069c49101a505be0c18131297622ac3f24131823e0364002800f0262036408584ab000a006c08f816b001e04ac7c6816f03aa3d320b7c4e90c220024b9d416b823e04ac06c810b011a1244255800500363f540c1825b01721f0c3e391750fd656aca5d8f69212a3fba08fc12b01b2042c04684910956001400d800f1d423b0447380d31cfd0386255800501b2042c0e440d98216009c31b84ab000a17240448281023e038406c864f118621f424893ff0f6a1f040bf8861011a060ca32839d09c2140a070c0e1023d04ae08580050956006c044900a823f003c00293f9077a042e013816b0256047c0138643092202247c18039021600340dd412b804e04ac0b5c3f3021504c66728fc08257009c321811f011a02240078079041e3a5c0c1810b001a0fdca678ba10882214c0ea87d71e86140c0958264823f05ac08f83f30216009a08fc00f023e0012013c02702de))) (q (q (ReplayFast.packedGroup 6 0x1ed4082d3871c69025e02e80970169035e00d847d0b7a1af42c785f70d86588a05cc05d003611642509575265202d404b80b91f8a40040b3810c817302d408a801b09421164aba9329016a038c0598fe102ce04146fb80b8812f006c25083f3047e535a02ec05d1afe025c02e827f0502035a04bc0b500ba0b2c16880e3008a04fc46a810302ba025c6c28d77046e1c8a04bc8d527b21ed43e084ff046e4b846ca405d812e3fec02e80b5012e05c41358e37005e043a135c0b519aa017602e80971f9105c604b805d016a05c47fe81151f9505c605a805d02e2116404b826b291613ca04bc05d012e035e05a80d7203a0b4e20380b481af101c71f8fd100a608dc950409781c602d402e8171080e407420380b3012e035a11fc8610f825b2c0fbc5a90e09035e7f686ad1fa1025e22c84a1027e011406a817501ae4f8c0fb9423012d05c602e80b50362107466a826081bb05d406e405d816a038c02e8171047e0b4c24b8345016a0b4c135c0b50456017c96287c30f6e53da11fc4a101660fcc031826b047e0dac1158367288e16a42d3436b835a390211fc4371c9e38b411f92e084d702cc031826b094202cc06b96f106cf511c3da87c110c21c12135c05f086e1c0c727417181662cf4166806306ce0e3202ec0b5013a038c022813f00ba05c425084592aa65a9c42487fb223a3b5c23581fd00ce508c94d826b04a239b415d4171888205c4315837f06d608fc391462b82e202cc01d806328da08fcb3a80a480bb038c09f804500ba02d22cbc4df2b7d15060b388c48a03125c02f912089ff02cc12d941289e73f14a129000868b0d9c71b42d383ea38c20fbc34503ee054a166c0b3092e165a137c01b0839049623f95de816b02d4071812529723aca092c35d016b038c059812501f202d4092801b08fa12842b585bd08f21adc59285cb0b22126ca6087c5109e2c7c75e41258dde04920c7c3f310c5049605a849b29821f0cb028ecc81af05d465384772e0249840c795a90622049416680d7231902d607180b3016a09bc07cd095009203e2137c0b51bc2038c137801b09424ca42b585bd08fa1164aba83c508f2172c09f8045284602cc169815d01710c8e2b5858f21ea167a05cc18301724732169c53d01aa329c95386710e5a15942fb426f8166041609f80450036128499485bd0ad6508c23e80d502ea11e4ac292a70206329c2e586710aca0c8c2c740b58dde02d2072c63717d502d627f826f016a378c3118dd6816b116425080e30a023a7c0728ff302d219dc05a8ebe81cb126c74f8ccf1996333466880d5027e01141f980db02ea501c7478103254e041402082d309be13cc625869904b6069c3cf935b23f2039475f450181c614041f9849b0c464cdcada8fc08a03035409f804502ea041426f849b07e6188c99b88511d0509be27f8de1050209fc32e84a101c6116409f955329165a9c04c911d08d607ec0fe806728460c4c135826f0c620aec868957904a113fe07180b3023218aa072c7c300be03948ba87f1002a140427f8541038a1e9c5d14707865a15d2325c7170c951bbe059811901c518ae218849b087a0fcc07ed32f0306126c3e18891266a153c42d819481c7038c7ad81b301f90436383862a81fb038c07e801b021a1bbc22c844d1c61043607e801b094215ac2de849700be1bbc219810d0e6a4b140c18c6a8ddf15b407e462b8fca1032071c71b03ea1bbc38d80fd0ad6006c23e862b164a038a339cb690a89038e01a85bd0036128423e84790a7a434c0718f45177607cc79b40e38b7a006c23e84a1006a15aca88810d0f5220fc441941d081607a42b8858f0bee1c240718673048e5a648b88fc08ce7006c23e856b1ce2060c35b89710ce518ae24d86ef0e3603f42de856b0036128423e857b2982060c3e287c7109e224c2a987350c56164458f8b251ced15ee00d847d094215ac2de9687048a113435b857b0b1d1c6e07e871b27fe1c1c3da471b8dde1c6c3778e048e3703f42b5801b09421164a008e7a8e0f060c05c46ef81fa15b4324c4332af503f607e86491eb503f607e86491ee906b621b901c81fb03f41f9849b035919260d980fc835b1f84a6040fd81fa06b471a4451892e00ec0dd41ad81fa06b471f845101fa3812228c4e9041503f62289009035a114432480fd06ba11643778fc5284a188480046ef80be3354a338f4281fb0d7422c8eb308fe51d4a619063244e53ec07e86ef1f8a470480046efa8ea05741fa86d38b62188cb658fe10ceb220cb414649835a11441ae86030cea3d747fe845900be5a1ca3386488ceb06b4228835d0cea3fec63b877a8ceb257c7578ac107ea125c22c88491d725a0c272d337110511460d6845109ca19d437786d31ec91c1624d818316e24d6a369c6d31a0e3d2a381c22b25411bbe05980630866101c7b393ff02ce21243dd94ef1ed519d651a84508c431964a4544e5884e11440d684e48bcf341c13044e589ae06c2228c1ad08a213942f38f750c463d222f3c451035a179c272862128ea057423f8459244e13a47ee8f89204a060c33a95aa8c4311440d685e709ca13a4a61821728ea057423f8459244e418c31b86231fc21c3c98d888b116a21e22f3cecd09ca1c12276c6e50a7113964af8e7b1d9a139475e445188a2107421381ad09ca188c0c244e58b62524a233c6e104c1) (ReplayFast.packedGroup 6 0x7260008de083430004046410f80023aca04bd0e52ba100060e4802d0002122c225400188b20684000802d03e23ddc0008d3b08b200b488e80512016114480f40019a76000416681f52afe403202fd31527e90176131857309290006000803b00be025c087840300ba07c41098f4c812f017c00081f1012e099c109ca9f1e65025e04b845900be0004201805d03e23da40d0c49f2dca55aa04bc28300bf000402f88e70bce06c202fc7fb012e239c000840300ba0b4c02f901f0002239c04e82d300be084c0d0944685a7239c000840300ba02cc17794470f7a1ed43cd87c107ca42240a69067203d0a0e000840300ba07c41a38c87059d099e6438000836b0f4c806410d8c8253e2000c001005a07c4086834703be099a086c10d000206d40b388e70c7506d609f804520d6115c27b801f01321c1c084410d8002126c0f882cf0756060c83586eb02d601440ae81b4800300b403c81f105a6060c14182db1f9a059ca328267047e00043f28883299e4b2c086819e85a708740e482d3005a07c4a3294f709be1ed4373823f1ebd0b4e16982db08b200b410e81670306028c1e487b50d1e3ffa169d72728821f0a141c1f11a763d0a135d6c301e9072624581c883eb1cdc24e818304ce154c0009330839307d40e441f1850609ac226849f006e07c2168c5070a0a0d8c2ac8374859b1164424426b84d60b32133c26727090b360168a350506135c7ff94650d460b62150c40d25924b12145c5ad0b5e4e6a141c02d089609ae8a682678f6a08fe3e0826326b508d6016844a8417006c22541f7805a402a0edc02d1fbd07560168e2e839300b472841bb805a39520d7c63d1c450656b998440832756b48ad949e8323117c25783e2831310bc21e4157817e158c145413783e600cc3d687f32aae597a009c21d005e126494894a70026498a099c1f3045e1abc30482948257126c0c18c6b2981048611a8ff6822b058c097865281fb089425840f391fe4534167407780961064a3888bd09e2485c85d85650ad22e045cb812108362e3202dc5b1267900b603b809d00ba016c16d8d6700ee03cc02e805b0546114c250849b03ea519426f86e7238a00b40dd938500be1ed43dd95490fd650842068e4481e7016c03b805d08a6017432e84a128ca03f426f87b5238a00b49c24077816601dc0ae8ca700ba016c15182db08a6128424d816302d203cc08a804b28ea51c445e914509be13c42b88217025604cc09b8ff31a0a0e9209bc0532aee3df47a58f3d07a6159a099c58b2aee381a095c12b29821f0c8ba8bdd0c463f82095cdfb16be382a08ac0b302ba329c07981631aa204542b686550255045602e86a90caa39f2079c1630936128402e953f2d0e2d1c6548e811ba65304b9b87c309fa03cc09585bd0486044c2c740f3a2ea2f7499784df07ea47145aa8e7680ef017402d82a305b6114c079805d094201dcb43947109be060c2a192fd11062234029805f2a921fb472295d1284101de03b856d0256080c40e890b0da501de02e847b0942197403b8115025616f494394230a7614f41d286b52a962eba095cde3036639f208ac18301fa1f94441819b2d063a040978de681fb1f0443081f72cdd03ce0c1805d00b60a8c37384df2a7e011c22984a1016603cc7dc94752986037429094fb078a3b5c04c8a4d181615d2079c18325fa150c02f8883111a55243f68e992ba23b0a06ec17728e9016e06e805b00360174079816701aa060c0fa84170f3a11040ba915f025604a411e864281e7017402d923708d213dc8a08457027e037402680b301aa055c09b81090882057415090c300a24b1437b87c280b7037402d801b01e60d0401794c10f861edc24880a081e7060c24d815f0b9a089a02dc0dd02ce006c07e805b07aa135c1f1405b81e6016a07ec13300b9016ea3281830936075421d8435006e4534a3384eb09c648ec3da800d00b61c2c43096cb0a9e16b40d740f38306027400d805f0792519c07940dd80ba037427b808d0e56481206ec0dd01fa006c02e872b088205a40d9819107aa0d4417a83ac81fb06cc18d40dd80ba0374252844901fa10c423183410096120ca3888bd02c6126c0c182f109be13d42a1888310c2153c27e855481fb006c02e879f01fa120c9d940fd8f4213f400d843d299e003438840dd8036017406e8431082e0724366872b0881037606e80fd00ba485426f801b022a0f5410583e2822b137c166811502c6150c97e8883001a4cda08ac1d5023e0c6416740fd80ba115c45e8483008e006c13395db0882064c85d81db0d12416c328864b089d038e0a495c5050503760ca83f5059a006c07e843c816b126cb9a818e80c708ac2a3405d816a017403180dd01c611340c440e38742530496187c281bb02d406e806300ba129407180db071a11340c1816728ca5b84aa487e51106067c0cd810d8a8a0c8435387de80c7018c02e844d094a043405a406384de02d406e80b3022a10cc031826118921ed4b7b8226822b02d408a805c82e328cc8758a42822b1294086cb2127fd037602e88e701c502e61ec8382812f035402280dc80bb025c7fd80b5012e01742b590090172335432e8fc881730d7404bc05d0ad618dc05a82d30172196480e803b012e408205cc2d30361025e387841480bb025c7fd80b50172025c02e801b094216f42b684332a22)) (q (ReplayFast.packedGroup 6 0x1a40008053005a02cc00cd30d0032198c35c824527f21be41c3967b01160ae4adb833318da0c3405d408b81165bcc1d880bb86ca0fa40ad855908dd01de1f98ac480c304bc076405b89a64c6a029c183005212740168069000211fc059805304be487c46687c711264fd402d80610ab21352030cff72bbe09ec5258c0b22120b64b7383571505016e02980290306487c3e387eb000201a4a61845928ea010c10b815d033604a4049809900a207a456d8637291605dc078405380d2000402994c3042e02cc016827b030600a424e85b704c62a1c2ac8fe127ea224444b88030f96234a029ce23016600b413d802900d204ac39b826302323f82014c1bb00d2000401681d500a6076c05d81112972116416693f9197e18d402d872f08b2520ca618ff3201e3eec811903b05aa0f3c389807700522fe202dc19d00b61c3c07584011fe9016e7de83b31fed014e01680690002018402981bb297207ac92d93c900b63dec7aa85b10631016e0d9805380c2014c016800100d2016c05d8fcd05b63d3205dd4b9102e3d7c22995db09a23d5202dc061005a000403480bb00b6044671c845324b639549e484d11c5d016e000806900c207a401694c308b20b349fc8cbf0132044431b82b1000201a4a3a94e12986085ca41802d0936079c02d846107ea45747f741e7a01e3fcc7dd903b242a0f3c16a852117ed016e02d819d8ae24eec805411188b2026426485210dce402a05dc06103d2014c0168069000211fc7e68e270096114c90a841305ca530c04c849b0a4215c47ea8111042e13241fa8fe30c6e016a030c1e900a600b46e0800100d207540ed8d611c4e520c22c947501321fec7ea818302ba04a47a695ab1106221c44687c100c21fb405d85f50339076e016800100d252e47bb800103aa00b40b18e5127f240d4b46881883ab06cc00080692972079a0ddc1db00a7060c0dd81d503ea07bc0f98053086e00d40168dc1266a140489387c30d9622642ae8841114e102443984e109ce15f414580b483eb014c0dd8035086e2eea0eac06903aa0b6c0fb41e7805a3dda0eac1bb036600b4a6087c50f5a014c0008f3f10e242040f54053837607540fa821303ce014c016800100d206ccb9b82a11ef63da427e815d02d2127c2268f550856005c6114213805a06cc7bf41f58002012403481e703aa06ec029802d0936060ca6087c70fd652ec0fa83d305420574bbd82171fea06ec029802d000242542b38fba83eb40ec84a8ff683ab079c0ea41eb805a06cc7af41e7993606ea0eac1bb005a00040ea9023030606cca608f690f8e42543f594bb1fdd0756034802d06c640d20ddc06903761564059802d050209ec12d8a86837702cc016828104f606ec000806928ea0a04a6194fb04b62a0c06e81ea8377079c059802d050209ec00081d51cb228ec12d81bb048e425470481771c32058c10c8b1683cf0a041a583eb079602cc016827b26e907260f984b2827b127426e411188a6079a087c2d501d502de2c980ea80bb198ca004001816e00047668069027a01749dd8571005a072416680011d9e3a7424e863d0221017602e810e83e307c443093f483930174034813d016e00b40008ecd1d9e3acc16d82e5042501761f9813d016e00b403480010936060c02e82cd1d9e3b3476885ab25124fd202ec0b7005a000402e8ed30c463a8209ec001027a08d40e4805303ea12742d58eb3031e1f2cac3423f8e9218e444d413d827a08d605b80011d9904f6000802d027a3b3a109c0011d7a359c76896610ce907c644188ad27722dcc5ee41a188f65c2a09ec06905b6000473d823f11061f940c185ab093a01a422982db0002058c0d996830a86066c6f384df0252039c2ac85390a62049c27e8995269902de01680b6821b1904ad140f184be12744668183078a04347fb40b7816e000474e821301e212740009727119a060c3e187c71006224c2a98735034253cc03482db000232b47428e6f195606cc09e8dd4834353cc74341198ab22a1a078c0b700bb03c41f9849d00d200042db8183016a01749a683171bad03c61f9849d2e4e4a2c3e140b7800207c42db80b7036602d40348001021e0b6c73d40b7830602dc034800101e20b3402e8ddc81e3098c05b80f10002017476140f1893a03c205bc5b704c61274034800106c656bc05b8de7030603c205bc06906c6127402980b70f8e1f2c449818f093a01a4000818303664fd474082db1d7103c69fa82d3112d01a603481a0800f110438b8011000e172416a80f1133e137c1c9406980d204640d98226823304641418441046a060c2c1811e80d30464034823527f20bc41ea81830872047a178c06927f20a0c220823505e2070c1bf8457080a12ac45e42f1850611041908235093a0bc40b7818308710c8622b84d085e30fcc2d582f0850701a43198119050608d42db8321016a0d02190c1c304690a0e03495db05020d6c0d98282823302cc08c406981660464190816b030601a4220858304690c860348441119a08d218cd49f2cde220a178d3012c8101a6034823504c2097c01680b302ee09ecade860107aa058c3358b2280d309841788231046a17240168503115a5aac335806885e308d4130825f005a02cc08f816305b305dc8fd42d38f964d6a141c38d0c660eaa133c4370815084e0008ece83eb00040f8c02d1d9d) (ReplayFast.packedGroup 6 0x21247fb41f581ba009a0f2c02728ea05740ef821720ea4c2c45940b788a602dc15c41dfa986009a0ecc4990e1e1cdc2a6889122ea44b4b608bdc8393218447e41858d2652220c1c56b272906060ba810680230044b1c417fad063f820b7c6e527ad055e23d82b882570884a8740cd87d622a40654089816211041138027011233941aa81e481130234113818309be009c05f808906aa0da41ae84f70376077ca3f4089811a0334113818309be02241ae812b02ae08740b5cb630141055e01380bf03ea05aa044c08d019a089c0c184df004e02fcac5808905ae129c0ab81850f26220c6d7839e82af089c0c184df043a51e208fd43f0f25042e26f947881b3193cb5540cd844e009c00d835506ba0334179808c819b0334113802700360d541ae818309ee109a066c227254a060a058c0b1044d030667d817e816302c40608183030213dc0668026818302c406040cd86ba0d5400d816e8183009c05f816b0796047c0b180d9019a0d2c0e4817b021628dc33d8027017e03048be82171ade414404c835d08662202058c227004e02fc1a58157041602c404e82488163009c0c184f706ba0d5400d804102d2137c058843f0e32076498e40b1804e02fc11680b1030305cc0c0422d830613dc1ae83f31139082e013818309ee0d741aa8783011a009c0c184f706ba0d543c1801b041607d40b492648417009c0c184f706ba082c1aa4157844e07240ab808c8393009c0e481e585e60d720e4c02708060d540dec48501210606013969f22fe0d74242835482af089c01380bf02ae05a41a5818102f6092451741818306137c013806520d644741ae8433069d055e111822d016102461ae80910386109a048c42706ba06f4048802700360d5411381810fb102460f291ed00d6055c1cf822706aa01940c181c9087e010c67e917f19ca038404884412af60f2c16a8433062a2a2a0e4c1d924e506f61ae84e9037a01ac0e482270e32505421f41c980d601c4253812f26265cf20dec35d0036009c1aa8117044e09c409788e302fa5cf2005c80d0391000e16a8161007a08b40f9812f0836000c0de873300161ebc03f441b825e1fd43fb87330f6232d400481c686db1724370400180020db220bc0010fb9105600087b2881b0004845440b80023a52204c0011be5101e0008df48803000478e43e580023c4a1f1c0011e010f660008dea8793000467143b3800233821d8c0011dd10eb60008ee48757000476d43a180023b721cec0011e3d0e4e0008cf0871b0004770438380023baa1bfc0011bd90dd60008eec86df00046f4436b80023b621b3c0011ba10d960008ede86c70004771435b80023b9a035c00100d50d5e0008f0886930004782434580023c5a1a0c0011e290c860008dee8633000477c431780023bea188c0011e350bc60008f2085b3000479742d380023caa167c0011be10ae60008f108543000477a428380023bca131c0011ded097e0008eee84b700047984235800233e2109c00119bd07de0008cd883cf000467641db800233da0cec00119e9060e0c18027033a076a014c4990051076e0ed808d03ce060c0ed81f502ce499422541f5804e02fc1d580b1073e059c01d81eb844618a20f3c027017e098407081eb03cd07c61b78d3e83d708742db8d3f09321ef43da87d10f36366a0f3c1db011905be070810b0fc605ba0edc1db03ce07ac07081c30bae047a0f5c027017e076c0f5839f03ce070c2eb82ce83d7076c225802703ce53cc40485b703b61c6443b818e83cf060c1ae41db8306009c0cec01b06aa0d720c1c027008e060c90a914108ae15c42088c8908ca11ac0ed819d0c6218dc01380bf06d215c40f3816b080a193408541e7804e02fc1b4808d007202843de88b5069210720edc027017e0da40ed80eb007202843de81e704c1076e1b480b103b6042a0f3c79b2bf253cc22f41db887e10f40eac8ef20e906ee0b381630635022601380bf083e0e7404480cd0367059c932419d80ca02fc139907a83071b44013958b008e115c2088465292904f6359801b083a191c13040278002009a095c03b0082042a081c01f002e040a08cd15b2c41018601880608223000479640f1800216acb3087d107e63c32076c0011ccd02ee0008f28816b000477f40b388fa3512053c4a30b8d022e25191ac80d318e42f1405386220bfc0a288ca805b3acc21b8ebc8053190430d400181d600b40348001297200a405381b329821f2c0298f750b562c6c04585591241014e01480a702561cdc0d9802d00d2000402994b908a602d44248f7c814f060c034800100a600a424e847f0166114c85588492792085c05385ab03e21cec7fb40a7817600b40298069000202cc22993c9009611fc20985710052029c7f940bb816a00b4034800129723dd205ac183087200a2059c183005a01a40008053297200a424e80b3016a02ec21c8f5c817701a400094c3042e00a41f9813c816b381c6ff85ab0aee0fcc02088210fa2224441f93f5081648f470540b380d2014c0b180b310920b34219931f1c6902ce059802903864032059c163030600b4014849d00d200049fa889122ea200cad596831c6e53d4a61402d80d2000402994b90052127423f93f924b6091435c866302ba00b407f85fd0ab216a40458e05173a38d2045c069000252e401481b3025602d439b8f60805b))))) (q (q (q (ReplayFast.packedGroup 6 0x15dcb0a8433033a18dc16a8e2f0b5647f4a758dfc85ab0a0432c824b07de0fac1de42cbac36201a124c01914e9081e00c8281040e55a471a423b8ab20842103c717059e089c23f82070ab2022c9fb8637086608ea103c28100320f2c38b84030aee1cbc1f583ef1859006604e8207016200641a584851c6a03e4165856b164a0922165c48529d639440e18e04858300ec0178e3485431ac4394427f8046237a13dd4911f6e142c5d7425f84be0044203412182423f8212fc0010811097667d9165022509262c684a323a214f42de800b0d6e17120f2c73703c908b611b94f71242136a105c30d00da1a7a103c00106cd079e39b863903cb2b4c55d84bf15c507762ac894083b7128ca85419d89465002086d1c32b95008e011810d033a077425b81db08b236eca1286211b91076e64a8023021a06740ed81dd096e00bc6bf8dbb294e1ef4afd80ea83bb04340ee8459089a076c0ce8d7f007607943dc94a683cb0c0c17b8301060a1eb4b5a8d95210203aa0eec023052e418a0edc023052e11ec2299062833b079c662810d0502008c25082970d2a1a44342830105ee022c23f84c50d6e2c94293874307da5bac2de872902763722086c0230d2a0c0c4158d5704fe0ecc13893c10b46355c011882b04fe0ecc13882970d220c048f2862d08d61adc3a140239662370c1818281060209e48b281e70502008c18086910e8e0a5c18182f7298a081c0ce810d05122f9c3058be2833b2e445c7860b172904366298c590c2a2f92011c3010d221d1c14b82f70ab207740ce81db0e6e008c1d9882b05020f4c1f6810c83bb1cc418086910e8e07740f241f582ce32420f2c5591b9107765978559052e0c0417b82cb05020f4c1f6810d1b0e07740f284e91a424a5c64f803503ea334cb968585025206046ba41f5894611fc5c2827683cb361c1e982970d221a146108c1d183e1d34394872d153256f466941dd9b0e0a5c34886970a3e04ec384938315321dfc66941d588f65c7205bc12f2e59008e14b827f00460f4c05b41bd88a60ae20cac43308a610320c9c013089505863da844b1b5e06c2070c1c1092a038209bc4490b020e8c982412b8cba0af2087c2a12cc2097a07cc48529d606f4058c001090a02c4251955b08a6578c85540b1805202c492d8261090a03e4923857125aa10cc00d8029043603ac09b88050c22112a07cc00105e6496c014834b0c32080c0028a55021e109a014c019009655dc01440bd817a1a7c0a381dd005500a600c8441215600a400084410032128c242971c814f0efc15a40298bde556a00cc001090a172400c85c1014e110425186ab01f217fc6288245032a15ac0148fc081f30b0400c40a78b821214123871f058217fa00cd5bd01f2006423880a71f8252e435c957502ba10cc7f3931f1ea5029e2de8281014e080c3b1890b1fea227407540a78002530c2f280a681ff3814abd8e348033006407cc441090a425404840f780e20ca2014cff701d600a47fa4019890a0004251847900320004251916f029651d200cc4850002128cade806b04061d8c00c84c70cbe0fac2f64019800212142518479003256f40358763040603dcb53865f1fee080c3b180f72d4e450c7e083eb29d603e439b83d316f903e67aa8e2f1fd603fc7cb40f79f8212fc2ac85270e7e0fac7fb86d70c823fd2035c001094612141228663212217ec2fe855921e90066ade80010b2a15b42198589090a14dca75852904061d8c7a98af92af638a2005c6b70ac2168c2e540018326002c000835680170064005806b0007114c2b64001803215ec07b8161032603e406d800307060f640008319025e56ac27483fe80070f2c07b816101f2000c1b783752b5604bc871400381f203dc01e82d500060c840f9841b0255000e07b80f909d2000c1674193803215ac123859f0e4e163c25a84850b7a11e4a11951b0ce2159437940ff82c613a4ad588870f5a1f5403040f980160b4c005939300d7006c03540f786c603e400cc2d30017002c92d93f9032600640e183208033002c92d82b9032604bc0ea80270016198c92d93f929720914301848509d22c9437c801901fe17e407b85590df6534435f911515f5064e0c9802683ab009c9e4800b83ca03ac0ea80b50c0609ec00581df03e608641018b5a83cb097405a41d58016077c167400b804e002c22c802708fe53ac07580270016091c31a81d50cbe5c220eac0b50c0609ec12383eb078a0d5c12e8bdb05aa0d8a005c0b501d6091c00540b78c8230ca005c25d29e6427c167800b06ad01a6013801181d6004405b82310b9207542b888bd0815018601e81f3025e4d040304011816a16aca5c81e500220d94aed90ab0742085cadc873b088e0e32008c1e50022576c15c401186ae16ac03480eb03ca07d4097949f1106221c00887d5196907d619095db2156105c10b84530e750796075871d032752e41b140fdad320a6206cc57707e6126438b80fc816f10cc05b406981b2009c23f8069032607940fa95df06d64bd41d541f5832601a401381df042e51d42d5817307560e8431e915c83cb064c013947502e60d920c9c069004e51d40e1831903260792034c02708b2077c2e4824129722124205836306ae03ac034811083cb05dc1a440d9804e115445e857128e2137c013947502ba077c10b85ab01b207940fa873b1f82) (q (ReplayFast.packedGroup 6 0x1b9c26f80dd071a505402540dd804e1b9c26f948301da04840d0406181ba009c03082a32b26009c223809d005e15b40b38369014a1eec84b816b02fe0f8a0b5c09d00f2073a030c0270546111c076800128e25a1c26f816b04b60eb41f18163025e59c43f387e9010e1eb4030828282d7009c23d82a3094203b4000844728e22afc35f84f92d0e01e410192170b3210b42148511016a5a645c98af10e1e04bc1d840dd806e009c1c684530546058c09782f101ba03b400094712d0e100426f8653062d037617881630062009c23d94152476137c387840f0dfa100201bc02708a600dc151816b09be124c1fa80dd034203b4000968707c63f841d5816309ca4c6a0d0c027034254fca0a83aa8343002c0c7c02f023d037626f80dd02435054a3c822f06d5037601382a3031e03b2025c027094203b4aad857108f60a8c27a800109f2012c22985c728ea077c7dc863729f6148428f80991dae15d417c80dd056a03bc090825a831f044400080bb09260fd4444403782d6137c0c780ed004e0034a3a815d0002124c1fa803705b213942a1418f89be063ca0a836a831f137c0e6416b804e1b9c006816b09260fd420c802708f60a8c22983b1081e51c42b880ed0dfa0dac1d6823d0e1e12c20b5c0270dce11ec1518453081e51c4076800b08321bf40af80312476044438780ba82af28d41b1411d86320dd40d98340821f0ad409d410b868a50941f240f186222c9c15c40e782ae130201cc3f7005e1e442679478801b0b4c07385ab007203b4005802f093203c447f82370c7a415c3de87b50f7e1c5438588b5117e5984975818f0bba185c1fc800d07ee042c0fb857e821723fc3de87f7046e4554087928081e3002c169803901da039c9c380ed021602d40788026821f1e8c0d740f181da043c3da849901e250641a285590cca055cb7a410f8f76425c07687b52cc20b6c087838d03425a141d8410f88a603b42d587b525d60fdc00683f90f76425cb3087bd0fee22d40b69683023a137c2758baf0ae2043c11e958f0bc21c2c0b582350f4649e40d7c853075d05ae0d08310821f043c0d08262823b5054076410b8b561264085818e81cf02ec013800b05a600e407680e7257a0c42085c7bf270d039e0738447093e004caba80b481cf2cb415c4069842e05aa01ec6130c0e429a01cc2d3006f000403480ba8017074c01b816725e2028c3dd9097001605d408e40198946030c26591cf04e602f2005c1d30072059c978800b0032213201bce0501ce00f42d881d302ce089c13d8e3525e2042c01b91b10f7a114c5d78571228e07140738039035e389a0e2c8b520ea57d470c403d81ce074c978803d1c2a381201ec27b1c6a089c01e82a31c1500f6113827b1c6a0a8c07381d325e246c43de822704f638d408580391fc2114c5d78571007a386a073c22704f638d40e992f1021600e40058e251c0e05b48d880370f7a1eec22987f70fd6425c5d787930ae2385c93281a7038a395407382a30c4909ee70281d325e23e7208ec167001604742a2426b89321f6a12fc2fd2cca17ca085c1d325e2042a124c647236508e633f971a8073002c727801900723782103c2072ab900e616782270072536c72884990472557471a82c107e6150211cc2cf044e00e4a6d8e510cca081c729826b1c69081e9e0847b051a111c13d8b10807303ac00c8de11c7e124c1fa8167007223120f5c3e10c3905962e080d88017002c07540e58b721c94121894307c20b8c6a785c1040a0cec8fb400b80323784167800b01ca06cc71140e5844e002c23e80390cc6420c0b3845303d638d2005c00b1c4600e4072816506fe101c12185bb0e1252020b2c227040e3942005c2270502002c72840e5844e0b3c25180e51c6a2d5c1038e5103a605949328e22840f165400541d380323782072c0191bc208e40728e232e5e1564b838e5281cb0a04005816501c903fe24c93f481cb4994728400b859e163425a85bd0ad611f47118019164a474435b86f50b1e17dc00585790d86080c6f0816714810366251847880bb074c0c683b7018d006600c8e2301b2393c113820709460394a5c805d086603fa072c0d90162393a06cc2070032036485580e504be090412482691ca254a471f425f8032039471385ab01b2081c11390ab042e012ca018177049206bc8ae40e581b2081c11390ab042e006407286370cba19643ff8e1f1fc216c4387860e81cb081c11380d909061a2a06cc0191c46081c00c822701b24f2412440d9844e52e40728e3506961bfc06c81c30829039611382071c6a006423f80e504be40fc16594eb1bf50b2e00c820704920c24706425f803238d400b8e2308fe081c05682170032039412494b92aa610cc58c8415007e5a342d888b0849324fc7e040e5840e00640728e0d207e0904a6340e588fe081c25485770156005c06282552c06200484f8433115a039483140ab88fe05dc055420780320004204802707b2097c23f836f0cba554c2198225034e081c71a857716322004846841704aa1b22103c019004e0f6412f847f2b2d006607580191c9e081c3958248807b57e401e8e04849338d40208577049210cc16542499c6a089c23f82072bbe0b3c25184c304920b542748e0485ab15dc1189339108e22d46b492211c1509262ac8226840f0b3c118822708fe006410382491c6a) (ReplayFast.packedGroup 6 0x8a403540cb862642bc3728700816b000425185b90cba536c13880c72a9e168c34685c32b3d029600084a303a9020e293813a80db005c00f817527c101ae12882ba80d3059c759406783ca40d200ec00100da062c06140158002128c23e866300ce005412195752e5e16e405f80230a2614742ce8069040a0bfc1ee832d253a35cc00e814b02a20e42034c00100c2128c2dc866308fa2c94b9795750a52114c28e802300ce00540348243279210cc05f800b03320afc8e780830e120e1c1c0810700d6455c65c406b80d6365a041c60d0bf101ae68c8a211b05005600080dd00ce062c0be8061094655d4b97866308fa16542dc80bf0016008c59285130a3a114c2ac85290a4e167405a80832cae032c03585a9253e005406f95b704aa029400094b909465cbcaba851d0a52032c2ca855908a610cc0728001005252e4b978559094655d4219957b0e263de2072c07700be4c7c7bb40df8bd217ac36240a581ce00d407582ef014a1ef43cd921c802b0004251847d0b2a0d0c05f800b01d63fec8068fe7201600cc1fa805909261b6c39b8221034e4fd475988912972091400a8f5b15ea037c5e0406b8002019cb9784a32aea147429480bf0b72018423e866308a615642938595016a062c06e80832cae032c0118313066605f4219800b01b201ac0a581070a1e0394759900d0b0a3f9a072c0e501cf3b447548ecf0e26017a072c0eb05de094c2b8813481bb000423e853d02c9020e00084a308fa1654b9785590686198caba852704ee020a02fc49900be1512065c15d0d72041c5a340838002019c251847d2e5e55d422985590b2a14a428e80cb0e12437c04180d900d6052c0838b4700ed020e00084a32e5e15647fb847d00ba020a03bd03900ee4032065c0012e5e15647fb80670316128c2dc802300c211f4331957508a6149c05a83130a2614742ce805d0866037494f80cb0d820b7c2fc8f79201a085c122835881971b142f480ca81bb0004b978559094611f4331957508a610cc03585f70ae202ee76895dd201902d617f867d0d0e0fa439680b4810707fc2f5820880cf000403084a308fa030c00f806700ba054c0ad84770a7a0004251815d0186005c986801f2aea10ccb97866308fa147422985590a52149c0bd810916924f0c2fe85f7021e085c2b8869b1da1019e00084a308fa198c061806901ba02fc0058067005e090c028801f119e55d421980bb0bfa348c2fc85a906e205542b881e902ba114c04192b90f52554480040bb8002128c33180c32aea02fc0058067005e090c028801f086602ec15f81e9010638443d540dd8002128c23e85950cc6030c0348343003e031c06e82431a4617e41b895c1054e04ea06ec001094611f42ca8663018601a41a195752e5e007c05d80d78a4e09da05dc373065502d60878dcc80d300042ca80bf01c9019e00084a32aea114c00084a30186005c986957508665cbc28e85292b7e3accabd8e7a80c30004251826d031a031a025c02f10b100fe14287b4807740243ec8f74806f000423f9403170e02ba013c00104e204aa008c00104e21974317400d80020f542da834680030004013800d297203b2006c0110222000401382db057200ec01b80bb08fa0034169856b0b7a00fc0b3923b0b0a1c24a848356807f02d401f800b0002009c16d82b90022044401b80bb001a0b4c11983570ad611f401d83d3023e5cb426f8b250252035a01fc001004e0b6c15c80b50022044411983570076011409f8597023d00360088111001a148c05a400d804e180c0068459000204fc01b80bb05b60ae41f9801102220e4c01186632aea026488e80eb091207ec0fe80670db60c4c1ab83d704861e5415d4037802204443878001004e0b6c54c82b88023004401385590176162432f970900190046013855900020b6c0118011050252e4166866501da002c006819501e2059c9c387bb212e527c2a283570e1207aa008c027006e03b4008847f0ab244f41694037804e00dc22c80010ab20b6c01f811d004e128432c80e6807f00ec013803708b2000409f80b5270a08dc3de88130c42522c04c863703d2053414c4037804e00343108433037a228c0754001806e0ae4000815701d90006030804b06c600fc3248001080213a4013847f2d0e489c18b82f10e1e191c08c8bdc807f009c00083f3092600fca3a815d2932220c99b80ba807f124c274803f0016480441f80012d2a02ea030c027089a012c01b80612d0e01a4076406180c203b401b806982ae0ae2030c027089a012c01b800108fe520c913800b057202d41b180bb022213a408a404b806e012c1b182b9001a018407680dd004e198c23e816d007e13a422c9575091201a45ce40dd881635a2030c027001a0004a3a815d08162062025c037004e012c030836506b60eb424c80110b5607d40764061801a01e4013845900c20f24109834106320f940b1801101da042c11b923323621564a3c87150e161ed427196392cc20fe44e38855077101860068027146a03b4a41947502ba5264441961f07e60b641ce8493266d012e00080ed006e012c1b2835b03e20eaa025c00101da012c1a08319229a1ef43da879b1c7616dc176821d2411012e0008a3501d900de01b802700960034172839d00c203b40008011080101861c68027001a4a94373404b806e009c030800b2a7e))) (q (ReplayFast.packedGroup 6 0x1841898aff028205cca7580d50eb211a495d913b0776410a030c35d083a1b746b48426800f004407c90b326fa576c0ae800680b70004008803f01f20a0459880bf207e536c8e8827111d64e3cadb91cf057a090419c832d0882019c030805b0361018622d8b3d00c1019e0b9810280c30fbc1ae841d0dba2fec60d836106be43bc213405b80020fd48e891cf0dca05f425480f92166120c1cd814b0f0e11e439a85a90926373a01fc001018212bc1f8841e806f064400040078c321104213841d089603ac00391128057000405f826d07b65bea00ac001002200542dc40278022007400ac46529d60242008c001007e128c00e801500c202fc008847f29724f2403382b51f4a1cbc01581450672445419e802700b614a4290940128e200dc0ae80ef00ed016e000801108fe019c02d808a80cf0774000402b8002128c008847f2792017401f801d002a01842dc8281056a3e94397802b00ce113402d84c7016a149c2d280692d1a17446308c1118ca319c30583a90de21d44246406980020184251801108fe005400e93c90056556c0338433016a00fc7d282b529720e9c03b81e72015016e00080112792128c23f803f0c6e00dc02d815d029603642d484ad1f4a45cc2ef40678002004400a84a327921cbc01f8fa508fe0174a5c9553280218dc01b815d00b6052c06c85a904720bac03382170562177c459909703fe0692033c4ad14fd016e00084a30186031c00b82a520a900ae00084a32972008c2dc83ef2532084422990ab014a0adca3882b1055e485c19f96b680230004008805b04fa145c28584a3003a16e4011806119f60c4ca6d93c11626019c01f8015040e168485486810d1a1ca401580bb1f4a09448e48069179900ae0008067002a016c58994db094616e42d086810d1a1ca42268021040e004413e8517119e33ec038803f00d6359c01540bb85ba0602035cfa507f500ae00084a3003a16e40118061062602fc00583dd009e00ac0a3814f111e033a02dc01100ce00fc030805b016a01ac293851f0a560cec19880e5030203c40ae80bb01da037c759931f1cf502ee00080670022016c03080b500d6149c28f852b06760cc4072818101e2057401f80bf001603b405d802d0e1e15140739099020903b623d80a5024618dc2b880ec81e3000405f800b1ace033e51c80cf14590396000805b00d60cc437180110a56147c033803f002a128c05f800b1f4a1cbc1fd80d528e604240ae801701860524128853f1d522ec4025406b8002004403584bd097e18dc0308067016a00fc25180e505b6359c07580ed0ae2104c5d7801709be031412a80f10a92222c3cd960281e31c3c2ec94791da103b62d880eb01da1c3c8b985da81db3b4481c96bd1ef10396033803f002a02ec38780e500d303acb4696c500d208f491940e5807e019c05d870f00b6005407283ef01d9039601f8067017601ac03080b50e8a039487080ee81cb00fc03380bb0e1e018405a874501ca30b4633875318c90396000803f00ce02ec008806b097a12fc31b805b0946007400a86d509f2142435d80eb0a6a05046b3822516f501ae0308067016a1d1402d803f002a029403580bb0e1e039413b80ed87ba5b1a072c27707ba1cbc23a85d50c72402c76797071fe902ee00080bf00164084806977d1da101ae05283ee80b70004251801d00c216e40118313007e016c052807a80b700040308067002a128c00e85b92192008c189867d0e521b3c3a1805b0556117202dc001007e019c00884a3003a16e40118061062602d425f807b05b612f42658017238a104c26f85711b8a37346b3805a80230004035863700c2019c0088745042200fc00a80bb162609f422693c10b224f4c27e8255054a0aac340868d0e5203947688ecf1d661c3c0ec8c3a81cb03941f980ed0aae09ac81c40ed847a03aa072cabd201902ee000803f0422019c00880bf0016039401680bb01cf5b5421b96c3203d039600084a3003a16e40118061007e084403d831300d618dc03380110e8a005406f8ed11d9e3acc387957b0b561cdc73d88bb18be0504036872e81bf000405f80f5017704147fd95bb201501ee00080bf001633ec6c18d972efa3322035c001042200fc264843300d6360c07a8cc880d700040338011099210cc108803f002a01ac7d2807b01ea403411f900a80f73e94768823f1d9d01ae000801509460074033821100c200443a284c9086616e4011831307ba11b4b1a80ba8023000432e94db0021019e00080230946007400a80610b7219942ac806700d6032a033c67d0d0e1e346848db2807f000401184a3003a005403085b9017e002c01f86650ab236fc04583131d9a05bc3848444807f005401f94b927923dd47f980eb206e0f3c389822100f500fe000801500c202fc005803f0c6e197481b8ecd0e8a037c60c901d206a126439b8ecd00ce4e1c3da8add10c219ba06fc001002a197481a80bf0016081c5969008807f000401184a3002a01842dc803f04fa1134a80850d2782536c28a951d206e3b3400080bf001600bc13b858507ba3fca01fc01500c202d400080a5017e002c0ed90371d9a402480e9035035a12649c3803f00cd004600084a3098e11ac03085b904e218c4b6d801080d700042ac84a30cca131c23584690046007400a80610b7240fc1389423003e0c4c857816f0576) (q (ReplayFast.packedGroup 6 0x14c075823d025e057cb4c80030ae201ac23083f50bc2451c05087090c6e04848a4819b034605f41e1875b01921b640954189a296030a00cc0030ae244e40754007825e019c12440018002001c00c40bd800e02f400040f7800e03dc000405d80ba00020c3c00706d9060614e800082ff001c34f800082e72c4c000416f833a00020b6c25d000102ce05980008117022c00040e9800e03a2079c00701e50596003846682c3001c884415b800e18fa069c0d30001055e00381d082ab001c0d4413d800e04f2002c0070009054e00383c482a309f4000414f800e464a0a6c00706d1052640d8000828f16340004141a7ca0002098d0a1000104ae0038fe08247001c7c5411b82360002090cd1b0001047e4748000823b35e40004119a8be000208bd2e500010456003964d000104460008007022d043e67d80008217473c000410791c60002082d4c50001040e9fb800081eb4f0400040f1800e53ea076d4ab0001039e8e8800081cb228400040c5818a0002071c0070cd10326064800080df01bc00040df8952000206cc0071fb90336003866c8197001c7ef40c7800e356a061c0071e9103060038278817f09d400040bb800e0faa05ac00707d902c60038fc88153001c13040a7800e093a052c007049502860038fd0813f001c100406580ca000204ec00704050246063800080f7030c00040778996000203ac0071d4101ce0038e9c80e3129c000406b89460002034c0710001019e019880f10221fc4aac4063800e4eac8a68f3280c3287c550807d14b1016e00390b3215602c4ad9401188aa0042025c2171ae6012a029c0072d323f72025c0071759011e0008007041500fe000806f03ae132a015c00705f60c1c1f6402780020d4c05380c680070004003847b08a62ebc25184f5004e0a8c00184f909be104c00b955b2776002c1b4824d0056048c26580a70a96012a015c0070002114c9dd802708f60b6caad8baf0826005c27a84f10546000c1b4824d008e128c27c90590046014c8c680d90002001c8c68203052219c4a55856f219a0324015814b007e4a4c5a380cd0ec62c1a023c001094613e426f800b0982147c14882b50096095c0238bd5179e174c5ec40038006009a025c18f1da1011ea3c8ecc807f001c1cb95a5073100ae15981512dfa1a62013c001000e114c23d84a3098a08ec3348001000e114c5d78211004e128c23d84c50826005c26584f109ea416401190cd0b7e037434c830f0d3d0086003824c802b001c75140118002011c032847b0dce4fdc2908092801b236c00040078022001c046800d0022083c0008011002a02fc005802f0b0a1102003c00100220054220800d017e002c07c802126fa42cc30c872f0ab600ac38b8427025e001c58080e311d500ae1ef840507aa1c4c3744021802203e400a8441001a00ac39780208057004407c841c80431c5c1f786dd15ad0056000802104b20052010c0010022008400a826915fe00aa00ac011002a023201bc8cf0001005600080150022006c05f800b001a059c107802f013e1eec84b96830839009e000851d279d0056000809d001a004405f800b0ab6009c3338015006e061c39b845f0e1e1112013c001002200342ad803f013a02fc0058027091e0d7425784810b6e088c09881c1270e1cdc25387b5068627dc975403f813a004400680210ab600fc000801119f6129c1408b31017e002c121802706ba11240dc84810a0a059c03982a92696012a01fc00d0022199c00a8037030e1cdc2254037ac3a1072010c01100c10056000800d002209942da83de801b004400a808d002200341ae8021083a009e00083f3002202fc005801b270e1ed4176844a8043003400a8001002217242438281166202fc03d808d01d60d7411e80f5012216d4a3c837708662cf422584df088201c403a82710522195c09c80ba801b00540088037001a02340d883f50926018a006c001002a004401b8021004e0034138803f05022cc40dc807511c613f42838657215e05f4372808d000208ac05f800b005e02843da886102ce48cc2a887092c1900de006801104dd0086013800d0022006c00a84330892107401b822b004100de008808c804300043018011017e002c010916d0f6a1eec4259097006e0704aa880590926108c2d483fc806f212c01781ed041a110c0d88167023e1514aa880590926108c2108715099a0a2a010c001002202fc005822b22da1ee43d691d303610036000801500ce00dc2538071089200841648001002200540068189017e002c017874902ce45343de87b50f761e6c430909700b6117c08f8545093202dc27586df0b6e0bb415682550429016e02d8000806f0004008803680cf00040088027007e00541408b31017e002c0338069011a05849c340698002120425384490372141428583a5081d019e0008011004e00fc24082811662018425384490372346c283850505520e94943840f119e14f491f818d0b36032a030c44b000212bc0d8403780b600da013c6610cb6005401380010022016e2da844a804f004421e800108be126405f800b006e4e1c0dc88cf0f6a13f40be8ab2802b005432d8007002a196c008802700570d7421381c30895009e000801101f202fc024817301520a941f793c1006e116c59e86dd1561005600880f905022cc401f805b000e009c00a90af0056) (ReplayFast.packedGroup 6 0x23c035802708fa029a021c7490176010c5a3817b0249010e3a480bb011e01cc17380cd0012023c021807108fe01ac01483cd00ba5a6445b40738e9201ca04ac11b067201e2021c043012902ce87c80b30e5d055e33e86870e5102fe1e080bf01210536a8c81bf012104f65518ad30e9e2b42092ca47146e1d3c5224113848e0022022c15d02b1002e09280450015033601f833b013d028604780a11502044c53887550e9e1d4c53d8a7f14ee29f4826852b097e0332089c0a11502023c0358749014a020c19a8337019a29f43a88a7b097e29da050c08f00d61d24013808f014229ec25e8a768143023c23e80a114e21d743ad8a7d022629fa050c08f00d61d2405080a5066a033425c8a76819b285c5288a7300fa0262064c0130191023e0448749027a033404740b585fe0c2c05a414b870e02ea0a3c0091d9905161a580710106029419b837d070a28545138a1b145207ccb764123815e285a07bc131020902f604680031d6502b6b4c81f8815701ac03b807b0086500c05e814b028d02960a480b481070524041409ba7a6038c0c284ec811716dc01a80af1d9a18f48ee40878c7a191c81c4041886e00b4009901e806300fca98400980761074057803b0082034c044811106ba02a407b9699012600242208177006204441ae808702c62baa043c5210a5251c2018c08901525a640498163161d002601883cb053e203c40880870f5a021403f8433001251c426f894a8083022409780d28077029401d847f000601ac07080410d6e02ac04980712d320fbc28d803307de5a640498f5b15f2298408d8079066a231cb1a40418006038401d847f015e02b40b7808b086604c42ac80710a1e03ac04d8041024502b600180af0c6e038c2ac8143020601c42878433013716c48ee809b01d5029605780a520aa010c03896990126294201dc0ad028a3fcc03883cb08fe000ca75814d1eba055c05d970b035a00ea0abcaa30ab21cbc7be82c31555053623f94eb00d6007402e812f029a01e419a832f014a08220a6c0af014a285a056c47f008602b40a280a4812b04c404a4145828a02ae02180aa828b01c4070806b02ee3dd409781631426046c03c83392d3228b2057c0af083a087c05440af829a085c82a804300e2087c0a6821720aa010c038847f015e086c3ba41438262040a0a0c32d2a6104fe00e80e7062504ee17d82f9018104de03580650189027604a8b4d001501e603c8144809f01e4027409380f20272005c0930015025604a800a81330264005413188b2002a092c13f001503b60a1800a8087010c0054045808a002a032c0650015018e0b38062801f126400740b981da02e2003c007021d04860b39232822b06d401940f3800a03ca047c08f00e1044e3b08fbe821f01ac263410580d61312049c06501250256032809481ef061c05440e1824a001206ec1310009034e002842681a300141ea40c9800a0d1a063c0050635030e00283508163001417a4041900208942bb81a7211a01042d88a250512172408880710016095408240a1876a020e19980b480e3013407a8255015200cc0a88173089a01c42b681410c42187c313847f02565404010814d0a2a152c38480eb158e0362039c0bb01dd01c602680a900cf113408a404d8152019ca5c804c80cf019c039404d809a030a033c0a1009a01640198437006a0fcc9c381670f6a1ee43dd83e72b1a4ae442587ad212e13842739677128a0c9409684932aa215140db855f0b9e1bb40d580d080c74e1c3dd90970f6a19ccaa8405b9d565474048404d8066028421b957b006702c400180a8802b15ac2cf4005800a00cc00a800502220d7407a81570e9203a40aa861f08920482019c16508390016054801b000a06c4044801980e201e4b4c809d01ee04542898a5e802b06c4002c0a900320054241924709ee14cc219805b02f21e2c10b808900b200143d587d2800b022403c80050032005424192470ae2013402c83f50fe203ac01992df0f31016e00c870d002900661ae811101f200560468089083200bc054801506ba044493b801b270a1efc0704015811202a40b580a90112016496a80eb08664a02008c5590f11001e03580830989000e02d8003003201ca001c00308f601ac0118453000e0054008810f024204dc2e0816c8023016c00c8ebd0022002c00c805b05b639ec097806b08a600549358ed10c8a5a6402c807f0f5e1fac6b39670802b0044005801900b60b6c00380151cf604bcb4c80030ae203ac75e8ecf1d9a016411881c725fe1eaa00ac0032172001c16d84530046016c008800b2d32027400c8121023215948a485a121520c7c97682fb2d720b1408382d102c2038c09d8e81002a0e2a003c01900b6001c06982a305b6114c011801100165a64001857100d603ac73d8ed11d7a04bc08c85870a0a019c12483a51d99001e15182db00b6004400596990032000c2b8841900c63b340758e7b1da208c4003406385461bf4001405382a602ec52c401985b60044005802f00325a6402981890f6a031c598800308f601ac06e8113026e16a4aa880a080a7004400580192d32014c03187bb212e1fac3de88b50f6a030c0af80c909be063a0afc011001610cc223936f0141032600c80110016014c23d8411002e03240af80190022002cb4c847b2d0658e4095922701950326008800b0032)))) (q (q (ReplayFast.packedGroup 6 0x10c32c865f00e20f2c00580710006007c76780671d6600b40454031800e002c02186590cbe01c41e58559000601ac01880c501ea014400f804500923acc767802d07e600d42d5849926760202024c02f11fe1ee43d6807f050e2a1a00fc00b0006038400f4045a01236f46dc901d002a3b32018c045000e002c2ac8a8700621a92022c1290086197c003800b00060f0c3728045067e0b7403883cb003d0116372800700160cb403880070ab2036c1e58acf008a2a3a021c0070016024c021404580020c72021c00700165b7c026855914be0a4c566403b81ca1462011c70b0a8900460a885050ab2008c32c80b8800f00ec00880070086000c6b380451cf604bc3ec8433005a188408c80371d9e13f40be9364808b001c01d801100e2010c0228047946a345c68980151ec9011601d806b00d205cc22680f503c618840bf404380e2000c2ac803f1d663d6c804812f046e010c7fd803702fa19e2021c07100063acc2ac803f20123d6c9b784330c4208b4805403f88fa197c0874007802201c41e58006803f3fcc038809307de5a64b488a608023019400880ab0011004601d801108fa007a008c06b00ca01ec01d83c30ab204c42648011024e1dc4025802114ed004609b806b026200ec032811d0ab2132400e80230c4200fc0768d0d02e631f400183ef01d600442978683015e00841748a78802300ec09b806b0262019403d85590992188401f80ed18fa000c1f780eb1ace0f0c27d8f95273e04d4008817b071e02bc53c403f8262132409b800300de31f419d809b0a7205cc12f403b800204ac1e5803b007e0024020c0011da100fe00080291da100ee01d8001146a3de201dc003022900ae000900c804f15ac0044025832602a200fc65f01ed005e0869676802b4e1c3dc8843031e00bc270927700c6099a003c02900110006047806b0002085c00380af08fa005400f8065026e04740a7801700de14ac0a14017811e007c00b8136803f01c43a4808f000202bc23e8027000e01ac00f8083004a02b200fc0710e92023c00080af08fa009c00380ef027a149c29580932d320184533874f14d1005e0038001042e023c0358749015e11f400a80270276029407740078002023c001806b002e001c015806500f605f400f803b02ce025c9ec403b803e000400b808f005602bc384803f026215b401d8e90807f007c10c8000803f000400b80af011e00ac384803f003e04c42b6403f800202bc0b3808f00d6019403d817d026215b401f402b811e01ac00080af08fa1aac3a48027042e00ac191856b0b7a1bcc2c78b250c0900ae000801700e20f4c0478003000e085c03587490082052405d802b014a020c0a5833502fe03040368d6703c1010604780710e920004057847d004e000c551805d00ce18dc020919e802f023c0358001015e11f435582170e924154ae18029002e052c5a4834b00ee49ec147403f80be032a01dc08f00d6019403d817d0a4a072407f401f8e12023c035807100ea0194005807b02b605f402f400780665ddc07540018142023c3a4803b08fa009c00080070be20172003c0010e92023c01d847d004e007c00384bf027900063a4808f007611f40138001001601c4050806b0106009402180ac8077002401080a0804f01ac013401f80020284047806b0e92007c23f80dd02de42c401f80fb020200ec2b685e5119211e4023853509b2142201dc01f0076023a01fc08f003e11fc081874900d6009c00080d5014205bc08990f901760124077852b0a3e042200fc08f000202840358749003e0094022803f0a5604f402784c8807f0004047806b001601c400f8749004a00fa02dc81301f9013e35885f110f501163a4808f000202840358044803f023c00080a100d61d2400f8045804e016c23e80bf0e86501c053401f81421d2400f804304ee17c40104043870a02ea00fc08f0002002c050802300d61d241a680ef029202ec01580b5010604e402781f8801704c400540018142010c089808f00d61d240228001003e028402181130e9203bc0788d672ec901be0988098809f01f40a28a2a8003007c0508043011e01ac3a486cf004a01cc048809f027a04942958527000204740328071007f033404e4001811e01ac089801d0046000c189806f007e02640278000813f01cc3a4808f00d61b3c011809e812301cc367808f004601ac3a48091013f016c05f813e8123023c03580730e92009400f813d0a56149c0488099007e027a048c08f00d6010c00e815d00e61d2401286cf003e008c059803f0282042c1898395076e0242059c071011e1d240358025003e04f4293852b013901ce3a4808f00d6009400f8073027a149c19d833d0132023c038874900d6009404ec3d300c101ce3a4808f00d602840218113008b009c23e8020804b0cdc052401f808602841bd838f070a044c047806b0e920534039801f1ace5b3a00fc749011e01ac0a6846908fa055c04e80030ffa12f425d9159019a0a84346801f02360cf403c401f819e14c4022801f004a01dc9e98172813b023c011806b00ca04dc098807b29be0272039c08f00d61aac3a480a100860e140a6805d0be20a841c784250226359a02ec08f00ba043a021c0a1011e01ac3a480bb008602cc87c872f08fa053402ec0d70209010e047806b0e92010c02e847f004d017602187490142) (q (ReplayFast.packedGroup 5 0x960008faa80470004749401f80023d02006c00d00f50076226800680371564003400f828e003c20c804d003636f46dc8014801f40740008007000a09fc0a3800f206e19642268559244e11ac0c7972d0076137c09484ec801f00140a3801b07e640d4007849901b236f46dc95cb02ce063c3de87b50fa24ae427384e1102604cc2d9400f800e00140a884fd028e006c24c80d92b965cb400787bd0f6a01f440988610302153a00dd0090007000c003400d80d6001e044800701f20234003801b0049001e000815501d2009c0468005011202dc0694005800e001407c808d000e02a4002801b011203240038089031e001c044812f270e1ee43d6802f0152001426f84e906ba1204b4c809300fe021457c80590866103c52f8571001a0c9c0e040058002001c1078001000e001406f80e8800b008c00f800701120024002801d00f20cbc04a80af00420004003808901520f2c53e8a6d2c4a2942011c001000e00740aa82970d9e1b9407480e7022e042c08f401f8002007c00380a9079611040aa8023071e1ddc0578a768047000400f8007015200240aa863702220224018812f025a03440638237004651e43b58acf2a6a1a840164023800e02240978009018e008c00f40318002001c05483cb08820f1c1e88a2714521a7436388d71052547c50e83790245008e000800701124e1c3dd90970f6a02a41e584410012055431b803d02220f1c1e8812f025a034411b802328f21514353802d0d8e29f44968ae7071258e454a87390f02015a016c007018602c404493870f7a204c3da80a9078e0f4446b88d9103e015487e81cb007213ba00fc001000e00240aa803d005a007c3be876b0eee00c201ec007000a06ea018c001000e02a40048089078e0f444828a132e4a291c522812f11ae0344063912b01e6136c9df402d800e022405483cb000a025408d8a2d00f207cc372832f02e1007e51181971479004e0009020800f000400f8003201a03ac000802d000e002c018801f02a6004c09592772041004e0708041000204ac0058003088a1c2401e8fa1202207cc23e8013008a404a009c001002604aa01ec00b088a1c2401793850f6a03ac00083f302a213f4095800b03e600f4021903708fa01160c185712271010e0009038807b21849758499007a1532018c001003e001c005802d006204ac47f87bd0fee08dc00185c9022a03acb1a8c4e80630004b4c812a805b0004003801f02a60384768401f800e002c021865f00e20f2c00f8ff3005a0384766402d8006010c32f801f201219643f19034803f00c412a80070016010c0388637003e002c11b88ff00b61ef200fc0070016) (ReplayFast.packedGroup 4 0x5400e800f0b9200c402080e300ad00c602d8591001e00c42398ece8063010c0284015802a00c40074029802a003c014803191fe059c3de8813005a095402481068053005400785c90012014c2d8915c802b003c2e4863d002a05740b4816702c600a4004805280533b3c7bb80432161005631b8015006e00aa00ac637001e007402b863d007e005476780870052448c00d8717000a3ddc0278ff502fa11a4b804015807e18dc00e8057001e00c4002817d020e0954025871700a623fc95187bd00fa0052029c01d00820044754404b801e16c4b81403f8c6e003c00e80570ba600dc0908040806f007402a402982423b3a013c00f0b92002200ac813004d004e8528026801f00a40078071001600fc02095cb02ce1eec3f58015002600dc024c17d00090056014803f00e2003c00580410092012c00a403f801e002c0154029801e00a4038834b2d32024c029800b803600fa003c00b000d00460088006807f00fc00340618156001a02fc137000d0176098800680b705cc003405782de001a001c00318ed0156a45800680a35c2c0034001800204aa027d6f5000d0016002819e809700046e340498002372a022c0011da9010e23f8006807b000c1f7403b80063fea01cc0011d0100c600281a28057000c015402d800a0a6a013c0050529))) (q (q (ReplayFast.packedGroup 3 0x5ea23802a801b05f4006401584aa0052006c01100190056007805e80230194007c01500560044026800f003223fc3de802f002a005cafd80248033003c2e48009008200560138019002a02f200cc011009a003c47f87b5002a1f3401d40158036004400785c90012005475e8017801e00444d6804c802b00d4008804d001e23fc3da87b91086005400b8267240207bc27083f3006a016416384371096003c24995510a5a523a00ac011009a003c47f87bb212e17240b38047293e3fb40ba803d2d1a2cfa008c071002a007400787e70f6e23fc8ba85c9001200640208011001e527c7544015802a12b400740158052) (ReplayFast.packedGroup 2 0x2600580070011002e05e8001000e0084057801b007a50c45e140078016000600780110026000403080408003003c003801300560004004804500460b8401c4013801e017400b802b002628d400f4017801e001a009c00f000208bc00c8129013207a400a80010026005a00cc001045e003400b816721cd)) (q (ReplayFast.packedGroup 1 0x2001c01700060022007d3ff001100360b38008800b00340024001802a0004016400b81460022000c63700160154000400b801e0172003c007015d) (ReplayFast.packedGroup 0 0x4007800d21ca0012000c0070066000c00587bd1026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41278 : (runProg 6 (evenMask 217) (s41278,get4 s41278 0) p41278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h47 h52 h72 h77 h82 h85 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u46 (R u16 Z2439 16) 46) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s41278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z7740,(R u1 Z3 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4688,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5656 u48 48),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2805,Z6755,Z2805,Z2805⟩⟩,⟨⟨(R Z163 u8 8),Z3724,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1201,(R (R Z4812 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1937 101),Z5981,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2932 121),Z6916,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z504,(R (R Z3975 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1383 91),(R Z5040 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2188 47),Z6188,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 Z3144 121),Z7115,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u47 (R u16 Z731 16) 47),(R Z4396 u48 48),(R u47 (R u16 Z731 16) 47),(R u47 (R u16 Z731 16) 47)⟩,⟨Z1539,Z5380,Z1539,Z1539⟩,⟨Z2573,(R (R Z6555 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3309,(R Z7501 u82 82),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R (R Z7793 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u21 Z1100 21),(R (R Z4741 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨Z2841,Z6821,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3776,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1228,(R (R Z4849 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z1987 101),Z6023,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2949 57),Z6980,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4023 u8 8) u48 48) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z5101,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2262 108),Z6226,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3195,Z7144,Z3195,Z3195⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4464,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u27 Z1559 27),Z5422,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2642 u116 116),Z6596,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3340,(R Z7530 u82 82),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,(R (R Z4764 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z1842 u44 44) u52 52),Z5808,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2868,Z6853,Z2868,Z2868⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3825,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1254,(R (R Z4874 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2058,Z6072,Z2058,Z2058⟩,⟨(R u121 Z2981 121),Z7007,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4088,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1447,(R Z5174 u48 48),Z1447,Z1447⟩,⟨(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),(R Z6392 u82 82),(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48)⟩,⟨Z3259,(R Z7214 u82 82),Z3259,Z3259⟩⟩,⟨⟨Z906,Z4552,Z906,Z906⟩,⟨(R u91 Z1598 91),Z5480,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2734 101),(R (R Z6693 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3382,(R (R Z7639 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1162 21),(R (R Z4793 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1883 37),Z5855,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2900,Z6890,Z2900,Z2900⟩⟩,⟨⟨Z469,Z3863,Z469,Z469⟩,⟨Z1352,(R (R Z4899 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u46 Z2122 46),Z6130,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u108 Z3090 108),Z7044,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z683 16),Z4272,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1513,(R Z5320 u48 48),Z1513,Z1513⟩,⟨(R u57 Z2499 57),Z6487,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3291,Z7256,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z979 91),Z4612,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z5556,Z1647,Z1647⟩,⟨(R Z2778 u38 38),(R (R Z6727 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3437,(R (R Z7684 u52 52) u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R Z7763 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4712,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1734 u38 38),Z5677,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2810,Z6762,Z2810,Z2810⟩⟩,⟨⟨Z175,Z3746,Z175,Z175⟩,⟨Z1208,(R (R Z4826 u8 8) u72 72),Z1208,Z1208⟩,⟨Z1958,Z5994,Z1958,Z1958⟩,⟨(R u121 Z2936 121),(R Z6950 u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z509,(R (R Z3984 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1388 91),Z5074,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2222 u111 111),Z6198,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3158,(R (R Z7124 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u47 Z744 47),Z4412,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1543,Z5388,Z1543,Z1543⟩,⟨(R (R Z2590 u82 82) u116 116),Z6566,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3313,(R (R (R Z7508 u52 52) u82 82) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R (R Z7812 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u21 Z1104 21),(R (R Z4749 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1812,(R Z5736 u48 48),Z1812,Z1812⟩,⟨Z2852,Z6829,Z2852,Z2852⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3787,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1234,(R (R Z4856 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u101 Z2000 101),Z6036,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2953 57),(R (R Z6988 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,(R (R Z4035 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1404 27),Z5115,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2267 108),(R Z6357 u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3205 u110 110),(R (R Z7167 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u1 Z840 1),Z4480,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1566 27),Z5433,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2700,(R (R Z6614 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3351,(R Z7537 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4768 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u108 Z1846 108),Z5814,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2875,Z6860,Z2875,Z2875⟩⟩,⟨⟨(R Z352 u69 69),Z3833,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4883 u8 8) u48 48) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2062 u72 72),(R (R Z6088 u52 52) u116 116),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7014,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u77 Z647 77),Z4112,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1495 u85 85),Z5184,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),Z6454,(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨Z3264,(R (R Z7234 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z936,(R Z4564 u48 48),Z936,Z936⟩,⟨(R u16 Z1618 16),Z5494,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2753,(R (R Z6698 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3388,(R (R Z7648 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z4798 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1891 101),Z5866,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2907 u116 116),Z6898,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨(R Z1357 u82 82),(R (R Z4903 u8 8) u72 72),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u46 Z2135 46),Z6138,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z3105,Z7052,Z3105,Z3105⟩⟩,⟨⟨(R u46 (R u16 Z687 16) 46),Z4292,(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨Z1525,Z5331,Z1525,Z1525⟩,⟨(R u121 Z2523 121),Z6498,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3297,Z7263,Z3297,Z3297⟩⟩,⟨⟨Z989,Z4628,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5574,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2786,(R Z6734 u82 82),Z2786,Z2786⟩,⟨Z3471,Z7694,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7767,(R u1 Z16 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4732,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨Z2817,(R Z6796 u82 82),Z2817,Z2817⟩⟩,⟨⟨(R Z188 u72 72),Z3752,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1216,(R (R Z4833 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u37 Z1962 37),Z6000,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2941 121),(R Z6957 u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3992 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),Z5083,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),Z6204,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3173,(R (R Z7133 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z778 16),Z4432,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1547,(R Z5399 u48 48),Z1547,Z1547⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3317,(R Z7513 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z7816,(R u1 Z37 1)⟩,⟨Z1108,(R (R Z4754 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1817,Z5748,Z1817,Z1817⟩,⟨Z2856,Z6839,Z2856,Z2856⟩⟩,⟨⟨(R Z298 u69 69),Z3813,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1242,(R (R Z4862 u8 8) u72 72),Z1242,Z1242⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z6055,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z2973 121),Z6993,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4044 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1424 91),Z5136,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2271 108),(R Z6369 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3209 u110 110),Z7171,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4520,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u91 Z1584 91),Z5443,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6618,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3357,(R Z7544 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4784 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u108 Z1853 108),(R Z5841 u48 48),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2884 u52 52),(R (R Z6879 u52 52) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z429 u13 13),Z3840,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4887 u8 8) u48 48) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2080 57),Z6092,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7033 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u77 Z660 77),Z4136,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨(R (R u47 (R Z2405 u45 45) 47) u48 48),Z6462,(R (R u47 (R Z2405 u45 45) 47) u48 48),(R (R u47 (R Z2405 u45 45) 47) u48 48)⟩,⟨Z3269,Z7239,Z3269,Z3269⟩⟩,⟨⟨(R u27 Z947 27),Z4580,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u16 Z1623 16),Z5503,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2762,Z6713,Z2762,Z2762⟩,⟨Z3410,(R (R Z7656 u52 52) u116 116),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,(R (R Z4802 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1896 101),Z5872,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2918 57),Z6905,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨(R u27 Z1368 27),(R Z4945 u48 48),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2145 108),(R (R Z6156 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7091 u52 52) u82 82) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4328,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1529,Z5352,Z1529,Z1529⟩,⟨Z2541,(R (R Z6519 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3301,Z7270,Z3301,Z3301⟩⟩,⟨⟨Z1000,(R Z4656 u48 48),Z1000,Z1000⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨Z2794,(R (R Z6744 u52 52) u116 116),Z2794,Z2794⟩,⟨Z3489,(R (R Z7708 u52 52) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7774,(R u65 Z21 65)⟩,⟨(R u21 Z1096 21),(R (R Z4737 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨Z2829,(R Z6804 u82 82),Z2829,Z2829⟩⟩,⟨⟨(R Z192 u72 72),Z3763,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1224 u8 8),(R (R Z4837 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6016 u52 52) u116 116),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2945 121),Z6973,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z5090,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),(R (R Z6220 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3180,Z7137,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4448,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1551,Z5412,Z1551,Z1551⟩,⟨Z2632,Z6589,Z2632,Z2632⟩,⟨Z3325,(R Z7522 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7851 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z4758 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1825,Z5752,Z1825,Z1825⟩,⟨Z2861,Z6846,Z2861,Z2861⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3820,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),(R (R Z4866 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2048,Z6064,Z2048,Z2048⟩,⟨(R u121 Z2977 121),Z7000,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4068,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1428 91),Z5162,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z6386 u52 52) u82 82) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3233,(R Z7207 u82 82),Z3233,Z3233⟩⟩,⟨⟨Z898,Z4532,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5458,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6689 u52 52) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3375,(R (R (R Z7563 u52 52) u82 82) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1150 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z1862 108),(R Z5849 u48 48),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2893,Z6883,Z2893,Z2893⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3859,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1330,(R (R Z4894 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u121 Z2102 121),(R Z6113 u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7039 u82 82),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R Z4228 u48 48),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1509,Z5209,Z1509,Z1509⟩,⟨(R u108 Z2478 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3277,Z7249,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z970 91),(R Z4596 u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1636,Z5508,Z1636,Z1636⟩,⟨Z2771,Z6720,Z2771,Z2771⟩,⟨Z3420,Z7664,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R Z1196 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5958,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2928 57),Z6909,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,⟨(R u91 Z1379 91),(R Z5005 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),Z6167,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3137 121),Z7108,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z714,Z4368,Z714,Z714⟩,⟨Z1534,Z5369,Z1534,Z1534⟩,⟨Z2561,Z6538,Z2561,Z2561⟩,⟨Z3305,(R (R Z7289 u52 52) u116 116),Z3305,Z3305⟩⟩,⟨⟨(R Z1014 u52 52),(R Z4672 u48 48),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5606,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2801,(R Z6750 u82 82),Z2801,Z2801⟩,⟨Z3496,Z7733,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R (R Z7744 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4692,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨Z2806,Z6756,Z2806,Z2806⟩⟩,⟨⟨(R Z164 u8 8),Z3742,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1202,(R (R Z4815 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1938 101),Z5985,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2933 121),(R Z6947 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z506,(R (R Z3976 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1384 91),Z5045,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2194 u44 44),Z6190,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3149 121),Z7116,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u47 (R u16 Z733 16) 47),Z4400,(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,⟨Z1540,(R Z5383 u48 48),Z1540,Z1540⟩,⟨Z2584,(R (R Z6556 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3310,(R Z7502 u82 82),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z7794,(R u65 Z27 65)⟩,⟨(R u21 Z1101 21),(R (R (R Z4744 u8 8) u48 48) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1788,(R Z5732 u48 48),Z1788,Z1788⟩,⟨Z2845,(R (R Z6825 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3780,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1229,(R (R (R Z4852 u8 8) u48 48) u72 72),Z1229,Z1229⟩,⟨(R u101 Z1988 101),Z6025,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2950 57),Z6981,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4024 u8 8) u48 48) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z5111,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2263 108),(R Z6353 u82 82),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3197,(R (R Z7148 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4468,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u27 Z1560 27),Z5425,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2644 u116 116),Z6598,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3341,(R Z7531 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,(R (R Z4765 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R Z1843 u44 44) u52 52),Z5811,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2869,Z6854,Z2869,Z2869⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3828,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4876 u8 8) u48 48) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2059 u72 72),(R (R Z6085 u52 52) u116 116),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2982 121),Z7008,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4096 u48 48),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1470 u13 13),(R Z5175 u48 48),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R u46 (R (R Z2351 u38 38) u45 45) 46) u48 48),(R Z6393 u82 82),(R (R u46 (R (R Z2351 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2351 u38 38) u45 45) 46) u48 48)⟩,⟨(R Z3260 u111 111),Z7228,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z907,Z4556,Z907,Z907⟩,⟨Z1606,(R Z5488 u48 48),Z1606,Z1606⟩,⟨(R u101 Z2738 101),(R (R Z6694 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3384,Z7640,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z113,Z3670,Z113,Z113⟩,⟨(R u21 Z1164 21),(R (R Z4795 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z5858,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨Z2901,Z6892,Z2901,Z2901⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R Z1354 u82 82),(R (R Z4900 u8 8) u72 72),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u46 Z2124 46),Z6131,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u108 Z3094 108),(R (R Z7049 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u46 (R u16 Z684 16) 46),Z4276,(R u46 (R u16 Z684 16) 46),(R u46 (R u16 Z684 16) 46)⟩,⟨Z1515,Z5326,Z1515,Z1515⟩,⟨Z2511,Z6488,Z2511,Z2511⟩,⟨Z3293,Z7257,Z3293,Z3293⟩⟩,⟨⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,(R Z5567 u48 48),Z1650,Z1650⟩,⟨(R Z2779 u38 38),Z6728,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3439,Z7685,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R (R Z7764 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u21 Z1044 21),Z4716,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1735 u38 38),Z5678,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2811,Z6763,Z2811,Z2811⟩⟩,⟨⟨Z177,Z3747,Z177,Z177⟩,⟨Z1210,(R (R Z4827 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z1959 37),Z5996,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2938 121),(R Z6951 u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z510,(R (R Z3987 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1389 91),Z5075,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z6201,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u46 Z3166 46),Z7126,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u77 Z761 77),Z4416,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1544,Z5389,Z1544,Z1544⟩,⟨(R (R Z2591 u82 82) u116 116),Z6568,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3314,(R Z7509 u82 82),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R Z7813 u52 52) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1105 21),(R (R Z4750 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1813,(R Z5737 u48 48),Z1813,Z1813⟩,⟨Z2853,Z6830,Z2853,Z2853⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3792,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1236,(R (R Z4857 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2011,(R Z6046 u82 82),Z2011,Z2011⟩,⟨(R u57 Z2954 57),Z6989,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4036 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1421 91),Z5129,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2268 108),(R Z6358 u82 82),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3206,(R (R Z7168 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4492,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1570 27),Z5437,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2703 37),(R (R Z6615 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3352,(R Z7538 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4770 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1848,Z5815,Z1848,Z1848⟩,⟨Z2879,Z6861,Z2879,Z2879⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4884 u8 8) u48 48) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2063 u72 72),Z6089,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7015,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u77 Z648 77),Z4116,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1500,Z5185,Z1500,Z1500⟩,⟨(R u47 Z2401 47),Z6459,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3265,Z7235,Z3265,Z3265⟩⟩,⟨⟨(R u27 Z938 27),Z4568,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u16 Z1620 16),Z5496,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2755,(R (R Z6699 u52 52) u116 116),Z2755,Z2755⟩,⟨Z3390,Z7649,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R (R Z4799 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1892 101),Z5869,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2908 u116 116),Z6899,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨(R Z1358 u82 82),Z4905,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u46 Z2136 46),(R (R Z6153 u52 52) u116 116),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u57 Z3106 57),(R Z7083 u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z688,Z4300,Z688,Z688⟩,⟨Z1526,Z5338,Z1526,Z1526⟩,⟨(R u121 Z2525 121),Z6500,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3298,Z7264,Z3298,Z3298⟩⟩,⟨⟨Z990,Z4636,Z990,Z990⟩,⟨(R Z1656 u80 80),Z5576,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2788,Z6736,Z2788,Z2788⟩,⟨Z3472,Z7695,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7768,(R u1 Z17 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4733 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨Z2821,(R Z6798 u82 82),Z2821,Z2821⟩⟩,⟨⟨(R Z189 u72 72),Z3754,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1219,(R (R Z4834 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6013 u52 52) u116 116),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2942 121),(R Z6958 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z3996 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1393 91),Z5086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),(R (R Z6217 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u46 Z3174 46),Z7134,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u16 Z780 16),Z4436,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1548,(R Z5401 u48 48),Z1548,Z1548⟩,⟨Z2613,(R (R Z6585 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3319,(R (R (R Z7518 u52 52) u82 82) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,Z7817,(R u1 Z38 1)⟩,⟨Z1109,(R (R Z4755 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1818,Z5749,Z1818,Z1818⟩,⟨Z2857,Z6840,Z2857,Z2857⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨Z1245,(R (R Z4863 u8 8) u72 72),Z1245,Z1245⟩,⟨(R (R Z2034 u8 8) u38 38),Z6058,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z6997 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4048 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1425 91),Z5137,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2272 108),(R Z6370 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3210 u110 110),(R Z7203 u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z887,Z4524,Z887,Z887⟩,⟨(R u91 Z1585 91),Z5445,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2712 37),Z6619,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3359,(R Z7545 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u82 82),(R (R Z4785 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u108 Z1855 108),(R Z5843 u48 48),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2887,(R (R Z6880 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R (R Z4888 u8 8) u48 48) u72 72),Z1307,Z1307⟩,⟨(R Z2086 u45 45),Z6094,(R Z2086 u45 45),(R Z2086 u45 45)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7034,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z4164 u48 48),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1505,Z5190,Z1505,Z1505⟩,⟨(R (R u47 (R Z2406 u45 45) 47) u48 48),Z6464,(R (R u47 (R Z2406 u45 45) 47) u48 48),(R (R u47 (R Z2406 u45 45) 47) u48 48)⟩,⟨Z3271,(R (R Z7244 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z954 27),Z4584,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u16 Z1626 16),Z5504,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2764,Z6714,Z2764,Z2764⟩,⟨Z3413,Z7657,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z4803 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1898 101),(R (R Z5938 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2923 57),Z6906,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨(R u27 Z1369 27),Z4948,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2147 108),Z6158,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3123 57),(R Z7092 u82 82),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u77 Z702 77),Z4332,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1530,Z5354,Z1530,Z1530⟩,⟨Z2551,Z6525,Z2551,Z2551⟩,⟨Z3302,Z7271,Z3302,Z3302⟩⟩,⟨⟨Z1001,(R Z4660 u48 48),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5591 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2796,Z6745,Z2796,Z2796⟩,⟨Z3491,(R (R Z7727 u52 52) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7775,(R u65 Z22 65)⟩,⟨(R u21 Z1097 21),(R (R Z4738 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1773,Z5711,Z1773,Z1773⟩,⟨Z2830,(R Z6805 u82 82),Z2830,Z2830⟩⟩,⟨⟨(R Z193 u72 72),Z3773,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1225 u8 8),(R (R Z4838 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6018,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2946,Z6974,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4012 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),Z5097,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6222,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3186,(R (R Z7141 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4456,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1552,Z5414,Z1552,Z1552⟩,⟨Z2636,Z6590,Z2636,Z2636⟩,⟨Z3326,(R Z7523 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7852,(R u1 Z42 1)⟩,⟨Z1113,(R (R Z4759 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1831,(R Z5772 u48 48),Z1831,Z1831⟩,⟨Z2862,Z6847,Z2862,Z2862⟩⟩,⟨⟨(R Z326 u5 5),Z3822,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1251 u72 72),(R (R Z4867 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,Z6066,Z2049,Z2049⟩,⟨(R u121 Z2978 121),Z7001,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4072,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),Z5163,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R (R Z6387 u52 52) u82 82) u116 116),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨Z3239,(R (R (R Z7211 u52 52) u82 82) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z901,Z4540,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6690 u52 52) u116 116),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3376,(R Z7564 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),(R (R Z4789 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1867 u116 116),(R Z5850 u48 48),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2894,Z6884,Z2894,Z2894⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1332,(R (R Z4896 u8 8) u72 72),Z1332,Z1332⟩,⟨(R u121 Z2106 121),(R Z6114 u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3074 u52 52),Z7041,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4232,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1510,Z5313,Z1510,Z1510⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R Z6480 u52 52) u116 116),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3279,(R (R Z7253 u52 52) u116 116),Z3279,Z3279⟩⟩,⟨⟨(R u91 Z971 91),Z4600,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,Z5510,Z1641,Z1641⟩,⟨(R Z2774 u38 38),Z6721,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3425,Z7665,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z151,Z3718,Z151,Z151⟩,⟨(R Z1197 u85 85),(R (R Z4809 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1932 101),Z5962,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2929 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,⟨(R u91 Z1380 91),Z5024,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2168 u110 110),(R Z6177 u82 82),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z3138 121),Z7109,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4372,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1535,Z5371,Z1535,Z1535⟩,⟨(R Z2562 u52 52),Z6540,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3306,Z7290,Z3306,Z3306⟩⟩,⟨⟨Z1021,Z4676,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5611,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2802,Z6752,Z2802,Z2802⟩,⟨Z3508,(R (R Z7737 u52 52) u116 116),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,Z7745,(R u1 Z6 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4696,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨Z2807,(R (R Z6760 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R Z166 u8 8),Z3743,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1205,(R (R Z4816 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u101 Z1941 101),Z5986,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),(R Z6948 u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z507,(R (R Z3979 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1385 91),(R Z5066 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2198 108),Z6192,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3150 121),Z7118,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u47 (R u16 Z734 16) 47),Z4404,(R u47 (R u16 Z734 16) 47),(R u47 (R u16 Z734 16) 47)⟩,⟨Z1541,Z5385,Z1541,Z1541⟩,⟨(R Z2588 u116 116),Z6558,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3311,(R Z7503 u82 82),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7795,(R u65 Z31 65)⟩,⟨(R u21 Z1102 21),(R (R Z4747 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1789,(R Z5734 u48 48),Z1789,Z1789⟩,⟨Z2847,Z6826,Z2847,Z2847⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3784,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1231,(R (R Z4853 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z1996 101),Z6030,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2951 57),Z6982,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4028 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z5112,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2265 108),(R Z6355 u82 82),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3199,Z7149,Z3199,Z3199⟩⟩,⟨⟨Z830,Z4472,Z830,Z830⟩,⟨(R u27 Z1564 27),Z5431,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2645 u116 116),Z6600,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3343,(R (R (R Z7535 u52 52) u82 82) u116 116),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,(R (R Z4766 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z1844 u44 44) u52 52),Z5812,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2873,Z6855,Z2873,Z2873⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3829,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4878 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2060 u72 72),(R (R Z6086 u52 52) u116 116),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2998,(R (R Z7012 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z612 u80 80),Z4100,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u77 Z1476 77),(R Z5177 u48 48),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),(R Z6394 u82 82),(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48)⟩,⟨(R Z3262 u111 111),Z7229,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z908,Z4560,Z908,Z908⟩,⟨(R u16 Z1609 16),(R Z5492 u48 48),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u101 Z2740 101),(R (R Z6696 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3385,Z7643,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z4796 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1889 101),Z5860,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2905,Z6893,Z2905,Z2905⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R Z1355 u82 82),(R (R Z4901 u8 8) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2126,Z6134,Z2126,Z2126⟩,⟨(R u108 Z3097 108),Z7050,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z685 16),Z4280,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1518,Z5327,Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z6489,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,(R (R Z7261 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨(R u91 Z982 91),Z4620,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1653 u80 80),(R Z5568 u48 48),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2783,Z6729,Z2783,Z2783⟩,⟨Z3469,Z7688,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R (R Z7765 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R u21 Z1046 21),Z4724,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1737 u38 38),(R Z5687 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2813,(R Z6794 u82 82),Z2813,Z2813⟩⟩,⟨⟨Z183,Z3749,Z183,Z183⟩,⟨Z1212,(R (R Z4828 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u47 (R u37 Z1960 37) 47),Z5997,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2939 121),(R (R (R Z6955 u52 52) u82 82) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z511,(R (R Z3988 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1390 91),Z5077,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),Z6202,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u46 Z3168 46),Z7128,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R u77 Z764 77),Z4424,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1545,Z5395,Z1545,Z1545⟩,⟨(R Z2592 u82 82),Z6569,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3315,(R Z7510 u82 82),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7814 u52 52) u116 116),Z35⟩,⟨Z1106,(R (R Z4752 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1814,Z5741,Z1814,Z1814⟩,⟨Z2854,(R (R Z6835 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3810,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1238,(R (R Z4858 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2017,(R Z6048 u82 82),Z2017,Z2017⟩,⟨(R u57 Z2955 57),Z6990,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4039 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1422 91),Z5134,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2269 108),(R Z6362 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3207 u110 110),(R (R Z7169 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4508,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1571 27),Z5441,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2706 37),(R (R Z6616 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3353,(R (R (R Z7542 u52 52) u82 82) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4773 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u108 Z1849 108),Z5816,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2880 u52 52),Z6862,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3837,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4885 u8 8) u48 48) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),Z6090,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7031 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u77 Z654 77),Z4120,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1501,Z5187,Z1501,Z1501⟩,⟨(R (R u47 (R Z2403 u45 45) 47) u48 48),Z6460,(R (R u47 (R Z2403 u45 45) 47) u48 48),(R (R u47 (R Z2403 u45 45) 47) u48 48)⟩,⟨Z3266,Z7236,Z3266,Z3266⟩⟩,⟨⟨(R u27 Z941 27),Z4572,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,Z5497,Z1621,Z1621⟩,⟨Z2757,(R (R Z6700 u52 52) u116 116),Z2757,Z2757⟩,⟨Z3403,Z7650,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,(R (R Z4800 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1894 101),Z5870,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2910 u116 116),Z6900,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,⟨(R u27 Z1362 27),(R Z4914 u48 48),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2137,(R (R Z6154 u52 52) u116 116),Z2137,Z2137⟩,⟨(R u57 Z3110 57),(R Z7085 u82 82),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4308,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1527,Z5339,Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R (R Z6517 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3299,(R (R Z7268 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨Z992,Z4644,Z992,Z992⟩,⟨(R Z1657 u80 80),Z5584,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2790,Z6737,Z2790,Z2790⟩,⟨Z3475,(R (R Z7701 u52 52) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R Z7772 u52 52) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4735 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1762,Z5703,Z1762,Z1762⟩,⟨Z2824,(R (R (R Z6802 u52 52) u82 82) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R Z190 u72 72),Z3756,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1222 u8 8),(R (R Z4835 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1970 37),(R (R Z6014 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),Z6971,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4000 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨(R u108 Z2255 108),(R (R Z6218 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u46 Z3175 46),Z7135,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4443 u48 48),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1549,(R Z5402 u48 48),Z1549,Z1549⟩,⟨(R Z2616 u52 52),(R (R Z6586 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3321,(R Z7519 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3604,(R (R Z7849 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z1110,(R (R Z4756 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1819,Z5750,Z1819,Z1819⟩,⟨Z2858,(R (R Z6844 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3816,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),(R (R Z4864 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z6060,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z2975 121),Z6998,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4052,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1426 91),(R Z5141 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2273 108),(R Z6372 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3211,(R Z7205 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z894,(R Z4527 u48 48),Z894,Z894⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2714 37),Z6621,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3372,(R (R (R Z7561 u52 52) u82 82) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R (R Z4786 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1857,(R Z5847 u48 48),Z1857,Z1857⟩,⟨Z2888,Z6881,Z2888,Z2888⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3854,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1324,(R (R Z4890 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u121 Z2093 121),Z6100,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7035,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4180,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1506,Z5191,Z1506,Z1506⟩,⟨(R (R u47 Z2407 47) u48 48),(R (R Z6477 u52 52) u116 116),(R (R u47 Z2407 47) u48 48),(R (R u47 Z2407 47) u48 48)⟩,⟨Z3273,Z7246,Z3273,Z3273⟩⟩,⟨⟨(R u91 Z964 91),Z4588,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1628,Z5505,Z1628,Z1628⟩,⟨Z2766,(R Z6717 u82 82),Z2766,Z2766⟩,⟨Z3415,Z7658,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R Z4804 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1899 101),Z5946,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2924 57),Z6907,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,⟨(R u27 Z1377 27),Z4965,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),Z6162,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3132 121),(R Z7093 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u77 Z703 77),Z4336,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1531,Z5361,Z1531,Z1531⟩,⟨Z2558,Z6526,Z2558,Z2558⟩,⟨Z3303,(R (R Z7287 u52 52) u116 116),Z3303,Z3303⟩⟩,⟨⟨Z1003,(R Z4668 u48 48),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5596,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,Z6746,Z2797,Z2797⟩,⟨Z3493,(R (R Z7728 u52 52) u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R (R Z7791 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u21 Z1098 21),(R (R Z4739 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1774,Z5721,Z1774,Z1774⟩,⟨Z2837,Z6819,Z2837,Z2837⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨(R Z1226 u8 8),(R (R Z4839 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1974 37),Z6021,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),(R (R Z6978 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4016 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5099,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2260 108),Z6224,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3188,Z7142,Z3188,Z3188⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z4460,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z6591,Z2639,Z2639⟩,⟨Z3337,(R (R (R Z7527 u52 52) u82 82) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R (R Z4761 u8 8) u48 48) u72 72),Z1114,Z1114⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5796 u48 48),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2863,Z6848,Z2863,Z2863⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨(R Z1252 u72 72),(R (R (R Z4869 u8 8) u48 48) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2051,Z6068,Z2051,Z2051⟩,⟨(R u121 Z2979 121),(R (R Z7005 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z605,Z4080,Z605,Z605⟩,⟨(R u91 Z1430 91),(R Z5165 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R (R Z6388 u52 52) u82 82) u116 116),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨Z3246,(R Z7212 u82 82),Z3246,Z3246⟩⟩,⟨⟨Z904,Z4544,Z904,Z904⟩,⟨(R u91 Z1596 91),Z5476,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2729 101),(R (R Z6691 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3378,(R Z7566 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1152 21),(R (R Z4790 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1878 37),(R Z5851 u48 48),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2895,(R Z6887 u82 82),Z2895,Z2895⟩⟩,⟨⟨Z462,Z3861,Z462,Z462⟩,⟨Z1345,(R (R Z4897 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2112,Z6126,Z2112,Z2112⟩,⟨(R (R Z3076 u44 44) u52 52),Z7042,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z671,Z4240,Z671,Z671⟩,⟨Z1511,Z5314,Z1511,Z1511⟩,⟨(R u57 Z2490 57),Z6484,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3282,Z7254,Z3282,Z3282⟩⟩,⟨⟨(R u91 Z973 91),Z4604,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z5530,Z1643,Z1643⟩,⟨(R Z2776 u38 38),Z6722,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3432,(R (R Z7682 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨(R Z1198 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1934 101),(R Z5973 u82 82),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2930 121),Z6914,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z499,Z3887,Z499,Z499⟩,⟨(R u91 Z1381 91),Z5025,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,(R Z6178 u82 82),Z2170,Z2170⟩,⟨(R u121 Z3142 121),Z7110,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4384,Z724,Z724⟩,⟨Z1537,Z5372,Z1537,Z1537⟩,⟨(R Z2563 u52 52),(R (R Z6553 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3307,Z7291,Z3307,Z3307⟩⟩,⟨⟨Z1032,Z4680,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5632 u48 48),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2803,Z6753,Z2803,Z2803⟩,⟨Z3509,Z7738,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z7746,(R u1 Z7 1)⟩,⟨(R Z1040 u116 116),Z4704,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1733 u38 38),Z5676,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2808,Z6761,Z2808,Z2808⟩⟩,⟨⟨(R Z167 u8 8),Z3745,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1206,(R (R (R Z4819 u8 8) u48 48) u72 72),Z1206,Z1206⟩,⟨(R Z1957 u110 110),Z5990,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2935 121),(R Z6949 u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z508,(R (R Z3980 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1387 91),Z5073,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z6194,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3155,Z7119,Z3155,Z3155⟩⟩,⟨⟨(R u47 Z742 47),Z4408,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1542,Z5387,Z1542,Z1542⟩,⟨(R (R Z2589 u82 82) u116 116),Z6562,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3312,(R Z7504 u82 82),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7796,(R u65 Z32 65)⟩,⟨(R u21 Z1103 21),(R (R Z4748 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1799,(R Z5735 u48 48),Z1799,Z1799⟩,⟨Z2850,Z6827,Z2850,Z2850⟩⟩,⟨⟨Z290,Z3786,Z290,Z290⟩,⟨Z1232,(R (R Z4855 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 Z1997 101),Z6034,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2952 57),Z6983,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4032 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z5113,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2266 108),(R Z6356 u82 82),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3202,Z7150,Z3202,Z3202⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4476,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1565 27),Z5432,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2646,(R (R Z6613 u52 52) u116 116),Z2646,Z2646⟩,⟨Z3349,(R Z7536 u82 82),Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,(R (R Z4767 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1845,Z5813,Z1845,Z1845⟩,⟨Z2874,(R (R Z6859 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3830,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4879 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2061 u72 72),(R (R Z6087 u52 52) u116 116),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7013,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4108,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1483 77),Z5179,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6449,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,⟨(R Z3263 u111 111),Z7230,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z909,(R Z4563 u48 48),Z909,Z909⟩,⟨(R u16 Z1614 16),(R Z5493 u48 48),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2748 u85 85),(R (R Z6697 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3386,Z7644,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,(R (R Z4797 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u101 Z1890 101),Z5862,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2906 u116 116),(R (R Z6897 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨Z1356,(R (R Z4902 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u46 Z2134 46),Z6136,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R Z3100 u116 116),Z7051,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u46 (R u16 Z686 16) 46),(R Z4288 u48 48),(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨Z1521,Z5328,Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z6494,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3296,Z7262,Z3296,Z3296⟩⟩,⟨⟨Z985,(R Z4624 u48 48),Z985,Z985⟩,⟨Z1654,(R Z5571 u48 48),Z1654,Z1654⟩,⟨Z2784,Z6730,Z2784,Z2784⟩,⟨Z3470,(R (R Z7693 u52 52) u116 116),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7766,(R u1 Z15 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4728,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1759,(R Z5691 u48 48),Z1759,Z1759⟩,⟨Z2815,(R Z6795 u82 82),Z2815,Z2815⟩⟩,⟨⟨Z187,Z3750,Z187,Z187⟩,⟨Z1214,(R (R (R Z4831 u8 8) u48 48) u72 72),Z1214,Z1214⟩,⟨(R u37 Z1961 37),Z5998,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2940 121),(R Z6956 u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3991 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),(R Z5081 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),Z6203,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u46 Z3172 46),Z7129,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4428,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1546,(R Z5398 u48 48),Z1546,Z1546⟩,⟨(R (R Z2593 u82 82) u116 116),Z6571,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3316,(R Z7512 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3599,Z7815,(R u1 Z36 1)⟩,⟨Z1107,(R (R Z4753 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1815,Z5747,Z1815,Z1815⟩,⟨Z2855,Z6837,Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3811,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1240,(R (R (R Z4861 u8 8) u48 48) u72 72),Z1240,Z1240⟩,⟨(R (R Z2032 u38 38) u48 48),Z6053,(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨(R u57 Z2956 57),Z6992,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4040 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1423 91),Z5135,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2270 108),(R Z6366 u82 82),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3208 u110 110),Z7170,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z872 65),Z4516,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1580 91),Z5442,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),Z6617,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3355,(R Z7543 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3645,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1145 u85 85),(R (R Z4780 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1851,Z5837,Z1851,Z1851⟩,⟨(R Z2881 u52 52),(R (R Z6878 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3839,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4886 u8 8) u48 48) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2074 57),Z6091,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7032 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u77 Z656 77),Z4127,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1502,Z5188,Z1502,Z1502⟩,⟨(R (R u47 (R Z2404 u45 45) 47) u48 48),Z6461,(R (R u47 (R Z2404 u45 45) 47) u48 48),(R (R u47 (R Z2404 u45 45) 47) u48 48)⟩,⟨Z3268,Z7238,Z3268,Z3268⟩⟩,⟨⟨(R u27 Z945 27),Z4576,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1622 16),Z5498,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2758,Z6706,Z2758,Z2758⟩,⟨Z3408,Z7652,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1183,(R (R Z4801 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1895 101),Z5871,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2911 u116 116),(R Z6903 u82 82),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,⟨(R u27 Z1367 27),Z4937,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2141 u44 44),(R (R Z6155 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3112 57),(R Z7086 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 Z690 46),Z4316,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1528,Z5341,Z1528,Z1528⟩,⟨Z2537,(R (R Z6518 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3300,Z7269,Z3300,Z3300⟩⟩,⟨⟨Z995,(R Z4652 u48 48),Z995,Z995⟩,⟨(R Z1658 u80 80),Z5586,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2792,Z6738,Z2792,Z2792⟩,⟨Z3488,Z7703,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7773,(R u65 Z19 65)⟩,⟨Z1095,(R (R Z4736 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1763,Z5705,Z1763,Z1763⟩,⟨Z2827,(R Z6803 u82 82),Z2827,Z2827⟩⟩,⟨⟨Z191,Z3757,Z191,Z191⟩,⟨Z1223,(R (R Z4836 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u37 Z1971 37),(R (R Z6015 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2944 121),Z6972,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z534,(R (R Z4004 u8 8) u72 72),Z534,Z534⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),(R (R Z6219 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u46 Z3178 46),Z7136,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4444 u48 48),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1550,Z5410,Z1550,Z1550⟩,⟨(R Z2619 u52 52),(R (R Z6588 u52 52) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3322,(R Z7520 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7850 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1111,(R (R Z4757 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1822,Z5751,Z1822,Z1822⟩,⟨Z2859,Z6845,Z2859,Z2859⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3817,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1249,(R (R Z4865 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z6062,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z2976 121),Z6999,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z593,Z4064,Z593,Z593⟩,⟨(R u91 Z1427 91),(R Z5150 u48 48),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2274 108),(R (R (R Z6385 u52 52) u82 82) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u47 Z3219 47),(R Z7206 u82 82),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z896,(R Z4528 u48 48),Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z5457 u48 48),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6624,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3373,(R (R (R Z7562 u52 52) u82 82) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1149 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1859 108),(R Z5848 u48 48),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2889,Z6882,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R Z4892 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u121 Z2096 121),Z6102,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3052,Z7036,Z3052,Z3052⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4216,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1507,Z5192,Z1507,Z1507⟩,⟨(R u47 (R Z2408 u45 45) 47),(R (R Z6478 u52 52) u116 116),(R u47 (R Z2408 u45 45) 47),(R u47 (R Z2408 u45 45) 47)⟩,⟨Z3275,Z7248,Z3275,Z3275⟩⟩,⟨⟨(R u91 Z967 91),Z4592,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,Z5506,Z1634,Z1634⟩,⟨Z2768,Z6719,Z2768,Z2768⟩,⟨Z3417,(R (R Z7663 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨(R Z1195 u85 85),(R (R (R Z4806 u8 8) u48 48) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z5954,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2925 57),Z6908,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨(R u91 Z1378 91),Z4989,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),Z6166,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3136 121),(R Z7094 u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u77 Z705 77),Z4360,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1533,(R Z5366 u48 48),Z1533,Z1533⟩,⟨Z2560,Z6534,Z2560,Z2560⟩,⟨Z3304,(R (R Z7288 u52 52) u116 116),Z3304,Z3304⟩⟩,⟨⟨(R Z1011 u52 52),(R Z4671 u48 48),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5601 u48 48),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2800,Z6747,Z2800,Z2800⟩,⟨Z3495,(R (R Z7729 u52 52) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7792 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u21 Z1099 21),(R (R Z4740 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1786,Z5723,Z1786,Z1786⟩,⟨Z2839,Z6820,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3775,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1227 u8 8),(R (R Z4847 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1985 101),Z6022,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2948 57),Z6979,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4020 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5100,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2261 108),Z6225,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3193,Z7143,Z3193,Z3193⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4463,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u27 Z1558 27),Z5421,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2641 u116 116),Z6594,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3339,(R Z7528 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,(R (R Z4762 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1840 u44 44),Z5803,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2867,(R (R Z6852 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨Z346,Z3824,Z346,Z346⟩,⟨(R Z1253 u72 72),(R (R Z4872 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2054,Z6070,Z2054,Z2054⟩,⟨(R u121 Z2980 121),Z7006,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4084,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1446,(R Z5172 u48 48),Z1446,Z1446⟩,⟨(R u46 Z2348 46),(R Z6390 u82 82),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3258 u111 111),(R Z7213 u82 82),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z905,Z4548,Z905,Z905⟩,⟨(R u91 Z1597 91),Z5478,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2732 101),(R (R Z6692 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3380,Z7633,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R (R (R Z4792 u8 8) u48 48) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1880 37),(R Z5852 u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2899,Z6889,Z2899,Z2899⟩⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,⟨Z1349,(R (R Z4898 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2117,Z6129,Z2117,Z2117⟩,⟨(R (R Z3077 u44 44) u52 52),Z7043,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z682 16),Z4256,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1512,Z5318,Z1512,Z1512⟩,⟨(R u57 Z2493 57),Z6485,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3288 u48 48),Z7255,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R u91 Z977 91),Z4608,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,Z5536,Z1645,Z1645⟩,⟨(R Z2777 u38 38),Z6723,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3433,(R (R Z7683 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3722,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1200 u85 85),(R (R Z4811 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1935 101),(R Z5974 u82 82),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2931 121),Z6915,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z501,Z3891,Z501,Z501⟩,⟨(R u91 Z1382 91),Z5028,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2181 47),Z6185,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u121 Z3143 121),(R (R Z7114 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4388,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1538,(R Z5375 u48 48),Z1538,Z1538⟩,⟨(R Z2565 u52 52),(R (R Z6554 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3308,Z7292,Z3308,Z3308⟩⟩,⟨⟨(R Z1036 u82 82),Z4684,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5636 u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,Z6754,Z2804,Z2804⟩,⟨Z3512,Z7739,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41278 ok41278)
