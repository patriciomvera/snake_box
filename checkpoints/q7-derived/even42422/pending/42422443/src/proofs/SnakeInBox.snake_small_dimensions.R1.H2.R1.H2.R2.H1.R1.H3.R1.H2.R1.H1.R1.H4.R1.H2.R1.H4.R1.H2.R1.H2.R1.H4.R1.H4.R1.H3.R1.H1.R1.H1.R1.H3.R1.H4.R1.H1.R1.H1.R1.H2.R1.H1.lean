import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 16107864148) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 1071955128343183392) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 1153002877057892372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 106507) (lf 3244397) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1080966175619760156) (lf 26941055082509) (lf 26941055082509)) (node (lf 7852499029) (lf 129754385449040) (lf 7852499029) (lf 7852499029)) (node (lf 131407411994799) (lf 9445723845626832846880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429708439) (lf 131952670171176) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 9371909854331165917228) (lf 434227) (lf 434227)) (node (lf 123709890863261) (lf 639588118269378572) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034793) (lf 130857722298476) (lf 8658034793) (lf 8658034793))) (node (node (lf 34636696870927) (lf 139654084452478) (lf 34636696870927) (lf 34636696870927)) (node (lf 3959791645) (lf 16577003528) (lf 3959791645) (lf 3959791645)) (node (lf 140752589668512) (lf 1044913185855062030) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808609))) (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 16913399932) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 655411) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 655386) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3449251) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 7895981169550786134046) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108003719927611542) (lf 630578719991365640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347121) (lf 990882084149657636) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101715631349897) (lf 1116999922052169780) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296319124) (lf 9297996781644673400884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364451359) (lf 990868890009681932) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 8707908146763358076998) (lf 16980599003) (lf 16980599003))) (node (node (lf 1318945) (lf 117658213859356) (lf 1318945) (lf 1318945)) (node (lf 11658900732827557789724) (lf 12013633548) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 13134604255219359170596) (lf 127552879132686) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358904033))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 89464347826477860678582308) (lf 1080959578281459736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053962173398220994) (lf 15839158380) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091627) (lf 129749620490266) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801155093) (lf 13087653934) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 9297969753449839362088) (lf 131403519221903) (lf 131403519221903)) (node (lf 991317) (lf 87970057289736) (lf 991317) (lf 991317)) (node (lf 2023635) (lf 8560181059691454447664) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 1144021520621748288) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023575) (lf 9298167925027583557696) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 108861046964236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719069) (lf 1153051255569743952) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677893785) (lf 98967321215016) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 806241099852414990) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 8781650056275731136526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3162463) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 6641584557038233780252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966972615) (lf 1071965574978715718) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 127554087092256) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 878307490654584856) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369129474381430828) (lf 7084360466799689891884) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846135515) (lf 140746616209416) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 15570108496) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 1117024664285020260) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 1044912086343876620) (lf 8657838173) (lf 8657838173)) (lf 141304358985951)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 1044933529773604884) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274597) (lf 9932767252) (lf 7047274597) (lf 7047274597)) (lf 3260687)))) (node (node (node (node (lf 90119) (lf 3293473) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 16107880534) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 135800692539428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 8707908119275567382548) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1206980094170578948) (lf 3162479) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926672416781) (lf 8486367050803601473564) (lf 59926672416781) (lf 59926672416781)) (node (lf 134155184283858) (lf 130853897093200) (lf 134155184283858) (lf 134155184283858)) (node (lf 8855513644349823500462) (lf 792723699739787300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768329) (lf 1144021519011135528) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 139103053717661) (lf 6051198665889813790732) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956185273) (lf 999907975236288582) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357582479) (lf 85772107743256) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 74774777298952) (lf 4362510365) (lf 4362510365)) (node (lf 15504023779) (lf 90169483231246) (lf 15504023779) (lf 15504023779)) (lf 70926889590849))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 139654889193596) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 14764703795) (lf 876635) (lf 876635)) (node (lf 1958123) (lf 15838576666) (lf 1958123) (lf 1958123))) (node (node (lf 113260302033030) (lf 3359103) (lf 113260302033030) (lf 113260302033030)) (node (lf 1433647) (lf 1080962877219045406) (lf 1433647) (lf 1433647)) (node (lf 712789) (lf 8559928836122088685576) (lf 712789) (lf 712789)) (node (lf 1153054011731804336) (lf 1153011673150914596) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 828746454143238280) (lf 954870335869190202) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 9298023803242437673012) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 87970325725196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 999920069864292432) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293657) (lf 138548935098396) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 1112497969007476748) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 891790796914212878) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751809))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 9150539907251877609496) (lf 97318121824393) (lf 97318121824393)) (node (lf 129757137707148) (lf 16577839214) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091597) (lf 1153042459476590618) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840616371656237074) (lf 13087801408) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16040583343) (lf 1080987067146305576) (lf 16040583343) (lf 16040583343)) (node (lf 794649) (lf 7305649318299359805448) (lf 794649) (lf 794649)) (node (lf 2056371) (lf 1062946276331094064) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069837) (lf 131955624009812) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 8265105231896812109908) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 9445777921807710224476) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 864779649745649816) (lf 138549740404776) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362543153) (lf 1112497969141694478) (lf 4362543153) (lf 4362543153)) (node (lf 128108608643271) (lf 81369229377556) (lf 128108608643271) (lf 128108608643271)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 9297915703657241051164) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14966972559) (lf 1153057307581481030) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538450182190) (lf 891800692518862880) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 7084387488397454164012) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 8560181037701221892104) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 122060555403356) (lf 16980549845) (lf 16980549845))) (node (node (lf 87971467526284) (lf 131956697751652) (lf 87971467526284) (lf 87971467526284)) (node (lf 1531963) (lf 1144050660901109880) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 8191345237617185357836) (lf 70925010313249) (lf 70925010313249)) (lf 140204578824415)) (node (node (lf 55528088969221) (lf 138550545711156) (lf 55528088969221) (lf 55528088969221)) (node (lf 1153027620231053472) (lf 12013142042) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7047274537) (lf 129752305074196) (lf 7047274537) (lf 7047274537)) (lf 3195157)))) (node (node (node (node (lf 286731) (lf 3260709) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 136354475212896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436399625) (lf 12013928496) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 990879885126008858) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 7315234829) (lf 1080981568782778396) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283796) (lf 140749501890640) (lf 134155184283796) (lf 134155184283796)) (node (lf 132507192107241) (lf 120957285662756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214797321) (lf 1116999921515298860) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 1144046258291195948) (lf 3557072917) (lf 3557072917)) (node (lf 9298167940976811278492) (lf 8117234002149041668108) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 8191345269503022563398) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365609119) (lf 116558433779736) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140509) (lf 1071955126732570632) (lf 8389140509) (lf 8389140509)) (node (lf 15504007331) (lf 8191147080333092323342) (lf 15504007331) (lf 15504007331)) (lf 14167680482238421270592))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1080949682676662296) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 14898937907) (lf 1794253) (lf 1794253)) (node (lf 68726792478821) (lf 999907975236206618) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 3211649) (lf 1204243) (lf 1204243)) (node (lf 11142328850567594819598) (lf 1135039058096914462) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967255) (lf 81372987424776) (lf 8120967255) (lf 8120967255)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 1144021520219095098) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564851) (lf 9298185932829023305780) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 90169349013516) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 1153042459476590672) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207516225564) (lf 102265185058846) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 999876089398845452) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 8781541969884674048014) (lf 134706081079461) (lf 134706081079461)) (lf 141303956250817))) (node (node (node (lf 4764803079) (lf 3342673) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 9150593950447406153752) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 108863664291910) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 90170691190816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 9150611973642008690728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376104027) (lf 792708306576998408) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 120959567364166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521685) (lf 1026938375871692886) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825541145) (lf 1080989269122383956) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051105) (lf 891789697402585100) (lf 53332690051105) (lf 53332690051105)) (lf 2089087)) (node (node (lf 1008911880453079192) (lf 116559775957036) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8657575969) (lf 1062947927880466446) (lf 8657575969) (lf 8657575969)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599)) (lf 3178765))) (node (node (node (lf 92919001325703) (lf 3539301) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550774947) (lf 7822194192156302082076) (lf 12550774947) (lf 12550774947)) (node (lf 102157552558725185994768402) (lf 135804450734160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192090855) (lf 8781541979780278698016) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2080563219) (lf 1116999920575774750) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607917) (lf 9150449846254446313516) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492372788973043740) (lf 990866690986868744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443416757) (lf 140752253354076) (lf 16443416757) (lf 16443416757))) (node (node (lf 990879889489035404) (lf 131956831969382) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 137451705688242) (lf 806225706286743560) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010214945) (lf 8781650055176219508748) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106302)) (node (node (lf 88255274414894044026257412) (lf 138550948364346) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 140746079264794) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 8707754996888236507156) (lf 8121032745) (lf 8121032745)) (lf 3326229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 16108011622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 860241) (lf 13288128563) (lf 860241) (lf 860241)) (node (lf 7449960547) (lf 11811553306) (lf 7449960547) (lf 7449960547))) (node (node (lf 112161730035853) (lf 3391859) (lf 112161730035853) (lf 112161730035853)) (node (lf 11611185293) (lf 1117024659453181980) (lf 11611185293) (lf 11611185293)) (node (lf 118211661586583) (lf 1044957171353976926) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 130852890460196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929289) (lf 878304193998700596) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702591025317) (lf 1080987067548958766) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034719) (lf 792710503452590092) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523833435) (lf 9445723866517553774662) (lf 8523833435) (lf 8523833435))) (node (node (lf 999887088878010510) (lf 98966515908636) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8388976669) (lf 98415686139916) (lf 8388976669) (lf 8388976669)) (node (lf 59930430971941) (lf 108861181181966) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002337))) (node (node (node (lf 1409392645) (lf 3309885) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 7822194189957278826520) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925327) (lf 15570722920) (lf 1925327) (lf 1925327)) (node (lf 1639370194860933164) (lf 1153030364848504858) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 6862999535715749363752) (lf 16040468655) (lf 16040468655)) (node (lf 8120885273) (lf 891787497707880456) (lf 8120885273) (lf 8120885273)) (node (lf 2007251) (lf 127555160834096) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 1026927930309902400) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 9298023806540972556346) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 96766418878476) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 1153043558988234832) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910173) (lf 123155906297886) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 1071955127001006092) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 1044913185855504398) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171569856))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 6862900449926877265948) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302181903) (lf 999907980940656710) (lf 5302181903) (lf 5302181903)) (node (lf 8855504637150434525356) (lf 108862389141536) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 16644595832) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 9298275998224501112872) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 122054918258696) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 130855172161606) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946329101) (lf 1026943873429831776) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 1117024664016584800) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 8781541968785162420236) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711704186634747966)) (node (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 12013699092) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 96766955749396) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293453))) (node (node (node (lf 92368171745412) (lf 3457383) (lf 92368171745412) (lf 92368171745412)) (node (lf 128655344107682) (lf 9297933718055750565916) (lf 128655344107682) (lf 128655344107682)) (node (lf 14698569875) (lf 135804584968272) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 1062937480238071840) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880044) (lf 9150539918246993887276) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053766813) (lf 1071931485487497224) (lf 139103053766813) (lf 139103053766813)) (node (lf 2040055) (lf 140752387571806) (lf 2040055) (lf 2040055))) (node (node (lf 18144022421519) (lf 136355549569144) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140539) (lf 806241099449761800) (lf 8389140539) (lf 8389140539)) (node (lf 141302345474209) (lf 792711602964217870) (lf 141302345474209) (lf 141302345474209)) (lf 2105473)) (node (node (lf 125905424130211) (lf 136352327729216) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 16577200160) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 999880487445594132) (lf 132506789404841) (lf 132506789404841)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442498) (lf 12013830180) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803241) (lf 8560280123490093989908) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 122891) (lf 3260781) (lf 122891) (lf 122891)) (node (lf 59926672416805) (lf 9297996768450533867548) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820693) (lf 129750358917200) (lf 6241820693) (lf 6241820693)) (node (lf 140203773452463) (lf 9445732852826087604256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642887) (lf 131954482937896) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 8412724198492798189612) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 8559928838321111941132) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 140753327095916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915343) (lf 1135043458626453624) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389091373) (lf 891811141637423112) (lf 8389091373) (lf 8389091373)) (node (lf 140752589652128) (lf 87970459942926) (lf 140752589652128) (lf 140752589652128)) (lf 70927023808577))) (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 17047617662) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 1466448) (lf 876623) (lf 876623)) (node (lf 1941739) (lf 14764703770) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577741) (lf 8264916051025648255006) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 8559919828922833928200) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419314353) (lf 999889283538616356) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6789122479188201341064) (lf 1135014320561684532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098977826827436180) (lf 8265006135112823734324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364418591) (lf 999876089398640652) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 8781713137456840015942) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793629) (lf 123155772080156) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658900736126092673052) (lf 9396215820) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 13134604257418583777316) (lf 129751902421006) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304358904001))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 7896161310237346398232) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906611405) (lf 15838666860) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 130849266335770) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745419407) (lf 7084387486198430908456) (lf 11745419407) (lf 11745419407)) (node (lf 696345) (lf 7305631303900850290696) (lf 696345) (lf 696345)) (node (lf 2023603) (lf 990888681219424304) (lf 2023603) (lf 2023603))) (node (node (lf 1946378261) (lf 1008922877850550356) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361316282518) (lf 9298194946625347829824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 9395896332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653533) (lf 1153052355081388112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 12013649934) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 8707908115977032499214) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3211615) (lf 11208351879) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 6862945485923151052828) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040714439) (lf 1112519963132674118) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 129753110380576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369129474381414440) (lf 7822230229749414133804) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967070931) (lf 891787498379329544) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 15838576720) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682645) (lf 1135030264486920288) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 1135039062794535012) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 1062926485121794060) (lf 6510321697) (lf 6510321697)) (lf 141304358887647)) (node (node (lf 29140078370853) (lf 105565196386356) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 1466394) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273498665) (lf 120956211920916) (lf 57731273498665) (lf 57731273498665)) (lf 3293455)))) (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 139652339056726) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 990890335318802468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 10737680410) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1206988890263601156) (lf 3211631) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3020201997) (lf 1080969474154692636) (lf 3020201997) (lf 3020201997)) (node (lf 120960574963860) (lf 130849870561360) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372026984762365821102) (lf 8707655926492527198244) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143619751945) (lf 878307491996762156) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 1080989266438029356) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344076) (lf 6493920523659648335884) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284712) (lf 1044943972181082182) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326807) (lf 86871619387416) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140533) (lf 990890333439754248) (lf 8389140533) (lf 8389140533)) (node (lf 15772459235) (lf 8191093037137563779086) (lf 15772459235) (lf 15772459235)) (lf 70926889394241))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 6346382606463792283672) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063621130) (lf 14765416540) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925347) (lf 15972810778) (lf 1925347) (lf 1925347))) (node (node (lf 113261375774854) (lf 3383707) (lf 113261375774854) (lf 113261375774854)) (node (lf 61027123601455) (lf 1080966175753977886) (lf 61027123601455) (lf 61027123601455)) (node (lf 8120885333) (lf 8781289765007005958152) (lf 8120885333) (lf 8120885333)) (node (lf 1153054011597586608) (lf 8191345250811324891172) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 828750302635262088) (lf 1008913531397734458) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515687) (lf 1080987067951611956) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424395685918) (lf 7305631306099873546252) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846119099) (lf 1044956066809086032) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625612834976808796184) (lf 139648446742556) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 98415686582284) (lf 8523341883) (lf 8523341883)) (node (lf 134706081112293) (lf 8117459183229922230286) (lf 134706081112293) (lf 134706081112293)) (lf 141304224686305))) (node (node (node (lf 738671712145571973) (lf 3178833) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128104447402121) (lf 8265105198911463276568) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 17180917811) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 1044957166320730138) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840614172431630340) (lf 14362894422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040452239) (lf 9298167911833444024360) (lf 16040452239) (lf 16040452239)) (node (lf 8120967193) (lf 738665111048454152) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 8560289146082511536176) (lf 1859795) (lf 1859795))) (node (node (lf 6241361947) (lf 1135023667417153620) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 9150548947436481200212) (lf 8120639541) (lf 8120639541)) (node (lf 6510338141) (lf 129751768203276) (lf 6510338141) (lf 6510338141)) (node (lf 1153060609606910172) (lf 8707908159957497610334) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1008894837821505688) (lf 98967589650476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362543137) (lf 98415820800014) (lf 4362543137) (lf 4362543137)) (node (lf 131407277777095) (lf 990873288056193044) (lf 131407277777095) (lf 131407277777095)) (lf 3227913))) (node (node (node (lf 7305658333200028598407) (lf 3342687) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468579) (lf 6641602571436743295004) (lf 11745468579) (lf 11745468579)) (node (lf 16040714383) (lf 120952453726259) (lf 16040714383) (lf 16040714383)) (node (lf 13503516619794991923246) (lf 8117459193125526880288) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 131954482839580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 9297996777246626889772) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861204) (lf 8707754990291166740488) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549813) (lf 127558113624156) (lf 16980549813) (lf 16980549813))) (node (node (lf 120957017759892) (lf 1117018065000661092) (lf 120957017759892) (lf 120957017759892)) (node (lf 4228341787) (lf 1144052859924365436) (lf 4228341787) (lf 4228341787)) (node (lf 8657838161) (lf 8560280119092047478796) (lf 8657838161) (lf 8657838161)) (lf 140204578824383)) (node (node (lf 88253503491431971867082756) (lf 139650057355316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933327044768) (lf 127555362160666) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032805) (lf 130851816718356) (lf 8121032805) (lf 8121032805)) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 139653010145376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 860231) (lf 891811144321777712) (lf 860231) (lf 860231)) (node (lf 7449976939) (lf 11006148634) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470126724) (lf 3342703) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879686309) (lf 1080987066340999196) (lf 11879686309) (lf 11879686309)) (node (lf 1761367) (lf 140746079264848) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 122056797306916) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825475609) (lf 1135014320024813612) (lf 3825475609) (lf 3825475609)) (node (lf 7852171301) (lf 9298276000423524368428) (lf 7852171301) (lf 7852171301)) (node (lf 9298154428528259072156) (lf 8559955859918876213260) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315186360) (lf 8560280150977884684358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218043535) (lf 123155503644696) (lf 122606218043535) (lf 122606218043535)) (node (lf 3557138461) (lf 806222408020246540) (lf 3557138461) (lf 3557138461)) (node (lf 8634112179769926238370) (lf 8560081961807954444302) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14167680481138641207360))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 6346436649659320827928) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925325) (lf 14899634270) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 1044943972181000218) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1812111379) (lf 3277185) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 6641602578033813061672) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 666607517010395144) (lf 6510272537) (lf 6510272537)) (node (lf 2023669) (lf 11811815472) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 954870336271843392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 1135039059573309492) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 738667310071709708) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067565) (lf 1044957166320730192) (lf 8658067565) (lf 8658067565))) (node (node (lf 10625756967207516225560) (lf 105563719991326) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575599) (lf 999897532962947084) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611234) (lf 9445624756539425865742) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303419248833))) (node (node (node (lf 1543626759) (lf 3342675) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 9372062965723380514840) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465167) (lf 135802974240838) (lf 5436465167) (lf 5436465167)) (node (lf 139104127393965) (lf 738678305187987488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 1966091) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 9150620980841263448104) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 108860778528776) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 122059079008326) (lf 2007157) (lf 2007157))) (node (node (lf 2214830093) (lf 131955758227542) (lf 2214830093) (lf 2214830093)) (node (lf 12953526453) (lf 1080987070233313366) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 8117459182130410602508) (lf 6510338129) (lf 6510338129)) (lf 70927023726687)) (node (node (lf 1008911880453062808) (lf 123156845821996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862469153) (lf 1071955127135223822) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143297191) (lf 720657309608706068) (lf 131407143297191) (lf 131407143297191)) (lf 3195149))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266259734690) (lf 7895981168451274506268) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430150867) (lf 122052099571763) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 9445624766435030515744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 878300894658461736) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544936) (lf 9298023798844391161900) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441811996) (lf 999873890375827464) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 127558247841886) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 1117019164512288870) (lf 1302559) (lf 1302559)) (node (lf 4362559541) (lf 98415417704456) (lf 4362559541) (lf 4362559541)) (node (lf 141302345490653) (lf 81373390077966) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099733975230)) (node (node (lf 88255274414894044227608580) (lf 123158187999296) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 10737836064) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 8781541973183208931348) (lf 136904835916005) (lf 136904835916005)) (lf 3162395)))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 138553901154406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 663561) (lf 13289021510) (lf 663561) (lf 663561)) (node (lf 8255299691) (lf 96762392346650) (lf 8255299691) (lf 8255299691))) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218149) (lf 1135039057962696732) (lf 15906218149) (lf 15906218149)) (node (lf 122609976533143) (lf 1071986465699643500) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363505) (lf 140748495257636) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954912905) (lf 878307492533633076) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322458773) (lf 7084387492795500675124) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701911) (lf 9395453964) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 8560289158177139441734) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581619609750) (lf 102265050841116) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11658630516849915559964) (lf 135799081484300) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 64328745918501) (lf 9530114062) (lf 64328745918501) (lf 64328745918501)) (lf 141304359002305))) (node (node (node (lf 2483134469) (lf 3326269) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 8264916047727113371672) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794243) (lf 15570231400) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517228) (lf 120952453726234) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161191059) (lf 13087522846) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 7084360464600666636328) (lf 97318524477583) (lf 97318524477583)) (node (lf 794709) (lf 74772159610888) (lf 794709) (lf 794709)) (node (lf 2007219) (lf 129754184122416) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 131954483134528) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 1080989267377553466) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 792710505600253964) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 1062977062656868432) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954589) (lf 16107421726) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 806232303759261710) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611172) (lf 1062927584633421838) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506746634698944))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 8412426952121298173980) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449862223) (lf 1112516664597741638) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368015970476) (lf 10738073632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681343016) (lf 9372080988917983051816) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586587) (lf 127552476479496) (lf 6107586587) (lf 6107586587)) (node (lf 7852564565) (lf 140750776959046) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237020685) (lf 131956428505099) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526441) (lf 1135039062526099552) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 9445624755439914237964) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634616894)) (node (node (lf 15235063971) (lf 139649520484396) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 16577101844) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 792714903646765076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221))) (node (node (node (lf 756688309476966532) (lf 3539303) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 6862999529118679597084) (lf 128655344124066) (lf 128655344124066)) (node (lf 8043744303020015894674) (lf 127555362160720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 1071944679627030560) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 1008913530189774888) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880040) (lf 9298113870836938735660) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123709890928845) (lf 1152996279988125704) (lf 123709890928845) (lf 123709890928845)) (node (lf 2089207) (lf 129757942218856) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165847) (lf 138554572242955) (lf 52229017165847) (lf 52229017165847)) (node (lf 3959857197) (lf 9127223304) (lf 3959857197) (lf 3959857197)) (node (lf 140752589668572) (lf 9529671694) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401)) (node (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (node (lf 6912925767) (lf 1112497970349654048) (lf 6912925767) (lf 6912925767)) (node (lf 136904835915945) (lf 1044916484390387732) (lf 136904835915945) (lf 136904835915945)) (lf 3293467))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (node (lf 963883583311200390) (lf 16577232932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 9445723839029763080212) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 7822284264148849655836) (lf 3288702989) (lf 3288702989)) (node (lf 121510330785941) (lf 135805524607056) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017742) (lf 96768029491236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 1080987067414741036) (lf 417811) (lf 417811)) (node (lf 139103053717709) (lf 8781289767206029213708) (lf 139103053717709) (lf 139103053717709)) (node (lf 141303956283625) (lf 140753461313646) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52231030431759) (lf 1144050657881211000) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389091357) (lf 1112497968739041288) (lf 8389091357) (lf 8389091357)) (node (lf 1859683) (lf 7305631307199385174030) (lf 1859683) (lf 1859683)) (lf 70927023611969))) (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 138555109113976) (lf 15503532199) (lf 15503532199)) (node (lf 647179) (lf 974928) (lf 647179) (lf 647179)) (node (lf 16040943843) (lf 14898937882) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 3219847) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130303739076749) (lf 1080958479172468766) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 78074452492296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 1062939679261327396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 720660063086346376) (lf 1144021519816441908) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123072213014) (lf 8412580087702768582708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186958) (lf 1044912086343434252) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 9445795924111591833670) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293663) (lf 16107405340) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 16577036300) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132963) (lf 130851414065166) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751857))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738445) (lf 16577822828) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823949) (lf 140746078945306) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 9297996775047603634216) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 720650712538939400) (lf 8120868889) (lf 8120868889)) (node (lf 2056419) (lf 999895880608383024) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069845) (lf 1026937276360065108) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515577) (lf 1117024661869101120) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 120955675049996) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 8781650099156684619868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454621) (lf 105564391079976) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 16577052686) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118569510) (lf 9932324884) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3277151) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 7084306414808068325404) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893165199) (lf 1153030368271532102) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 130852622024736) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 131954482806808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 8264952087519248678956) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 8117459179931387346952) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 15972810832) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682637) (lf 1144037463741677664) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 1117024664419237990) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 1071933684510752780) (lf 70925010313297) (lf 70925010313297)) (lf 141304358887615)) (node (node (lf 55528357437477) (lf 123157382692916) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119024) (lf 2023450) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121032807) (lf 122055723565076) (lf 8121032807) (lf 8121032807)) (lf 3326223)))) (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 125359358771296) (lf 125905692565637) (lf 125905692565637)) (node (lf 663623) (lf 1062947929356861476) (lf 663623) (lf 663623)) (node (lf 1117024664621465768) (lf 891800691847462938) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1206988891270258698) (lf 3260783) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7315234853) (lf 9298023790048298139676) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364884) (lf 135805658841168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762097385646) (lf 108862657576996) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797333) (lf 131952938606636) (lf 2214797333) (lf 2214797333)) (node (lf 1466515) (lf 9298185928430976794668) (lf 1466515) (lf 1466515)) (node (lf 8265136760400524181660) (lf 81373255860236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445854497302812360888) (lf 1062958370958999622) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282383) (lf 94568200896536) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362444829) (lf 999897532694511624) (lf 4362444829) (lf 4362444829)) (node (lf 15369789603) (lf 96766553096206) (lf 15369789603) (lf 15369789603)) (lf 70926620958785))) (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 7084252369413516525592) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 14764925020) (lf 1695949) (lf 1695949)) (node (lf 2056427) (lf 17180917786) (lf 2056427) (lf 2056427))) (node (node (lf 113261375897743) (lf 3408255) (lf 113261375897743) (lf 113261375897743)) (node (lf 61026184060943) (lf 8265006123018195828766) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167513) (lf 6051198663690790535176) (lf 5839167513) (lf 5839167513)) (node (lf 974965) (lf 8560289139485441769508) (lf 974965) (lf 974965))) (node (node (lf 85231410240267290920763402) (lf 1116999922454822970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515671) (lf 9298167918430513791028) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 720652911562194956) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 1062970465587003472) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756950164884652056) (lf 94568603549726) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 76973800554508) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 8191246159524894654478) (lf 130307766132901) (lf 130307766132901)) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 9150548914451132366872) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465223) (lf 17181335680) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 1071978764487606298) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403384938639) (lf 8486529186987256873000) (lf 131403384938639) (lf 131403384938639)) (node (lf 991257) (lf 8191093033839028895752) (lf 991257) (lf 991257)) (node (lf 1859763) (lf 8781650074967428808752) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1144030866671910996) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543145) (lf 1080987070099095636) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051153) (lf 130851279847436) (lf 53332690051153) (lf 53332690051153)) (node (lf 1139548161054703836) (lf 9445777922907221852254) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8265006124671624773784) (lf 102266124582956) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362477601) (lf 135799216144398) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 1044916484389945364) (lf 131407277777063) (lf 131407277777063)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 6862963500321660567580) (lf 12550791341) (lf 12550791341)) (node (lf 6510223439) (lf 120958292295760) (lf 6510223439) (lf 6510223439)) (node (lf 13503584176538449985582) (lf 8191246169420499304480) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7822230220957885309060) (lf 878307491057238046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839366271999406669852) (lf 8781541966586139164680) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547861) (lf 129757136912476) (lf 16443547861) (lf 16443547861))) (node (node (lf 120957017759884) (lf 1135032463510175844) (lf 120957017759884) (lf 120957017759884)) (node (lf 8254873627) (lf 806221308240166920) (lf 8254873627) (lf 8254873627)) (node (lf 6510223393) (lf 9445723834631716569100) (lf 6510223393) (lf 6510223393)) (lf 140203773386943)) (node (node (lf 88255274414894044227608610) (lf 105565599039546) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027619828400288) (lf 127551335628826) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500738601) (lf 140747421515796) (lf 66527500738601) (lf 66527500738601)) (lf 3277077)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 126459138850916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581641) (lf 98418102501424) (lf 581641) (lf 581641)) (node (lf 7315742819) (lf 891802890870751258) (lf 7315742819) (lf 7315742819))) (node (node (lf 112160656171140) (lf 3482023) (lf 112160656171140) (lf 112160656171140)) (node (lf 11879686285) (lf 1080989265364287516) (lf 11879686285) (lf 11879686285)) (node (lf 6376054855) (lf 1071977669606621276) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107185) (lf 127554355527716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929301) (lf 1144021519279570988) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568007182266614972436) (lf 9372062976718496792620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9298167940976408625308) (lf 9445399575458545303564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523849851) (lf 8707854103567829532742) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 16107372568) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389042221) (lf 806225706555179020) (lf 8389042221) (lf 8389042221)) (node (lf 1876069) (lf 8707655914397899292686) (lf 1876069) (lf 1876069)) (lf 141304359002361))) (node (node (node (lf 1409359877) (lf 3195197) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 6641584554839210524696) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695939) (lf 16577708126) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 1062958370958917658) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812127763) (lf 3309953) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 6862963506918730334248) (lf 12819243183) (lf 12819243183)) (node (lf 991319) (lf 8191020976244990836744) (lf 991319) (lf 991319)) (node (lf 2056437) (lf 120958090969136) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897410068490) (lf 963877535526600768) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466519) (lf 8265006138411358617658) (lf 1466519) (lf 1466519)) (node (lf 140202699612375) (lf 8191093036038052151308) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658067549) (lf 1062971565098647632) (lf 8658067549) (lf 8658067549))) (node (node (lf 10625756967207516209176) (lf 116558836432926) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575583) (lf 1044933529236733964) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040484) (lf 990869989521752078) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 9482770506747171700960))) (node (node (node (lf 2617368583) (lf 3178845) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 9372080980121890029592) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989319) (lf 990900781685899334) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167116) (lf 96767761055776) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626131) (lf 1966147) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189365801) (lf 1117024660258488360) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087635) (lf 9127460872) (lf 6376087635) (lf 6376087635)) (node (lf 8389599349) (lf 127556637229126) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521677) (lf 1117010368419266646) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 8191246158425383026700) (lf 8657838175) (lf 8657838175)) (lf 69827243663455)) (node (node (lf 1335331) (lf 16107536428) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 806234503185203220) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 90169885884436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244301))) (node (node (node (lf 756688309476966532) (lf 3408231) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128654538801314) (lf 1080958479038251036) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698602707) (lf 122057803939920) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090799) (lf 990879885126402080) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671562903) (lf 878304193193394216) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 9371810775139363586092) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053766869) (lf 1044909887320621064) (lf 139103053766869) (lf 139103053766869)) (node (lf 1040503) (lf 129757271130206) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454287) (lf 1135033563021803622) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559533) (lf 806232303356608520) (lf 4362559533) (lf 4362559533)) (node (lf 123710025212065) (lf 666610815545278478) (lf 123710025212065) (lf 123710025212065)) (lf 9445881518900173848766)) (node (node (lf 95119098552483) (lf 125357211287616) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 12013797408) (lf 1728707) (lf 1728707)) (node (lf 128108608659625) (lf 9445624759837960749076) (lf 128108608659625) (lf 128108608659625)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 139653412798566) (lf 3154452519) (lf 3154452519)) (node (lf 7047094281) (lf 13288529990) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 1044931877552914458) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 6346436652957855711262) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553951430) (lf 76974940848136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419347177) (lf 8191246171619522560036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349909) (lf 1008913530995081268) (lf 101715631349909) (lf 101715631349909)) (node (lf 828761849185206420) (lf 8264979113515059462196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690001951) (lf 891789696731136012) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 8707863110767084290118) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581619609742) (lf 105563585773596) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 11658900736126495391788) (lf 806232303625043980) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 107598678076773038304280612) (lf 120955809267726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358969585))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 1080958478769815576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925315) (lf 16577790056) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 122052099571738) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 945853788350218387) (lf 13087604776) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015240155279) (lf 8264952085320225423400) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967253) (lf 999873890375385096) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 130853695766576) (lf 2056439) (lf 2056439))) (node (node (lf 2214830107) (lf 1116999922857476160) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 9298122889031309770816) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 8191147079233580695564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180253) (lf 1153049056546455632) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910169) (lf 139648580960286) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 1112477078420455438) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1071934784022380558) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392))) (node (node (node (lf 11208302727) (lf 3293533) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 1080950782456741916) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 1062958375723958342) (lf 6375989263) (lf 6375989263)) (node (lf 9298226494919463764140) (lf 120957017227296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681343016) (lf 9150368781461153497132) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 129751499767816) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 14764703824) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241361941) (lf 131956428505155) (lf 6241361941) (lf 6241361941)) (node (lf 12953526425) (lf 1144046261780856928) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 990868890010124300) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711701987074490430)) (node (node (lf 1368227) (lf 116559910174766) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 891811142442729492) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 8560081965106489327636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383))) (node (node (node (lf 92369178402950) (lf 3178861) (lf 92369178402950) (lf 92369178402950)) (node (lf 1417261) (lf 1080962877084827676) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 135805256138832) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 1153009474127659040) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564863656) (lf 8265105209906579554348) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218709) (lf 6493893502061884063756) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 130857453863016) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165839) (lf 138554572243011) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959857181) (lf 12013600776) (lf 3959857181) (lf 3959857181)) (node (lf 123709958095008) (lf 891790796242763790) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841377)) (node (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 135800424103968) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 1062930883168305172) (lf 136905372803301) (lf 136905372803301)) (lf 3326235))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 123159664394326) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177349128326) (lf 98417297195044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9150666052579048063144) (lf 8781650059574266019860) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 7315267629) (lf 7896071240443822080028) (lf 7315267629) (lf 7315267629)) (node (lf 134705007206549) (lf 130849266335795) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017710) (lf 7305703376888051138596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 9298167914032467279916) (lf 1482931) (lf 1482931)) (node (lf 121510330736797) (lf 666609712409772044) (lf 121510330736797) (lf 121510330736797)) (node (lf 141303956283577) (lf 990900775847329862) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86441664369572614550765582) (lf 1144052856904466556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362510381) (lf 98415418146824) (lf 4362510381) (lf 4362510381)) (node (lf 6913040483) (lf 720654011073822734) (lf 6913040483) (lf 6913040483)) (lf 70926889590881))) (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 139654620758136) (lf 11745419427) (lf 11745419427)) (node (lf 876611) (lf 2023504) (lf 876611) (lf 876611)) (node (lf 16846282987) (lf 15570108442) (lf 16846282987) (lf 16846282987))) (node (node (lf 95668115988614) (lf 3416479) (lf 95668115988614) (lf 95668115988614)) (node (lf 1062946280693858444) (lf 9371720695450234617886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272597) (lf 639585919246123016) (lf 6510272597) (lf 6510272597)) (node (lf 1153054011731837104) (lf 1071946878650286116) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828750302635278484) (lf 878307492936286266) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515699) (lf 1080969475765305396) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 1152998479010938892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 9445804931310846591046) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293661) (lf 136349911810076) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523358271) (lf 891811141905858572) (lf 8523358271) (lf 8523358271)) (node (lf 128108474425509) (lf 140747018862606) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751841))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 1080980469002698776) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480269) (lf 15973376110) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 999920069864292378) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226767) (lf 9298023796645367906344) (lf 12819226767) (lf 12819226767)) (node (lf 991329) (lf 90169080578056) (lf 991329) (lf 991329)) (node (lf 2056403) (lf 1044931877553176624) (lf 2056403) (lf 2056403))) (node (node (lf 1946378253) (lf 131955623100483) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 1135039060378615872) (lf 4362543157) (lf 4362543157)) (node (lf 9371950412022486253726) (lf 122055186694156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153060609606975724) (lf 9445732885811436437596) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454617) (lf 16107503656) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592305) (lf 891811142040076302) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777123) (lf 891794094777647124) (lf 131407277777123) (lf 131407277777123)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3293535) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123400) (lf 1080956280014962716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040845519) (lf 1153030364848906310) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182222) (lf 140748226822176) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7822230220957885309074) (lf 1144021517937393688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 9297969755648862617644) (lf 106114751783081) (lf 106114751783081)) (node (lf 1126021967399051474) (lf 8191246156226359771144) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16980549861) (lf 17180917840) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572181645) (lf 1035953271707844708) (lf 121506572181645) (lf 121506572181645)) (node (lf 9150449853405299277976) (lf 1135043461646352504) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555735073) (lf 1152998479011381260) (lf 53332555735073) (lf 53332555735073)) (lf 141304358756543)) (node (node (lf 55528894308389) (lf 16107601972) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119008) (lf 108863664209946) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500754985) (lf 127553281785876) (lf 66527500754985) (lf 66527500754985)) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 16107962464) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047094343) (lf 1071955128611618852) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621449384) (lf 87966299193370) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 1080980469271134236) (lf 59926403915789) (lf 59926403915789)) (node (lf 134154714497172) (lf 140746078945331) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372022478413690945710) (lf 11006509092) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677893641) (lf 131954482970668) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 1135039059036438572) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344028) (lf 666609716033650700) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 1071965570347958342) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326799) (lf 105563317338136) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389140525) (lf 1044933528968298504) (lf 8389140525) (lf 8389140525)) (node (lf 15772475619) (lf 792711605111881742) (lf 15772475619) (lf 15772475619)) (lf 14167680482238421467232))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 7822122132363240767512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 16577691740) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 990900775847247898) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61027123585039) (lf 1080990365010149406) (lf 61027123585039) (lf 61027123585039)) (node (lf 794711) (lf 6493920521460625080328) (lf 794711) (lf 794711)) (node (lf 958563) (lf 8781650068370359042084) (lf 958563) (lf 958563))) (node (node (lf 85232590831888008332066826) (lf 1135014320964337722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 1080989266974900276) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 8117288045344570212364) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 1071977664975962192) (lf 2072701) (lf 2072701))) (node (node (lf 87046201075363972919820312) (lf 98966650126366) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341855) (lf 990890333708189708) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 8707754993589701623822) (lf 134705812644005) (lf 134705812644005)) (lf 141304224555201))) (node (node (node (lf 1006706695) (lf 3293521) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 1080987066072563736) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 17181892736) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590605) (lf 1062977062656868378) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371656237060) (lf 15302418532) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458745999) (lf 1080989266169593896) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 96766150443016) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 13288210502) (lf 1728691) (lf 1728691))) (node (node (lf 2214830101) (lf 1008923977362178134) (lf 2214830101) (lf 2214830101)) (node (lf 8120705081) (lf 9150593983432754987092) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 140746884644876) (lf 70925010329693) (lf 70925010329693)) (lf 1153060609204256988)) (node (node (lf 1008911880453079196) (lf 105564659515436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8657575985) (lf 1044933529370951694) (lf 8657575985) (lf 8657575985)) (node (lf 128108608413863) (lf 87970862596116) (lf 128108608413863) (lf 128108608413863)) (lf 3293449))) (node (node (node (lf 9740061028098481635332) (lf 3424613) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772016813) (lf 7084324429206577840156) (lf 15772016813) (lf 15772016813)) (node (lf 184724396580942) (lf 120954265763920) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 8707755003485306273824) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237015) (lf 131951999082526) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 1080969475228434476) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441861148) (lf 9445624753240890982408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547829) (lf 130856648556636) (lf 16443547829) (lf 16443547829))) (node (node (lf 120956816359564) (lf 1144039662764933220) (lf 120956816359564) (lf 120956816359564)) (node (lf 11585104751532957909018) (lf 806222407751811080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838113) (lf 8560289126291302236172) (lf 8657838113) (lf 8657838113)) (lf 9445881521099734106334)) (node (node (lf 88255274378863047984037892) (lf 16107651130) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 130853897093146) (lf 581699) (lf 581699)) (node (lf 7047258153) (lf 8191246162823429537812) (lf 7047258153) (lf 7047258153)) (lf 3293461)))) (node (node (node (node (lf 548899) (lf 3522857) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 16107995236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047012361) (lf 990890336124108848) (lf 7047012361) (lf 7047012361)) (node (lf 8255283307) (lf 90165322481690) (lf 8255283307) (lf 8255283307))) (node (node (lf 112161729912964) (lf 3359091) (lf 112161729912964) (lf 112161729912964)) (node (lf 15906250925) (lf 1080990364875931676) (lf 15906250925) (lf 15906250925)) (node (lf 122609976631495) (lf 1153042462899437660) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363561) (lf 129753378816036) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84122774184073) (lf 1116999921649516590) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 9372080991117006307372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 720652908340920332) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 8781641079862801956934) (lf 8389615675) (lf 8389615675))) (node (node (lf 855771900802154638) (lf 94568469331996) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389042205) (lf 666609718650896396) (lf 8389042205) (lf 8389042205)) (node (lf 59930162520101) (lf 8781442890692871716878) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002353))) (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 7084324427007554584600) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794255) (lf 15570108467) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 1071965570347876378) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5570256915) (lf 13087473688) (lf 5570256915) (lf 5570256915)) (node (lf 11879702671) (lf 7084324435803647606824) (lf 11879702671) (lf 11879702671)) (node (lf 712729) (lf 9127018504) (lf 712729) (lf 712729)) (node (lf 2007267) (lf 122057602613296) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 1080969476167958586) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 8707601870102859120652) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389501021) (lf 1071978764487606352) (lf 8389501021) (lf 8389501021))) (node (node (lf 88521357631641) (lf 117658348077086) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114341567) (lf 1062947927746248716) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004452) (lf 999877188910710798) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506747171700928))) (node (node (node (lf 4764852231) (lf 3195229) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 6641539521041959993372) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 1112510067527876678) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167084) (lf 792721500716531744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 1966275) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 1135039058768003112) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255168603) (lf 120955406614536) (lf 8255168603) (lf 8255168603)) (node (lf 8121131061) (lf 129755660517446) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241394717) (lf 1135024766928781398) (lf 6241394717) (lf 6241394717)) (node (lf 12416622745) (lf 1080990369439334496) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 8707754992490189996044) (lf 6510338081) (lf 6510338081)) (lf 115457138711704186634747998)) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 9932529684) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 738671708118220820) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260685))) (node (node (node (lf 83572078723204) (lf 3424615) (lf 83572078723204) (lf 83572078723204)) (node (lf 128655344124076) (lf 9150359765465805717532) (lf 128655344124076) (lf 128655344124076)) (node (lf 14430134419) (lf 122053777408080) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 999887084515360800) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 1080961229026328744) (lf 1080980470344876076) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510733455517) (lf 1062924286098538504) (lf 121510733455517) (lf 121510733455517)) (node (lf 974951) (lf 130856782774366) (lf 974951) (lf 974951))) (node (node (lf 52229017165851) (lf 136355548954691) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559517) (lf 806234502379896840) (lf 4362559517) (lf 4362559517)) (node (lf 141302345490593) (lf 8559955861018387841038) (lf 141302345490593) (lf 141302345490593)) (lf 9408965512754617893054)) (node (node (lf 99517145063587) (lf 16107700288) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 10738393120) (lf 1859779) (lf 1859779)) (node (lf 136905372803303) (lf 990873288056635412) (lf 136905372803303) (lf 136905372803303)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 16644964472) (lf 6912548903) (lf 6912548903)) (node (lf 860169) (lf 16577511494) (lf 860169) (lf 860169)) (node (lf 15906726115) (lf 13288128538) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961448981879698046982) (lf 3408249) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 9297915704756752678942) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 7305541231908302716936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057856689) (lf 8707755005684329529380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094446217) (lf 131954483036212) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296319140) (lf 8412553066105004310580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701855) (lf 76971182866444) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 8781650087062056714310) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552427150) (lf 116558702215196) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11658900736126495326236) (lf 9395658764) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 13134568226422340206628) (lf 122055320911886) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304358969537))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 9150359763266782461976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925339) (lf 15838576691) (lf 1925339) (lf 1925339)) (node (lf 1639378441399468076) (lf 127550328799258) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 131404458762415) (lf 9150395800859894513704) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510256153) (lf 1044909887320178696) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 140749300564016) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 1135014321366990912) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 1080987068756918336) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 8560081960708442816524) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719085) (lf 1071986461069115472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954585) (lf 94569274638376) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 806234502782550030) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 1152999578523009038) (lf 61029942616135) (lf 61029942616135)) (lf 9482761497348356702400))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 9297870667660967264284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731087) (lf 1112518863621029958) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007367613317292) (lf 122056528871456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136316053) (lf 878294296514854936) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369121227842879528) (lf 6862999537914772619308) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832853203) (lf 130851011411976) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 14898937936) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241361933) (lf 131956429316192) (lf 6241361933) (lf 6241361933)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 999876089399083020) (lf 6510321745) (lf 6510321745)) (lf 141304358985967)) (node (node (lf 1859747) (lf 16107552814) (lf 1859747) (lf 1859747)) (node (lf 141300197695649) (lf 990890334245060628) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841)) (lf 3211535))) (node (node (node (lf 92369178402948) (lf 3195245) (lf 92369178402948) (lf 92369178402948)) (node (lf 3288703013) (lf 9297969746852769595420) (lf 3288703013) (lf 3288703013)) (node (lf 6241820755) (lf 129749620490291) (lf 6241820755) (lf 6241820755)) (node (lf 132507191861423) (lf 8191345248612301635616) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671546503) (lf 1035935127954047016) (lf 10671546503) (lf 10671546503)) (node (lf 1466419) (lf 1080981569856520236) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 78074720927756) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 140753058660456) (lf 2023639) (lf 2023639))) (node (node (lf 52231030448159) (lf 138554572824700) (lf 52231030448159) (lf 52231030448159)) (node (lf 8389091381) (lf 9127780360) (lf 8389091381) (lf 8389091381)) (node (lf 1153045214564941984) (lf 78070694494222) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841345)) (node (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768159698950) (lf 1062947929088426016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388457) (lf 1071938082557263892) (lf 132506789388457) (lf 132506789388457)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p34373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x361483a85c519ce33b45c28cef0aee1d8c2a1854109c602a403084a08b8b3614228844f089617146308f1f0ebb0b2c05645c588a2113c2298e9f2102427c169844b08463c9c7928c670e9618ec43f80ad1442229415486ab0cf219f440e85df143628a417082df043e17141d3875d10ee22844574c6188a2113c2298e9f2102361484f844b0aee3e5405480ad00c6018415482cb084a108c2108c631e463184819863b03a2073c43e887f1102041c09b81611146229444d8df31c6e1fcc40e87eb016600d406282e106e604ca7cad0931aae3c542368f94a127108c210863b20fa220c6a98d1d111e052c42d9092a13f112c84e909f2142422478e907d1aa94286792907d1ab5427e791907d1ab14276837801b0151361622984511d3e4204227844b0846108483a841b1b0a33ac847863b19ca159c0ab909b91063e442775099815e009c84bc6290881425614c8210a12711b4277509189ba150a847cce719da33bc844c4dd0ec64222846c44f08a2112c21284231ce639b473890550ec639ac845c4dd211315cc2a14e9f9d3e0a1c6d74e9f84fa09fc1438e9f1e46421e1658629147d36166c2907519854206840908588a63662841c6e90e8d42062118ed70c7621fc452881d08960f3c17082a9015941fe0ab84eea0fb00cc833507b873e41e61b490778c5209ea83ac059015141ce0a9808c9f2b1094210815f1f2941c628189faa0db108c8368f1ca0df11140b28094a0db0a1c31d46738ce61a9a835c033011541a680e884ea0cf108c81e50658dfe1bec2a35063886210b4830c6ff0df614f282fc4330586077413a505d83b200ba82dc3330d9a175a82cc25300f5415e16080aaa0ab39bc81d8d2aa0a7063c70647f9911e1fe2828c1d9054d3eb634d868a81e304c409980f11f5a061a827c1d904f541362b68d28a097157c824c56d1cb9411e3b18542a08b017c203504384763e82820c433085a1a5c2e58684a07f076410a4ff390fa221445188690fe61f647f9503da05a022a81dc7370522057c81cc63b1eca023281bc63b206b151442e503387b20f7c1a15031885e40be186830b005d40b67b2863aa057157c2b68e7ea053157c6b44f9f806608fc7cf50278b96101a812c23100f506a608381a9204701ec11882e2a0431efc33e87b8a03f0b2c055501d90d2208280dd01b203a154c2af8f46a03b406c798854b1e71406e2aa856b0ac23ca280cc25d202f047c03d4f8f88863e3a80ac08100720534044501380f201dc1b08126a02306240c68342a01f00e40478f650c71151643488848a83151421b85408cf710e421f853e8ce719ec3398440a01b03f424f4fc78df60ef47e347738df61dca805c7230e8d40261b182668fbb0c1c06c835706411f1e3ee88a30f8d401e1968329033d40162ba8510a0071f6c41e88508f97226c3e547138df21c4a800c8a510fd3e0637c8f809fff180c7fe48ab865a0ca40cb48a9915622a27fec6f906c61c327fdc4d9030604ba7fcc33907d53fde0e283e89feb02cc0974ff38112000c0974ff1825e3fbe7b487d09fdb04047f5c47309413fa643088a310953f9e19482609fcb17e47f1c2250bb13f862d286d09fbf1be4300870c9fbb0ed41f54fdb87821a220cec6e703393eb61928fad0ffd209e0ae8d208f871f0c4134fd98df61c743b74fd78c961d2a7eac6e70e910c8e18383229fa71c743a34fd1860e0d4c1904fcf8c8e085a0cec6430e8d06660cc833903393f360d687d31f97229440148958dd61d2243cc89510f1225e37c86e506b21c323e2c7c5112e1ac27e4c5890bb13f1e394877290e722ac4394fc586121bec39486d0863f0c1c18f4fc38e3a1dc27e0c623147d3efe0b181d2947f076413a4a39947e12f451c4fa781f204a25b4c1d7045d1fb644787ec8e9f11cc247431d860e0c723a5c74f0d6a1d2a532ca6515760df45614b678dfe03e4239849e8b771be43708a488b6b1be47d343ed8dfa08a42c885d6825716d435b85ba824b04ac196812487d30fb419483e8968b2d145b3877f16d13ef61b082669f7705847dcc04501290f761ee83d706853ede1528447008e025a7dac35b04ce3ece19b83e49f631114022816701293ebe40c8fad914220aa203c3f3080d124637c83630e25122e24586b909213eae35a86c70911176e14f809684d308942ed426384c60cac1344a4986c61c42522ca45149229342538a509f53037c2474fa786ca1c42522ca43149612ac5224a43896212f45214fa5845a16242eb4fa38dc21c2a7d0c03b05023e7e0458f9d85be3e6e3e988a510393e6605480ab00f201dc08083bf06c23d7a7cbc2b90d113e5604684ef1f271f5c7c8c88f10b53e3e31184409f1b18742204f8b83be1b427c4c29d0cb13e1e08d80e2902721a44094f8589c61b427c1c2ad01453d8e01d8f63011702040454f818dbe1c3a051c08301453dfe15b80aa9efb009400f825b00f13dee03c807706c209827bcc8a71131210645188409eef093c03c4f75805a00942e584069ee7015c0514f7184ae01e27b7c7d11edb228c3ee4f6b82320d0a7b4c8a30fe53d9e3fa88a50fbd3d9644288690fb13d8e0f78f618faa203e44d880e9ebf1bf411283429ebb0ef439483709eb711ac0574f598df61a0c7abc22d0bb93d5611285d69ea703e424f4f5180ce102a2e0c5870b813d3e0fa8201005d) (ReplayFast.packedGroup 6 0x339e165881899cb1cdc4d1c41b19c911b6227845313461714397844b088a11b40b28bc91e1e36b4634d0b120dd2f2626e900488db268c22984511d3e113c2368e6d179205cc6348e30993f00fc03c4c69879a114c2278dad027a37bc7fa87f31146206c40082e3035608c4083810b193e339a5e4c44f0896114c6d690751791202e41e880a9793106c673446d9346111422884530b8a1cbc22584dd08da36bc5e48db10e6634aa236c45308a23a7c4d185c50e5e11b40b9819318d21ccc7378e350ae204f46aa8803114a1fd47fa8df098d3137422282d3089633b46ad83e91ce631946348e39079a04f46778df502ce144c4748487090a354c2204cef9fea1fcc451881b10020b8c0d58231020e042c64f8cee9ab713742b987630a1614f46acc6ff1fd5354e31386250da133b626e84451e4e39c471b8573079a04f428881671be63fd43f988a31036200417181ab0462041c0858ced193f016401f807488db171439789a308a211b43998f2309ba327a236c4dd08da327e222844b05964262236c44b08a2113c83a908f09ba11147938e710ae60f34288850b026e059c23e8df31c6e042c0598035018e1fac44d880508da06d24d1c5c50896109421189a31aa6356c2298451089e35646ab90b31b52435c6d9818f0ec636ac83a843f193e374481d82cb0d161a5c20e8f209ba3112c165868b0d2e10747894db3884a108c86c4dab831e411a6d4c7330e6a3c526adcf0d0e6e3c1a6acc5c51346354c83982d308961094210845308a242cc6ac83cd02a62e143ec87d10fa621a445188a510421fcc40182e10552355c05681731aaa159c71790a30261355e6d787371b55354e6ab87371aa53566212842320aa39aa6aac3cd0361354613d8025015d268e4d1906298c340cc1a187090f7d268e4d18ecf0896114c2288c611b5e3c8c0c7875c98c3114c6308d989a3b10cc10b830f07360da413d4c618896063c2e2873318c2422476d4c6188a23b624d1d0730896268c6308d511cd23c245c28153079a11743ec87d31b5221a4452882110060b8415480ab00b2431c6714c61a0e6112c229844f1cda36b46aa83cd170a054c3ec87d310d22294410880305c20aa405580ad00b205cc6308ce69347268c7674a1b808201ea4d1c9a320e6112c22984511a3a35646d78e6f1aae3c8c1e68b850fa622944018a1b0eba15c40b981b09ab3114c22884dd13461714397844b0e66286c5e48db11a5736cc2b98ba9a1121d8c2858fed0a79286e68e845120e61714397844b1a562ea41e68b850fb21f4c43488a51042200c17082a9143602b25d4c4dd1752356c6ac857321121d8c288850b032614f47ca81689a57114426e844b211a34ac7398e7120a641b42b987630fa214f44518dd09347268c2298ece9347268c831cecf089e3b4a4d1cecf1a3a418c4d28e5905a60f344ce83e90f6615b44d150639b321404831850708a241cc169844b084a39641e68ed90eba05cc0ca819302d20b2c05580230036018c87580e9020e06ac40188a50fa602346a050eb860e0d0c1a98317054e273a874c2e103620aa40b980ae9e1f3c7c787845b1e113c7e228844f1e3d439e34b868aa1cb02cc06250e389ba42247e98542a1c3041c07250df83be09ea823c577208d17162e28ecea1bb1db42a150db8d6e1b143a650d99e3a40ec78850d7884a108c6ad8f2520763c6264fc4250846327c675903b19c943563b1868aa1a71b7c3a64cb9808e32e2868c3f70da1433e01f8094a19718a486550cd89ba425a865c299147d43260ec8272a18f155c08881b4a18b07641084835914a20d2861cac506e62b02860c35d07c542fe2a784eea17b1094210887d110a228c43487f30fb204bc001808e9feb10942108ff4a177228c3f990a9026142e615490b7878a0b8285ac02520ed42ce21284231e46356481d8f16a163006c80f4df19f6237c2857c44b0eb942b623e84f0a157011c0ec90949c1b0a641394d1d9c1a34746954e0d82a6051c706509f911e20da839c287050a355a3edc83d0fb517162e29084a0db10940a3808c943705cc50d4b85884a41ca2e2c5c502e6113c228842508422e140c78f1f20da38c443e88a30fe642ac84f8d54a157112c2128421215204c40a581431e2237be7d88deea1530da4165862904f600940554ff3884a108409d8ff2a14f1d8c26e844502ce15cc2868f950a79330e02c80aa99730a6404d4c61822206aa403c88f100d2e1620d845308a23a7c2e2817318c2330c1e68cb9027a2e1265cc44b084638d465c863b00b221fc05588a50552428640e82e0970b112c2118b850c7642846754b85879a2e1268ec153027a3472852c8a30fe604c416590a386d24146314827b20a209da661c45308a23a7c2e2817318c2112c66190a180b2407a84fc1471fe5424e4528856a1030b8417182a9047e3c84412c697103318a434546ad8d5a228440c82b08d5b20ac41283250d5a0c526e8c7f30dfe13740c981730896109421090530596361409a8131016604dc6e8850d1f2b12142504d8586d235f6314827b005a1102633c02520f5318622884231e4639c471b863b079a04f45c2c87f114a200c50dc56d0361171622984511d3e113c2258423084242042e28db11b5e36b46d990890c7636ac441888f10b635f443bc14b0abe13ba2e2c45308a23a7c840844f0896)) (q (ReplayFast.packedGroup 6 0xb4c1f4844520ea41944c788e91516110433986750c4e151c057806109421ae423987470a25263e1e68167024a2ea467d8111131d17162368a8d0ae638d20d7cff5021a1fcc2e281ae975b10546794b858a92116422682d3175a15cc1f48b851a0236ec6c38dbf02a60f344ce8ba98e6641c25c2c549175a15cc226844b17fa0f346478d63050a054c5d48b84991f113422b8549175a15cc5fe83cd08b20b4c2258423050e35f40b98c8f0e6618ec43f8885114a21a440187d9170a38c46aa4d7d87d202b46be8e3982a638c609e8d1e9afb0b2c62acf430d4e1ccc5458503168d2eb622c8455089a112c6af8f351b6e39dc1448153079a38c45d4c7d90fa621a4452882110060b840d882a902e602b2546c46d08ae116422a844d05a6112c2118ba907d22eb45468db71b7a36ec6c38dbf050e0f34399863b10fa220c451888f0fe620dc62a81731afa361609e8d7e9afb113422c8d7f08aa113422c8db709ba115c6de844508963fd46ba862902ce23a42204c5589ba11142a18c55073e04dc288850d0dd2438a62ac44506d218a46be84410cfa24ea546cbad05a60fa422a844d0896108c6c28f391e6a39dc39983cf050e18ec43e887f1106228c452888f0fe6207441b8c5502e638e422a8457089a3cdc225842508420e7c1d1830f1cd638f47fa812f1bf202c4022816701d613d45464e6b86d211147354c559c720e8c1878c549b0b36147374e7384fa09fc8438ea49ce30e7c09888339ed220ca737c44d1dc5361626e8bad05a60fa42268423050e356c707863b10fe220c452888f103a20dc6c2813d1c4136162268d849c5f115c2268e431fea37fa6c2c3cd088a0b4c22589f70d4e36140b38a8d11d2143422086e90c4e1d1a707c44d0e663b9a6adc44d1cb52eb622c844d0846356c5d68d011b76361c6df82890e6640b45c24d5b88aa11342118d5f1e723cd41448733205a38c25d6c45708b2113422584dd17fa0f345d68c9398fe320c6b18285170a1f64434882105c20aa4056817306a239025d6c3cd08ae11642268423050e356c0b98c8f0e6618ec43e887f1106221445188a5111e21a43f9881d106e1f645c282e305c22eb468f813d0563087422b8459084a10841cf83a306060d241d4812f016a0ac2647cd671926323c1a88e449ab70a1c1e682d308ae11342258423015a150c1548d5b0e6618ec6d4c87f114a42826adc3e91e86324433e8da897fb108c73c8e7d1a5a0a1c399863b110a21a43ec8bfd028e383a5fec42501192ea6236845708b21154226844b175231fc6408f35190636ec79f8e7909ba42240b981951c820d446b184451ab61cec1b88e6a86a304f41e6842508420a145c287d90fa21f4c43488a3114a20843f9880305c20b8c0978131035608741d480b506a20ac61928faf05612ea6236845708b21154226844b08460a1c5d4863b10fa228c3f98e2f17fa2f346db8dbd1b0e13743b190890a7a05cc08090a71aea053c7fa8d7e97fb2ff471a4e6d98ba1b4262ac3cd20ea33cc17082e3055208c411c80af1d46006c012909497fb111421182870c76220c447883710fe229440e880310fa228c3f98457089a112c26e8bfd18aa1d8c844853d03261bfc8538d849cd70b2c6be4d859c6e0f3417082a91b0938de09e814f1b9136162258d85073d31561e6844b084a108417082e30552330c67c82391d4e011c05681731c8604f462a812f074606ac6ff80b1061e041c0b380e297fb115c226844b17fa39ec84481730326383c8538dd302863fd2717c423050e2ea431d888510d21f642368459089a38c47178d01170a361a718c455089a357c5c28e769c5f11b41438423175218ec44288690fb238c443f88a5103a1134169844b1c5e422439d8173032a38dc1e68b8505c22eac154837120a139a62128421170a347c09e8ff5025e0e8c0d58d0f01620c3c08380e69c6f34b47078147217938c622b844d1cf62e146b24e2f9c5e11b25d4c46d08ae116422a844d08961cbc7188445175238c4397846d1c6e38d271cc13d1c7938de222844b1ab6115c2268ee497532f346db8dbd09ba2ea2718ce3108d938d622a844d1dbd38c622c844d1b361cbc22a844d1dbe38be2268d4308ae1134169844b1dca42246d981730d2e0a1c22684231cb6388477083cd170a3fcc3ec863910d220842f782e29b671d8c6d94df58ade06c26f9c0f5202537c62ab8111035937be849884c9ba321fc452884c9b671eec3da835f07c606541678543087e1a2a6d8c7bb21721a2a6d7c2a905c1356e84481931ab536a657782a7059618a40ec827b1eba1a2a3f4c8a50fd1355e19c83e29a570da41cd4cef8fae201c0da4ced8dfe3fb2675c89b0fd5339601c8d4098bf076410b4c5d87ee18ac2204c578c5a18ac368446d88da3b3a62ac10b1fea268e0d588098fe61716451880088db1714225845308a2113c2368d57134620246d4872f031e02b4054806300c2315439b8c5f18ba3c8c6728f2498ab063c62a8c571e2e3c64672d033059e15dc3b187b903a20d941a149a39e221cdc78e48098b8a114c2368d571b52114474f844b19ca05cc4d18e6f1e2a3c8c79283cd0ace055c3b182cb1aaa330c4048ceb10d2208484049a388a2112c39b8f170596330c4d14ce58b8a114c2368d571b521144225907519ca3c8c7928ceb0ec6107479086970896) (ReplayFast.packedGroup 6 0x1cd47a0903311310f1e236810901e20ff42268319110a112c21183c7089a112c3998737113231b479883d91b5613941b8867087fb113418c888508aa112c21283fd1abe31d463c8f3520fa023439787330fb23ce4434857910420b8417182a9047e02bc799806300c21a5c81987bb0eca31821fec44d0632112c8448ee3089a221422584231c1e0f1e31d887f11062294447881d106e0b841548c67015d03c6225810920ea11b42268319110a1094211882501e23284678903b19ed03c6236810906321134442844b20ea209422a842508460ff4236810906321134442844b20ea20941e383c9079e0f140d0845908aa10942108899151a31fc6418d631e821d8c6d5808d087e1f643e88e4110d2228c33988210fe603c411a82df082e0aa48738f3a951b0424236844d089641f46b385770ec636ac2728b3d0e9a1b7c54687bc967b1eec546c697131f105c6b04899889a1cbc44c87371e8215dc3b187bb0d2e105c79d4899889a3cc42bb8763131e1eea412c3cf08aa1134225882519e6422467d4885850e39ca412c3c707920f3c1e28455089a10944428d5f1e6a3ce483e80330af202341bc87d10fa6228c45287f30f9238f4226845518ee31cc02881a108b2109421080f1026608d4059806f104a37e2442c3cf089a112c8448ee68633115c2268d650632051c72143198846113422b8f3f050e359422584551e6e063c83a8cf90066022c3ec8869110a18e42ca87d3114a1f243e888a30fe620e4410907d0e663d0c212903b1e5e422c3b0876709ba15d429f872f191a322444c82e105c60aa41188239015e3a9c00d802500c6018410b8d1d06860c642858c5d11d311cc368489988aa115c2268f370aea01446438c8b034211642128421078a0f241bc83c71c8603c40998235016601bc6ff8825820e058c0e646ad84a6405a1d4d09b0c750d4615382cb056318a482741af91321ac2084c46d08ae116422a844d0896108c21081af05623ca479b8f351b6e39dc39b8157050e0f3431d887d10fe220c45188a5111e1fcc401881d106e216c1cf84f10ce605cc22a844d08b204246db42b1835e11b422b8459089a112c1588f2d1b763cfc73c8157079a39cc1d481731c820d448548425084239c21a8c46d089a0ac40d78f2d0e6a3d0422684571e7e1d8c22c8dbb08960b2c66183508753113422c8dbb08ae3cfc7398f2d0896113422c8dbb08ae3cfc3398e7920ea33dc1e6815708420b2c1d4839f107620dc41e888f10be207c27782e30ad208fc7a08f3b0b8b1d8c41243a9889a1cd47a0844d08ae3cfc3b1844b08b236ec83a835199ee113422c8dbb08ae3cfc165844b082e209479d42b186a206bc236845708b211342118421050e17141e688e9056236d46de873702ae18ec43e88831146223c3f9883710b60e8c1cf84f109de0c3c23e85691b7e1d8c1b4845708b211346de8bcd02e6112c21284211afe04bc7fa80b11aea011431480e9167a03d41df81968563113454688e902e60f34143844d0896108c2108b43170a18ec43e887f1106228c452888f0fe6200c40e883710b60e7c5d484f102130f341d1839f08ae1164226844b05c20b8c0d582a90182330c0848b89056232ea084c34907520874180810904721ab25d4c369079a0b2c314827719860a646788ea104720b8a5c2c3cd050e0b4c225842508421cbc39987371e6238ec3b18ba902621fcc451881b10022e1479586971b6615240d84b8588962e125d4cc7106d20b2c3148b3c970b0b8417182a9047e330c6784b43879a0a1c22b844d084a108c2108f2f1c861cdc31d887d10fe220c45188a5111e1fcc401883710b638bc09783a309e20114058830f08fa03a408381aa91d30f34143845708b21134225842308422a344748bcd1b6a36f439b863b10fe220c452888f103a20dc42d839f09de0da42a485691b7e1d8c2a1843f1b5e2cf6347868b04f61a5c0ef81dd0bb12a3609e81571c7523a622583cd050e115c226842311d2112c83a83cd050e108c7978cf90e6e18ec43f8883114a223c40e883705c20b8c1cf82a904720da40578ea7004a3832474ca8d0c76220c447883711d12a36226844b20ea1cdc20a8cf09513009410a498f8d2e105c79548e9873e19ce1b48671859618a46a845c59ab611b21fecf291abe40ec79a4351835e11b422c844d084a108c1a88d011b6a40ec6dd435188da113422c81af07fa0f3422b844b192611b422681af08b20ff433883cd08ae108c21082870b8a05cc0b683510e6e18ec43e887f1106221445188a5111e21a43f98803106e216c3ec90ad1cd10d466378c6b1aba0d4471d45c588da113422b81af215e1712338c15302ae35722e2c42508463cbc81d8d6487fb10942118e791cea40ec69641af951a17142c0846d151a2e142a4844d1ab60f341fe81af027a39020d7c459089a36ec225841519ee41d40b98fb11c8206bc6fe43fd88da2a345c285c505a60fa46ad83cd09ba115c22c844d08960ff46de8dbf0e663614222867111d2425a338c4450a0624fc84b43fd88da2a345c28d5b089a0ff47d88e3687fb11b45468b850b8a0b4c1f48d5b079a13742228457089a112c62a867302e614c44c788e915162a1c22083fd0ce22a224c7c4450a92113422581670a06263c3998b47127e2cf422083fd0ce22d0a4c7ce01035e3912339c3cd09ba))) (q (q (ReplayFast.packedGroup 6 0x3c5e2328065203d3c562328065015d3c4e23184049e23022c00080a295232a4c28e8a909e1f0ab473d4f0d83061d6c783c00b01413a9e30982ad0cd93a9603288689d3f01f4673c24904b20d0a644c46500ca02a2546c04f0fa23db40514a4380be0fcc6dd48b586d211ac33848b380b23e6243fc6bd10fd229e040900e914b00e470748a388d62a32450c0412031223e23390469113119c86e475b810a3fea381c6f11f51170e2658a428b831bdc2e0436f8dee170a181c30306dd1bce37987028eb31bd43ad47578dea1d5a1ffc6f50eb10c561f783fe826b021409a412d810a04b2099c085026504c60428130825f021409740a581060292180c3010629027e041809e8143020c050408981020222046c0810119023e040808e90db21b4644486f88d6339a436c44d1e3d21a62319026907f119c8444817907e205a414c8a1105120f6450886e907720f441d4815907a20523fec83d0ff91fc641e87f08fcb20f43f24843914a210a406c8a5101906be45381ae90c3229c436485390d222d241cc8691071212644788b29057228c415401991460062423c8a311112116451886088e3214c238442b908e10aa421c845085520b6424842a9057210c2154325905a0c92414c82b06491f06414832480331f0400c4e7b88b2020c7b94e798dfa3f8a739c6fd1fc939c623b900c9cdf1bec7e14e6b86c63f7a734c6fd1f91391e37c8fa294931be45244e458dfa3e92134c6fd04d1102e1f9840a88070fcc2014e4187e63d423b7c6fb0edd1dde37d87768ee31bec3b8447b87ea11ea388c6f90e211c3637c870c8e171be438547758df61dd205ec30d01791c3e37c870e86430c1c19045d98dfa176271dc6fd1ead177637e85dc8bab1bf42ea4e378dfa3d522ebc6fd0bad10261f98408880b0fcc202459387ee164a71ac4631ee938c637f8f52893b1bfc24e44a58dfe129224fc6ff093d128e37f84a2992711ac64946c38d86416a717c29b1f8116ee30085ba9c2301942328f7e911b19b4294888d10cb223c4324e0f810205040598ff1011d383602f8e0180863dda6ffc293147d37f61a1811d062e038a6dfc293042936f62318440991b13846464dbb808641726dac05f1b67046c6b3c04100ed226e08d8b3d04b209248088d6703911fae44d87eb018d36be21684370a1936ae15d8342912321a44484d8585260adc0ec8273147e10e43168371015935f63a9866c9aeb11ac82b4d67a0220f54173834300c2029a6b1c5990c7d356e1ed8d169aa3012410a4d2f8e4609e268bc05b1a2d34861ea82bf05f5347e2de86089a3b11140b282950131345e02e834299f7184c3364cf9888a0594867407f84b601f603e801b00fd33de31482b904e932ee39b84ee8d630c943588f791051086e12a83428427086c00f82129927018c16680aa991f0d540714c8d89be1b42645cf5d19cd3226787845508ae3cda643c74b13f5321612e8342931b274425f898c905f0c9441f882e99071eec86987bc8feb22943fa4c7f8532421a63cc35b07c531de31590de90af3f2c42b4c738e0a1efa3e9c8a50fa531be1fa844098db09ec635c3091eb931a625f84f098cf319c6b4814b1a45319e0a3815f1c8d3156393877297fb1cdc31d4bcd9f360b8a5d4c32902512e261378440970b3e6c1704b43858e0d0a59ec05914352a363b282cf0d15048e1ae8d5702450dc618483bb06e122661da83e3065a066a211c42302a604f40ab8d20910b0b2c7ad44238846057c0a58d16884734bc0a38e108753108c2108737075121fe36286270bb21a3a42dc56909dd20de1848370904b0b2c314827489431bfc25048218da2354c1fb84408fe7201c0d5475d8fe6031c45187e688db0f34170444b8c5a1b42078c46d01e2113422c8d9a884b0f3c1cf4319853204260ec827881e30424236845708aa113422580f1063210940c78f371c7a31a40a58f28884b112c236844d021203c484e845706321d74797814b1c850c6608480f108da115c22a844d089610942118421063205cc0c78f371e6a38f463488851e521cdc31d90bb10f90c6608480f108da115c226844b015a0b2c22580ad0552427421184211e7e3cbc14387370c7621fc44188a5111e207442d84f109de152485b81cf02c2120c6ff40f1821211b422a844d063203c40b9818f1c7a22146af814705a61094210808d214a1f421e3c62904ed03c6236810906321154226844b20ea03c433983c71942051c65d46738ce6051c0af8e3a878f0f1c4108d5f028e38f2410c837089615d426e90890a86419486e8825104120de6b181471c812096442844b08461ccc31d907d110e2094411c83d104520965d5888505a60b8417182a9046208e40578d3300360094031806106863d7468f83510286084418b8d0e9043359c1fec1471c890f1e2259075079e0f1c6508cf319f6057c8448cf0878f0e441e7888507fa0f1c339907d02be3cb2339cd5d0296347a1fecd5f20fa3cd21e3c44b2112359c83e8f4081e3112c084907508da113418c888508aa109421180f1194233cc67b83c7207633c21e3c44b20ea1094211908919f61ccc81c40f181e211b422681090632221422a83fd078e3ca46af8f350e6e41f21e3c46d021203c41fe844d063222142258425078e32046428f2d1ac602343ec8869104220e417082a9015e0094031806120f6) (ReplayFast.packedGroup 6 0x479600080a0a3c700e40ad8088a26f042c09c80b3018e1f9c7b68f69226d478603b807901ea339a8b6c44722d9197e10882150bfa225a32bc6570866197a390c22d0bad089e017902f044e0d0a38fc71f0e4211028efc3ad07fd477600d80250431476e167818d0159476602f8868a3af11140b2850ca3ab1ef43dd86df1491466601d8599233137fe3148dfea3a70ec441b4e6f80ca119405547978f2e0f0433e8e6ea3a31bac391883706520ee4717831ea39f19dc3ba46c18d661b0424751cd8c3a196a8e5c71d0ee542fe26890bea393059480b51c789ba119c22051c580760a3c0454f638b323d8a790c2b70c5211ac6ba8f21088200948e1d05520ed470614981d9087e138451f8279056a20da8dfc29f013546f61e18776a377140c04c51b9905621f431d45db808e176a8dbc43f0a1946d62b9853ca36701140b3809aa36300cc8d7c155011114f6233853ca35b052426984ec885710ac7c884eaa3571be430351a988d2063c05451a78e8615e4288843f0ca9469608780c6a3470f8417e51a18a8a18e281cc1752072212a8cfc7e510a1205640a8886a33b1d0c285519ba00602228ccc6391eca022a8cbc0390115465616f80a523273db440d519187e616342c4802f0812101c2308e70a31f15cc288518d8b9e0d0a8c5c461080d46267b6917ca30f1874345517b8dde45ea87fc62921fd3dd605c8342905b3dd441651858e4620da871c44721c5460614a9180a30736ac0c9c1930151460615b8097015610cc0128274a2cf13948b3517f8a8a20b28bec05708b202828bdc20b063d45e683a83bf198545de15680a4a2eb095c10b48b388ca017c20388b30809458601f91609f07117c7c1434b86961bca8b9c5110a1a1ba438f86d0a2e302cc8a4516f8e520ef43b8516d8546025a8b5c173035945a684491330fca217a8b3c62d088144de0279136a1bb1fd486e4df39be601da8b2c1751e4d458e14a809aa2c30a5404b515b80b236ac673915aa2bf110c32c515d8686456e08f8b3ca2b3184c31c4f7f80b23dfa642c24b1909455e15b90d8a2ab13747c7515388b620aa6d5c0a91b5602aa8a8c35706411fc63f8885ea1e707648794b4385862d0a8a7c4ad035945360c98195068536ae1df8daa9eef010c02c8f76a1131544844514b83fa00ba8a4c177228f13640975145804a085a8a1c4bb2283130c0d64d5187e6354289fc1ad227b201c3f0513b822e0d0a89cc069068544ce22e9132a26f05d47fa80a0a26b02cc063513382fa0282898c05708b205d409d8f6f81423dbc0444dbf83b236fa897c4430e8a121c289512d84ea09e4111912b87720b42893c447224d44a622382a5008e026a893c29d013544963f687d6a2470a04045512183be164a87bc6e521ed447e0c188a4a0b7010c82d511d88ba060c052511b81c61bc407251198e460dc288bc18f08d241d288ac46b1926404483a511380b2407e235901ea22315e4288510f8c42187c36850fb888643ea886c0e301ca1bc418f510b8dde0c8a884c0b302821d6a883c1df0b6d441610882150b620c82881c7430cb5032e52180290162084418780caa20332343688621088143fe165827aa1fb210c43150fb8cb219743a186a8a1f30a5c32c4f378c3a118c3488f368f8f3f943e3806ea1d7117487550f786b21c3a23dc0bb08f543d601482149aa318746de40ed9aa20c82073c0ed003a039a879c29b042943c62708836a1df188c14b8274a1db110c32a8c6f8e8a1cf46468c6f0da1409e0a09026a1d7060c05050e7888e00fc871c29d012d437e2359074a1bb218c29350d9852e096c34f82f6a1af3dbc73d50d38fa6023a863c059036e06340c490bd99ce01d285dc73f0da142e622190b38e861952858c7df0fa60232857c355064142b61aa86f1064142a63e8808ea14f1efc3de871d0eed42961de87290eed3f862d58fe090f310b421c8658864b21e419250a3815201841a150a188e6127a840c8370d6a1b1439190810cb53f9622f8fe4a1371fe421550998c3a1a4432c50818d3e420284ac0b10265423e15b8e2ea11b134c099508989a213b27b5c1211ed540162689004a10316dc32e507d8fb6022283dc69f0b5a1962839c2a91c5d41c61dc8836a0db0f842bb82f905fa0ad4673811903163f8a831c6e90e9141063b19040a0bb011c14f8092a0b7095c03a453d8ec614f282bc0b3028a04ba82ac72b06e1414e1a1904781f603fc01750399eda0282813c0b3025d40662478512a02f0a54807801f0125404e0118076a01f0a5467b500d8b96100a802c54b09d93fee02f802e9fe3011c7f84ff39a2e01d27f8c29901253fb63f888869fd70a540494fe5809e3e0a2d3c1db0b4d3f8e1f081d09fbf096c7e5c11b00f93f2612d82fa9f8701646d945418d1e15042de849306293f062328065055202ba7d7c3e10d360bea7d4c15b0072023a7d2c63b1f4710a42774f99803e09d27cac7630f753de608c8ce69bfb01246fe4f75912219aa7b9c05f00f13d4e7b484d31ea604ba7aec829115d3d5e24184ec9eab3da426981331ea700544154f5189a63d0e05981329e83010c12780749ab70f546ad4a1b8236286a79fc6291e77118c79bc5cb0d113cae26c88a49e4f013c0504f25851241aa791c115023a0d0a2d3c5a70b8e164a790c2c11e3f11ac0564f1d809e028a78cc43904e9)) (q (ReplayFast.packedGroup 6 0x349626e8de497cf44745a487df0006434a259c6ff0df212ca5d9cdfb1bd202cc7144a9188263502106c4dd087e169c6468be717660806719803917b103fe21b843b086210fc27081cb02c6059452c8c8b1e3609e452882b9054e080410680ff04060b140e88a910d2e169c646807d1c3a172c6924a91886e10ec218843f09c2072c0b1816514b2322c78d827914a20ae41538201041a03fc0e882c509be137421d84370b661b342c490330f3e2a44033840b167703f40174a91893a292a100cc8b14a20ae40e58165087e3c6c13c82a704fa13e40b18e3f055210dc21d843109c2296409b8e090402085c00d80311e42169c89086830cf217443dd83c5037213747998a9116753cce04787d9203a13741708d6e9e430aa40b2816309f204dc26e8c8d1e6640842e183c51e42023c3ec87d1203a3db47b48f4b05c22f027a5c4dd1e420cd426f843717ba127c2054f33864e137c26e8711066a127c7a585cb1e653d2e21b840b1e6738cc790cb9917672e545d98a5f172538ce04787d11eda3da45ee8bc284030ae416284df09ba10fc21b82011c66323419a83271c3a099c2e5849f080538ce15c82c50b4e448480485c29c13322c52882b90396059421f8f1b04f20a9c27c81631c7e38247198e8a9e370c2c0ef8c8c9d17076402182169c7f3f4419083592041382602184df087610dc02f8a43205e02f407e8e09191938ce12b8437087610c421f84e10396058c0b28a590086322c0ec827901fe13dc52884f91c7e448452485c29b03360473d8e329c7f137c26e8c8d1cf20cd425281d10f3e12ca528ca511489322e27081cb09f231ac41b91d30f761ee419486970e21296616580ab1e42006c012806500b2018c13a9077061231ac41b8c8b0d1e0ca434986971cd20a9c2ec8267042e1adc19041cb89c210dc0e582cb14a2482c90487430dae415452c8a4499d333d42068ce89ac3338c69bced5081a3b823fcc7f90fae023a452cb551a6e22946f34d379c7e106c65f4b559946106c6b04a51887e10dc37e86fb0d1d13d627a8291149b0a141458e8a89eb33f4143827f1a6d072e0e584dd0876293452884f5077609c4823819e89eb294452681cb01fe1d0427a850e81ff137421d8ecb033e0d0407f80fb148a09ac01744f58396293452884f516aa137437187b90eca067c0808a4a96ab1374218843b07b20f8404a819f068203fc07d802f03b209ac1538a4514b21b5a528c1cb09ba10fc82a827904ee0c2c0ef82c9033e0d040808f1a949b2d5452681cb09ba007c528819f02020d0419a843f20aa41dc34191211e3732343a0850f0dc6292a692c79f0c192d5626e81cb003e29440cf8341066a296464685890202074c3cf8a4a94b31d04376850e949b072c26e801f14a2067c0808341066a293452c84f516a92cee6928b3b0166344a5aac1d30f5212ca52cc43f086e1a1426e90070a1e1ed43718a59191929461df83bb20ed29360e987b1149729445aa8a4b098e29325aac4cd09922d52528c4af096a12dc5284ecb86760efc5224e4f88a60292704c5d11c813776207841d19a5371e20c8de09b873b7c0c18d9a94af38247278f4b14ae370a6b7cdd91c3202cc9064d0b9c32371c0598dd88daf10fc21886930ca90d2e36b834a952f179c54b4cfd9a3233f468580b31e65340e7138da11a923bcc88f8de69677344c6928d03167635ba548cddd1b323b4c5488e1e9bbb103c7108edf1522366a6c9c413083231426bbc43f086e34fe37e86fb0d09314e63e84130832314a63ecc5b081a31f264cc14701192fae5f582e11b263b2c6ee911f1a7d2fae40e881b0fa63db45f584531cf644740518f1b009a101a5f5cd03232e35da5f0cbeb179e32645a58be09bf737ec714520d9bb205046e34f339a7a2cec6854e1d88760cd4035902e9bf737a477a8b3b1b45371e75b8b491b19338e2098419083e338a6dcccbf1c66104471f479f887e10dc3cf87b10d092fa62068c1a97cf2fa45b1c40d17cd2aa62cc8c0294bf02cc5a44a578306050c52b4a598b8e1c4252bca5f14ae0dfc52c4a8189ba2a045544b4f9b7237ec7998b4b81662cee0a18b48955336845548e1d1c662ac617091931cf52aa675c82e110362aa47b68e7a95533c6c548c18315512a0626e843f15222a046cd840f1b312a465588aa9165e16647098e2506322a440ac8d1a965f2d8c59d837f165d2ac66e3840f1b912a0626e8a8115522aae0c18de495532ac4554837f15552a060a18a9b14fa0dfc5404b49a23a3d9c3ad4a45a0ee31dc1858c8c8b871a0c33c87b4896729142e18b49096612b45a74b49969612fc5aa45c3898a170c25c8b4897bb39ec5ee8c5922122f9a7bac04901ce03941838f7496c3483456a85ef16c148362f885eb159d482e2708431087610dc1658f21241241548289077003e41ba904c1cd23a619c2903c61308a220aa7d6c7631f5914ae0b984930a554816144863aa407132406352019e0e04ba8ffc15b23c647f67c984ec9087017c202451589a2113c421450f8a1e10c428a51fb82760a2404651e58fa63db48f28088a3f303fc07a8076a3ef00fc8b651f58ea614a2816d02d011d47ce7b590bca0af134c82b51f1853a47be3118278a00b120c80251ed9076217a8f5c11b00820f541ed910d1a2e02e485e4fb9888e3ee28f4d00308dd479e3ec87e30116) (q (ReplayFast.packedGroup 6 0x123c37686051f7a2d845aa8a571d720a2454040df81be1bc471f44f58d2e02d42708b950d6241442e180ff039606f41ec83c5040222940359051058a13d408d86c11ed513d621b84dd16ce100c671843709ba2d9c2019051058a137c267843f131a123c37684f4931b31f479144f5a0a20aa43388db9169e2fac13e8be109e9229626e80ff016a0d743df8697024210dc26f8e310f7219dc2018d60914733a420a8ed48403143c0b282008f3f10ec383c0f701e600ba382cd7719190d2615c82c9054e20dc13c420d854e09e2100c0b501fe138428786b1172a07040e5c7bf20421a4c828406b80d6037620d8c2280d71aec185843f061209e4366806b041a09f452882cb055203fc26e80dd039633e48ec8ba117b2056410041cb971a2dbc5b98b4b16e1037608d8b7c80d71aec1848a5105960ae4185843f04f20ccc1938335060e0c3405a80ff087609940e580dd1f7a097c34b8f4f00d6172c30240dd8692037236bc4530145072e1938335060e03fc0e58e8b18be012409441cb84ca1aec1848a5105720c2c21f8279016a037461180d3022b30e420e8b7c81bb33e415340d38d2e183a05ac0ff09be137421d84370df20d940e58f1b016a058c08d81150e2238c434b86d70a1e0374069802f0e0a1c1c806806a8e0f10fc16588a3148a0c241a14705887e10dc2e682c50d111b5e34b843f086e1ea43ca886f0d160b240cf81ce8be70b141648342846708ec567420d8b660a6c2db40b5839603fc1b287110df202d40b28cf902520cd407a8c8d0b8e1e7c0e740b586ca1c4434b84df09ba38c437c8f1b087e10dc11985f30d12100c34282b918d609e410682cb016a3232106c5a70b4a0a9a05ac27d0d2e10fc21b85f30d0a1e5434482a90df2137c05a82a7041a123c09b850e816b137c26e85ad091e143c09b8201016a2e4a119c3211e3610fc1198c8d061a0c2419a8a5104f204a415c8349054e09963a186d68467171c89041cb81fe0d9426f84e109ba10fc218843b086e1d0437187050dca1b8428786d7026e058c0b28a59046638c4267843f086e31d41328119017a0d2458f81cb051229322c2c2c505923daa1a4cb2500e23a2a132c129067203dc41b840520a20aa41328be104fa072c58f426589ea072c5488b54846703fc3a086e30a1e070438286bb06ca1be421f843705721a6c8e08faf0f761a2411287651ed609920e5cccd0832340a07fc4e1039605942c2834905a608cc0e58137165e0d245988289011a1f6480e80ff086e10ec218843f09c2058c0b28a5909f2137426782a9058a0b244c68707216e4082383c289011a1f6480e86bb0d661c1438386e50dc20d0c66682e105be0f141188c5f1d16006c0e88173020210146ee88a4931b072c597834916620a24169858502ca13dc153898d13a52cc621b843b086210fc27081cb02c6059452c858516620aa426e8bb296630d24169858509c2072c0b2823384664142597c437087610c421f84e10396058c0b28a59026e137458f4b25887636ea58fcd43163e154c6a34b1f99fe114c237884b1a36322c6a343498b0a03fc21b843b086210fc27081cb02c6059452c84f909ba133c1a48b970e0a1b9463a83e105721a6c8e087bb18d609dc13e8d0b1a962c7c6848d25165d2c7e8e0816509f234c46928311163e2c941bc8b309a4b16646a44d0b826e1374666841902ca058c26e84cf1a0533f620c8da0999b366c04687d11c423b7c645cf691eda11747864c7597ba34ec6c78ddb1d8a386c764803903060a447074be183b228fc10c8213058a010c1334bdd88323ae25cbc585086e10ec218843f09c2072c0b1816514b213e409b84dd0d622e5482882a91a150d262c280ff086e10ec218843f09c2072c0b1816514b213e409b84dd0dc21ac45ca9051055233f41a48d8f1d8a386c764829117cd0d2626e8437087610c421f84e10396058c0b28a5909f203fc37086b10b0a2e5482882a919fa170c377859509ee04dc2678dd9172e19f41a44b97807202243e9884d0fa23da47b687d90a8a1ed434b8b971af236446ca82910166409c099844f0c7e0dfc4f5c46f0a3e27aa5cbc4531cf6028c026840708323b025cacc6b23a61ee2358c3e10d361efa2c2c0ff039613e427b86930dae1b841a444b39d6e060c6c6436b84760c440f94349932a28042628a1e86270c446b943058d264732119c37123a6074207fc437087610c421f84e10396058c0b28a5909ee322c52882b909663c6c07f8279053609f427c84f702c6059409b86d709660aa45ee8cff016b346c26e8cfd0b2a351c267911d03062d243ef801300060c1405980b7016a1fd44068b95172e34240988c8d03e207bc1b5836d0b0a0d2418982330d612f761548bdd09ba35ba5eec6d705522f745f085a5178632325f0cda1011a1f6480e82df047636225eec6d718ea333422e8693055210fc21b808d0fb21f4480e8f6d1ed239ec051804d1a4a2f8426e8bdd1b0236c62d28c8c97c3137421b840710d217445f08c8c9a4b0aa46d882df0d0608ec2038e14999b13747124c7585522f9c69280390dae0aa45f38d250b2a1a4c26e843f086e023c3ec87d1203a204c7b68ccd1d4631d41888c8d03e6169411d8b4e999b0aa473d84531e3a028c006804d199a36c416f86830476101c74e4ccd999a37ee18881f0999b333475691d91d39) (ReplayFast.packedGroup 6 0x149a905c7e510d548261b08342a33b154c2374f33814a3c868c982e09d3b41a41704c9f879e1cd43c849a182aa0232065c0cb1dc6268466e840d1dae47647204c43890637a261fc175027602943ef87d30fea0224001812c915f15242a140cb9dc6268466e8e9d1d76310c61f8f010d4a1a9c2288779201a017c7998da3055a032c776919d109e212c80e88911eda3e0c052805300aa482477a8461080e16f42fc866f0cd60ebc30d8759115e20a41a68f21193e352a1a6c2df069a0b82904ce9d1d760ab488e8e289e433a741428eba9af30a146a540cb9d3a3aec4d08cdd1e66368c156805f08a248247318cf91a96482c2378d790fa21f9c8918e970086095c03d8107023637a425d8039232e09f40654d799d3a3aec4d08cdd1e66368c156805f08a23db442380a502e635e4790520b9342337467c8d4b1d3a3aec7998da3109a212c3e98f6d050a3c42904ce9d1d76268466e8f331b460ab402f84510ada11bc427884b11223db4052817302fa3bd46bcc461211635e420351fd84fe11b2806d00d1dc54706142815f011946762af846ea24700ec891518b84720a041715181855202aa8a2c23905bd44e6032802ea2373f9415690d28ce3117433850cd87e64332869d19305bd354e3688d5307ee471a84cc56708dd42561b490949bbb0f3c6ee50818e761b4283ec357063940863e987f50112000c8a44fbd88e603a27a5c10d03591ab602186ac9e6739bc64483bf02e60aa403284651d3a3aec6208407116608b4018803f0082010c6a58de91d2e3ccc03e82311f413cce74e8ebb0502310462281071ed6398c0a6808f0fae201c0d6856d1dc53a767718e9d081a384476b4d8180ca213c6c088910852199a74eca451dc6368c22990211a963ef44258f6d109a1f4c74e8c41188a3ccc7a58de9007205640444fbd9dc611bc77184190ad63ef477d50219dc63a7401f807900be40362068ed6a013124c2054fbd8d463c0a7cccdef09dd3d2e020811b00ea013405180a1055205cc6ad82f3039209f409b808c85830b047374c53852a314a799ce631dc6352c6d184531e6600040a980889e6702840ba8e2882f3014c0bc80a09e43154c77a4f0da23612240724a8980362a22765c02507da101a764c0431b7d3b062c485d49d3b3a747714ead90d61f940504e9d9342337412d8e4188323bea71fc31113d138ce426846e9c3b00ec145808a9c2b016412c82492022029a707c2ad1c133e740464ddd8e6a0e7a04fc1750362200c40087f51eda029404f8421001604ba6dec3550639075e12281d7042136ee05c811701d136e67c9808c9b2b093c17e4d918b6216a4368488d815202ac0b982a91119363e8f491e29b031194427884b11222114294852502e6124c057840b055216f433741bb837632226bcc5bd0ea219ba6b7c54d1a17113c2374d0988a2113c77b4d038e6e184c8164ce9843e338e2c3836e999b114423741098536042263ec61d0886471c62a844098eb22bc3ac4c738b5a111c152909898a70adc62980970036007c78c80aa98a70adc21684331f3246025f5c295088e188c04b801f04ea09e415a908097c30f341714bb389a604fc0974ba982ae15442688cba972f054c0474b95888610fc3208512971b0a240454a4d87a629325b8c47316c3040424f4b558b5a195a5a7c4ef20fa217a5a5d1fd011d1236374848c966320dc13d4b2f831e3222592cfef01112c7e26e857323392bae8fe808c95d3019c89c4adf99161f42540c31104fe29aa52cc1471915295e014801f01d129460ec8218949b15bc0da4a4599ba268620d8ee2931b0fcc6de48a580ca119420248a388c640321f3c35d07cd227e07c84a08ff3218444f479f83ca079c1d14705934e267c25589a08d83006c8a246b1855a0b7a338c1831e4d170e14c80968b0b0a2c04744f9888a059404c44f587861dd21a4c4a12316127a132c9e713ee0dcc4f74201816600e43fc813283970c1c0e5820115ce0e14535420183960dfc1be8a7883970c241838aeb15be0e5c53640ff8e8231ca06fc0df15e62b9c1b98aea81bf037c574837f15c1037e1bc838b15bd034e1438eb0816b106c035c4151d9d012e21f806b00961d0405a80d30d2e169c38240d381fe012c3a080df09f2034c0e740df89ba41547658a510596037a069c04b0e8201ac07f843f086e1e6c3d68d770d0a1a2c64685d10b0a358205ac04b0e82072c05a874309c210fc21b82a701a6009478d86ff0dfa35dc205869718a5072e21f843705721a6c52881bd98d61a2a069c34904e902d67d88cf901fe138405a883706722ea205ac431009613e465c901719f21d0403580b514a2034c37e8679191a171c2c485d104c62d8445140d389ba03fc025874114a20b2c16480df09f210c465c874319f201ac21f843701a63234890812b0d2e1a143cd81ce81bf03d40cf40d386820cbc094404b89be10c4100804b1f76123c218804b040213dc07f8095003613745b38437016a13844528cb9172a007c83b85c308161ac467c82c504be1bb467180d31145012e4528201016a1ac403580ff09c210c45ca81cb07b2037c3498305053609946bb86ed148a3c6c16285850be61e7c791804a81bf03fc05a86b109c22e540e58437037a19c41ec83c509ba08045b384f700d6137c82882a9058a170c06f84f51aee16148198f231c82))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c88a531f80b2048488a531d82c6143a98dc15b0e6240b2592c4552505186e09d8b252631135e30d84d710554c6609d9148a62f1b9c2dc4f9d9f3a2e3297ec45125f94c562de866aa627400c89153118c5a09d2987c5f90d494c36184830b20ed3dc60218f70a61735dc832530988b64a0a983c10f028a031a982c0bb09114c0e2ba84dd11114c060b080e2a5ff19f43418606a5fb184c3354f51a06a18fa45ad057116a3d4297dc17319114be6249817324a14bde18b80e6990b3dac6428074a5eb0a1c39b863ea5e711942038c890b9e0634978c18925df3214976cf6b00f94bae39b814b09dd4ba66359050a5cf0a9c13a52e58aa6283a971c3f308ca39bc644818d2022089c1168e6b08150486021812120b14b861d983e4a1cb04f4085831121c94b7e1e78e7ca55f1cdc95752dd82ee4b72870c0b121c1268e0bb89a322e14b7609e81aaa5b7184c22b882a916b05cc45a52a5821a4a9296cc2870e6e46e26a9c3b70ee91d0639d87411aa54b5e26e92d6a4f711ac165886f24f602ba95fc44f257d4b5e2b9850c97c30a1c5f052d5827a06d2964c0852591463e26e918ea5a7172c20552d18c2618ea81fc047053240fa967c2870e6e3e960ab8fa4a50b021494247c58f8a2272966c4d124914b2e3a8868e826b00a40588134a1fb021426c90fd25414b262699206a58f0c1c18582168b8700fc2e152c583fe36f22e1c4450b854b0e020811701720392960c253048a0d0a95fc61325054af607a834288db0a1c23652bb805e02e45a152b9822e02e4082529b815610d421c8469005e09ec05380fb81f64a6a95bc17725154636450918d080d4a8e021825325454ad60b98fc0a56700a4108528b827a3552167c2cf1e2941e6232928a97fb0a1c5fe4135a0f204d2276c4d309d94ac643e88470ccd4abe0da885709e546e630991b8907720ec44352ada53e18fa955c16719714aa618780cca54f004c06644ed827e13b27adc2cf032a3d6a457c3d30aba06c210dc247043519b6309884d111633343368751115d4a960a781b496d317345b452a3862e08423aec10b22e204e4059875ca54305dc26c8526a137021426c909b22e10046407801103dd4a7e94f82e2a06f2ea439b9036a53f400440e5283810a4a0a94ec3b507c54a6e1dd819aa3f3016401f91f920e94a660ab85511752215c6aa529782a606c294ac15302b2374a949c059008640ba8a5c20f229543d600e90f4a523054c0af8e74832701840c9528f89a60524277528d886210fc32d4dab80ca32240c48daaa5171bf437f806508154a2615e818d014d0406080807c997b134c2688cbca50f39bc15e82bb165e11940328101080e101403e86fd1c621b3c7b54b3d82362cf287cc62321f13a0e2a685651d0549a60808e6f057a0aec644846507e601640209261167a40bc08f915b24d21b0e37e840a820339bc15e8c8908ca35d402c825b04b2101c20286c302023d7a459c3f300b240bc459510188864402844c1552111289e2168a26a50b113c941c4d910554a0626984d11c79460e2348059230504c626c8177026149fe31182b704ed3d1e2ad85711e8d49f63118654a4f705cc3a88528a4f3076493bc27920e209d2685c55b1a1549d64268d6ea4e7156c22791e8a4e347a4044526f88d202ba936c6ef063d49ae35a86c50b6d428e80890a2a4d31bfc0808342a3571bf48d552678c4609e40849106a4cb211c4254d7d88b635f2931c6e70b6d498608b8b3ca4bf1d4c511525d81ea049a786c0fd1e19340e1488d0286d700f41b551918d7e46427aac0851ea93d4e0428f529e23114c78852479f6e2faa88fc4d9223d08060a08200a34f110c8d35199851e466281dc081207548362bb920c972f00cc5cb5137806a44da64cc2911931012e2bc804aa0f70a8483d447187e211c28edc29b248d36ee0208dba83af010c0eb4ce98bc633a28d9c46b23b53d460a28f50a24311148d941098c460422738c62b2241356607c8d588b4f18942d34e6b8dfe39c2514c6e11cd5289e21c865a93fb289c4fe8789145103b60768212a4b711841f99154a4b30f4c170525787660b4292ac6230cb5494e12b807ca4a313442934f0d81f21264786524f8dde16ca7edcfdb0d0949362c485f51c6d492e2ba850c9ef315942374e9f9d3e01dc7bc80789d3f017402d8f6b1d3d49262ab849508aa149a923c04304ae0764922c5ad0429490e1568fa0a4830d94387523fa132400c4d0523d8ada3d2a5a4c2ad169148ee2b6846ea47300fc7f551f9a3f2330a91bc0d1005d457e311915ea46b1104868c3f521a145c609c9170a26b042c09c9134a4671b8c38552318b2a4562917c6290d323e5a916c62304e93ab60be845d0aa21344756522b88e612728a9c4d122a535d602c8d748d1b0a0404746878d1a10e43434dff81f2049a38dc2b91bfd0eae1d5871aa453180c24852278dd60c7a912c7a906be3e02911c3c10ee91d6638a8758a17b062c0c890bc9ec3467c88e41f19ec207c2910c46f109a212c3e98f6d1e21487e378874e8e371c6c28f8758a4371b9490d521d80a60154414435986b20c8290dc3590e2148661ac86e5063d485e84f87d6a42b0fcc1fa889ea427233401751f9877e01dc03c91f91be6047c11183429f370b847cd808ea4230b8c7cd808ca41f08b4168520d8ece06442a14ead9d5a) (ReplayFast.packedGroup 6 0x175a863c5630fae201c86381aca1bb06b492888451001431e0b993589eff3cc42a88f389eef106466d4f5d82a2351278cc41f1dc138563dd80ff1c2936c62d58db08a2710dc2894e598f661eb42854e158ec21b426bac46922a9312666384111d1d30f60808bf9882a2f962068cd497b715248b54a1d82ba285639b84f28d67120c4c8422f8dd60c8a080cf770201064e1e58f5c820335d40808c4902021acc117810120f2307c6138c050326103c61e419384b62cf45ed9117186a41e460f83ef22ae31140c98be4845f04045fc822f0d67314c5d2422f820208bc9c98c34845f04046139079183e301437d86bf0d661bf41178c3d0b6e16fc50a8a1d143216643a980cb0d42313a117c03b1a1621343e9808b051e455c6224101845e04046ba8e111db136ee40a86389137136486e90268b0b056c7d482599f264012117cd75020210347724101820208bc7088c1a845f10346114193807a184c14790a88203314c0808259045e064c9348ed30202096411792690b0a3502435c29724fd16160808259045e161241dc14705751616080825924d239647468e1f00763b3c15ec13b24e6022212cc193008249a402c9289167a226c6738259218e36ea0c9c4690326460c194915a857700ec2c2422f8202016415b80a71efe11a421c822f077609dc14b840d08ae3b7c7718613057508be02c822f014e01048f042bb87de396c710855721f908be020805905760af48ae938d19cd040641d8101056e3854117483b98a620ea3fec7fd10d537ce2b8846e907720ec13e8059056e029c6f98f189ea73d4c42a483b9c22498441d8d0d056e016405584691a8e34a4685884d0fea45c468d483ba4c211440808059056e02ac234883b081e377c72c91a11da520ee02c80ab08d220ea930cd431bc20adc02c80ab08d23b7c05381731e5638828d0d273202940362ca91a0907735246f38e611de640542ad91e88d7b16649c5410198a604020dfc03d029e0c44062410182024a1c0df82e5a39e350a0dfd00d05220404806862f27324e5403f81bf05ca340c6f142e5a662340c7784101a01a0b94698828d201a0b946948d311a1a18bc0a7831102021a8c6a7935310761af2080d3931a8604048e7c40d1a810b96806939905ca3a3c6f08e5b021a0a3c0a6808f0faa33ac18880c50b1302cc71042e5a01a4e641728dd51b9e15b4147939c85cb3df4930900d0b121a8c9c984510b024e2417248a78fa6213491d42e580b24e6c7338e5f08ca39bc20387530ab20af417291cf16111626317858927364e4c08045898c26053480a88a70fb21654448933e8203096c03e8465191231dc08080f5093e0d9435c8588a73b022c801d00319994e062b68ccca67f096c03e9381267e18229c4c56d271140369ce928722ae40329ced1571bd23b8c7318d4b029a40543eb8807021a15b40d68173081a322476b539b881a39629ccd25d1a1a00f4698525d807600e46ea509b87de426a080cc8924ba04020f8c159062207c404753979ba245629cac2b726ad4e4e2348f7e97372e6c5cc8342a7230adc877526387ee10bc21e865b24c619629c7c04326c543f624a90fc9be7007c6f95383a0fa01f26d7c189229d06fe02c8f7f056e029c9ab81bf036e4e0c6d786c70d6a123a930c27d1e31372e0a3815f1b954576930915c87cf0f9c03a4a578b6e1bbc3768a569e333dfc15b8f18a71b045c03b538b851e184c4535389a3d240527a3c5671e8d4e1e2b48f28a70b47a40455383886e10b46d790830a214e0602c80a705f603d49bfc35d024d37d61e88df49e0f16f47cb4243849a090c1a14bb382ea3c1c5d9537d89a613c200cc1d500314dee19e832b024d08ae113822b06854de60a48c8aa6ef34bc93b53758dbe1d229b9c2970cb5492e26e816324954dc639a90be9aff05dc6bf536f887e144a9a0c2ef05d209d28f5c11b268247aa68fc5951a3d4db639a84f2a6d709442d68dbea6d31ce436853619eda4d829b3c69f10f147d622f84d9030647d22c5c293049e010c76481d904221bbc2d986c50b1649da9b2c3b70d151cee39d87baa6c70c1c18582109f2f18a47cb5361855202929afc69905720bda9aec2b920ed4d6e3b18819857220629acc2b71e294bb623480ac96d3018c5b446bd8e660f441d1422f80b2029c66184391cde4a246ba8079003e09ec1b886bd0d8a4bb42ea822ea5db4d54976535787c21a8c7e4535586120c2c13d53538e664b429a8c45d10554d3e39892d0a69b1514968534b8dde45429a4cf9109e14d1e128934580863dca204c05f081139c62e48e709d93093c764534395d2126c20553419ab63d02701c15f1c0513ae26884eaa67f0aa499ec5bd25f94cee014801f01d50ace15982b526733dac03f4e0582b2057c7025337885213aa99ac73314414cce1498278a663184c399815920594cbe18b8ae8a65b1ccc0a3902ca6571be437d87bca6530e2c4e553278ea21eea971c49b06853efe08d8fbe9a07057c681460d8b5e1bac10945898c1e18342c485b8a45f118c2e5922e98ef0194202485b8e62216a37bc6f50dee199a225c27b18ee112a0a0c14101113ef67358fbd093d36ee95c849d0d7211cc18f8dbaa153050498490a8a29f01640908043222e0fcc83c929325c5129e253914ea64b095c0218a4301a201ea991c0591ee14c8603283f30242)) (q (ReplayFast.packedGroup 6 0x3d2a340c18320ae3d9c8be4259a3c6056c12c44f58aba1d4c4dc84f51425163e340822d0b1d3fbe844815522d2217c00087db235d050601c90271fde05027e6c14d1f9a4052888c74322214ec6945880310024e763fa8f6d1765493602f8407249a01e29cac61317f94d6e34d8818a67f15ac237530d88ce4d6a980c097003e49da7cac5771f294b3e2b39099109a424c80092cea5771f5c403926f8aae4ada930c033011d2c7e2218b1e8b2301649374229845216442ec4fa382ea45f231ec08d0fb21f5c2a28f911f4618f291dc1d9257547c6142828b1d0903de513868a81eb03d407b80a899db1dec4fd461f8c3e164a29ec4dd0a7a33b441f51ef81560efc054430588861d0c1824dab88ca36aa8dfc149011145d60a38285011d44e623b80fd01793eee02391be9f0f069c6114c9b93d62f0c20c8c391f0e2df40198c9b0fbe1f4c148808a9937106461c8f8716fa114c64d8f1c9f0f4d1c5f44c9b85520c2c184829304e5310606684bf018930060328465080d2e4e0228fb102c21b3a4f5cc41273a0c2408491f11726300c5d0927f22461f447b682a9208630e41698333066227ac5e182d11cf6476460d49eba2461f4c42687d11ed2069c3648331060e016488b88a71b6630cc684877717c62f6426c9027062227aa367c6bb0d9e0c1c186848901d52ffe0208f8697eb119c86a4bef854209442d6821297ab0c1c186804526012f4e18583070092085a5e8c4471f752eee185830d07e644e25dbc61d0886471a5dac30b060e16b48ba4b9ba32e02345ea81371f0d2e6618481089727188c9aa4b7585524c324e0c311156526be20e8bb4834f2e6c6208b75135e069c1858307051227045cc8c032526010c1f98c1b176e1f642a291ef04ae085c2ca915917252ede4d78bf524c22dd25ccc9af16ea0a240d3933f07e601947378465080e40bc15485bd0062022c3ec889125fa2e4e4538c469383069c4538b75135e2fd489187d3109a4e0462348a786160c2487f41a7938226bc1858309034e0aa44538b93055a41dc5dc48a7914e2e645db840d178d2ede20c841b2475229e5cc8bbb17a6114445389af17362e645e8828927462eea5ccc1a705522e6c4d7830b06120ab45cc907718022edc8fd8bee976f114c4534b9986160c2483b8c9a834f2e6c4e089af05a64e9c13e8b99176e2ffc0d38bd0a727213442587d31eda3c425cccbf5135e2e64236881d0fa649868fd8be2a4772f3c8ec8b6e834f114c0d38f11014a1f643e9901d109a0b845cec1a508dd069e3ef87e31eda1f4c80e884b011a0b840d3846e973327045ce8b9308a62e640528f6d109648ea5cccb9302ea2e62039c7770f6901c60398071005d47be2078c3897372fd44e0833306620c9c19a91ef02a604f45cd51ef935e2fd41e6830b0c460c2413d82a913ea2dd45c2cb8501192dde80e82e096eb27045d049f584fa2716185830923dd27068f889c1136226bc5fa8c41183611344e28bc3272a015c05087e3203a11b4185830905520ab483b8c46938b2fd401f82d306620c9c02c902f07c60f3446449c1935e49844fa82d306620c9c1f1833304be27044e1c2391805270618483071382270c1b989c493eb0b4c198832707c60ccc12f86cd0d760c1c5ba8b7704fe0f344e79393274a27d432885b8a75f0e2455c5261935e0b4c198832707c63edc5fa8c41079a0a1c93053ad85324e9a9d5c09708660c629d4c13924794e9e199833106160c2413982790c520b429d2c309060e278e4f189ed06fe27ea607cb910472303a8f8c30b061247c29c9c9c503ce278a9c4c29d04f14d8621484f0a65b1b3435d830b060e0a7c0238b730b6608624d7cc11265a2fd44d78bc296e70a7c0239392935f114c4d78be302ea04ec5b9927f04fa4e24601827d06160c2401d80890fa24d8413951e5909a47944254b73935e2f8c09d808d24fe114c0ba87d11eda0284026808d0fae201c2b68419035a041c5b98c390082096c03d53a382a602325b9d23d17b12d8e14f9388935f26bc5b98ba1135e2d8a6fdc03d1bf52d8e01f8ffb16c52dce20d8b72a74311148b04ba7881a2e9a4d8c03f1ff526be1988335032e2e840ba8309060e26c44d7837b052a26b29cfc84b19994d76185830926b94e769c68c10a31346243e8539582ea2f8a9c9c25126c5281639b8a04a71f1cdc71f538d86160c2414b91eea7170aa483b5389849e4e3a996d32d18214cfe5be84118822306a996c10124fd4a1e39784eea4ff106c5be52698d9e0cd424f88a49ff70c2c18683f31ff5498614c89cea3c303941ab80eaa20316ac88051a1851e47148c1cf6522b145ae05a8cd2a2bb106c7bb515b883a3bca63bcc7722b645740808c9ca2bb106c63b40098012003c903473b8d46126c24b85c90b9e1cea8add38122af21343e990c782a60a440464c77987a3b3c63b810119a940b640081ac98ef31dc6a14a1582ae285263bcc771dba04448d88155218d31de63b8f189c2b1efc3dd87090ece0d0a63bc03322b6388409d80890fae201c032846520f2184c63b84070936125c2e785c9022238543518ee70ade4bec0d64e1598460a448ab902d1dce1cbc2b983dd1c291cee1ee857301fe1b443b0873aa2b700cc710813b01121f443098edf1c423da49848015229238828abc2912659328e20c8ca2a1fb165431b458f8b1e) (q (ReplayFast.packedGroup 6 0x1b3435d85b3013a0b4c1998327159a4eb41304acd8d9a0ccc4d885d90d760c9c3888acd1871229e4538bc2935f2e6c61c89af06160c2483b86790cfe41146c949af97362e1c5d589af16d92e1e7f48b9b170e27ac6328c7b16ea3e7a5c3cfe917362e3c63d8b751f3e2e1a5c7cb9b114e3fa4185830908322e3c5e78f25009e2f043e84fe9a6ba30427e7d3bb18053c8631789eb06160c1c118823b180e010c7e782109b53229c9d34c978bca25aa632c9eb170d316602392c697372e6c60bd27f1845304e22990269797113c2ac846f1fd2149a5e0cf6d27161b5a5d3d393267d10465be841118452e6e3488c810d2e1a645cd804304ae4b1c2ca830b061230449c58c4d0e660f3c6d4863e97371a5c3488699173600fc5d3805921be3e1c8188077036e433a5d3d1d919022e9c75f8bc11826305422981a719f2305c398856508de213442590011eda18ec73d861105524d525d3d1d919021b2435d832706160c2483b82a925c21d1c5d38c5119222f2c5e3ce7b079e3c825d3c309060e069c67c8ba7192e4e9439b89f193d20dcc4f84ba7879e4e925cdc6990d221a5c86b91d919020c2c1849077114e0aa433f867d27662e9c5cd87d3109a1f447b6830b061a50346328bc708a61b5c052846f009a05cc2a48559280e150c62c4b9b834e0c1c18691c5173550363e88f6d1cf62f0a9d9cc151756314460393b31795435e8ec8c8106160c240189077114e0aa45f48c15175631445e590d71719502e29a8c5481ef187407b4f5da81634a47ae8d0c812700fc049540b82be378c0a68e5ca8130ed41d993aaa807093ca015407887600baa02c40d1da9500e0218a8900f1500617590eea7ff10bc21e865ca7a7071c3d983eaa7570164053502b9cba156c76e4513885a144a68cc55320552b465688e5d027a388a568c1570296382a505c0472755281e0ae814b1b9126f60af814b1a3126de21684310a851476503851d137a146c4db451d8a3a147c50540d186ae0344568536f82a6051c70549ff898212d44ff530788664dba6e5c99713360e0c4d44d118982269a683cd0713e20e044ec4d0787320e144e64a13a2ba3b82503ca13140e148c4dc4b65852643225afce27028e352256ac6f90df61ed2307c5ad0c1d2a5e39a87331dd9179e2f38ad494332a6454b8a668bcf271c2f38a1895ab2d942f48ad4904f2b4c4138d0702963442413c143104d2b4e0ac8dca95a30c8435c80bc959b2b342f085ef0bd62b4a566cacd0bca17a45684acd959a17c45af406383ba018c94d463d85221cdc31e5237816a32728e9c72323a535e61438d7881b7036c91b5013806a120c983414189b20502647c07d2026323c9e9502d827205d4645902c98d3134c634928ea7fb188c14d81d927f74ddc32d53f98e16391c36f8654a28b0a0c8a253f7807e025a9fac17d22ed48262358059192601dc03c91ef01ea482200cc01904f54fce15c83c6a7e31bac19053ab85324eaa392c7250edd07ce34e81f2a7df088c1684f8d88d63e329b4c5790e86143a8c1d183011946de21991b6a21f188c13b41f383e6443c39f85ab0cad07ce32c865b0b5616949b441ed806e01ba002c1f3000a07b29f6c72b24ed4fae2cc8eeaa40f481c73046cb8d961b14273539fa692220a9cbc6b50d8a16e291ad1d505f5392e0be81751c95481e73185991ca1128e735802f0802040c25151098bde079c74a50cd866e0ca412f4f67853a4482590c4612199190639e86410e8a48d258dd207273d226e0c1889a961344247b3867096034e5c6664afd8166050c0634ae7a37e052456f4aa7954e2b9c1cc839316512b9e5538af3072e2b82553c38d07220e245734a83860e0d541a14a7f83fe486253dca7b06f60e541c98a8294f729fc53d8399164129fe1c1838114fd2a8e1ca838316352a865508afd1546148c5844aa196022a8428d8aa69603147428f8b00a7d30dd41c7838716414f2e22393caa7cf44cc8cf8d0aa7cb017c03d5111847208fc74a4b6988864442123c24716d12c961f78b24a7c706e494e475d806a1d72741c5671d0536ae83c8daa9d4f117c75353d98aea4f620edc5a903b54cb67db932c976b010c5da533383b24cca981c19126054c2e233930aa573016c95c4c8193d63202446c45b1119150623385409b03116c6c05173887e45ca9f0c72508814f7e3ef87d322454f7640d82dea7b7158c5754f578abe3d5a9ecc4dd23ad3fae0b080451fd54f5e1548f3ea7ab11740418f6d1056003c89953d380fa404c88681ff01c5463602f918ca7a3184c22d866aa5b70fbc96d4fad88ce3eb27b8c05f1ee14e76426939d109544062d291008c3f0a7432e41db83b6174430f53cf888a059465c53cd82c241728e1c46b23854f2e14e8623012e110400f905504f14f269bb865ca2ff184c8bf9158a78f0a0c0f752058c2648129e2c2ad2085470e80f8629059600940138441238602b29e1c1d926ed45de22f91768fe71fcc3f05013803a404a9e0c30706aa40429dfc15b1dd54ef60af82baa77700ec0454a91952235229dccdd909063ad2259c4b31c311dc633e83c10ee14ede6928d30a76b009400f8078a767435c89151698522032a5b5cd45090634325a2c9fd168a45a43c18b6aa2d31dec5a34b6b8f122daa869c2e706b64b82844c0cb050e34e282bc459204f434c0514f4b8aae) (ReplayFast.packedGroup 6 0x1ee25dcc6770f712ebe2278559162f47a45c64b159b62469a589c69123991bf67b686131056003c7c144038dfe1bf42014af3a00e0732578cb1315e61dec5784b138f061dfc5894af5962e2bd43c48b14886f137c21b9100958b0a640ec8ac5207d2e6e1d883b320ed2e4e1a9835b042d2e4621e802d07620ecc13d47c58f8a1bca5c7c1dd058648b25c5d0cd18f109de14e862308d60b2c9168277004a00b4057905515b12d8638f90828b830cdc19482668137111404d45378a6e2d82110c2210cca17025c3c0d920f92e0e1e7827f05c12df63a98d7d0cde10a42de852509261022215c4d108b610aa5bcc24f28064ed403e82110dde1f725b9c25b16df0a549af4b6d8d32096c690805a96c7184c8cc4b3b8512456443e88871eda1f6c7c1800117192cce2a68d8e95b714a415487510d1514d614182392235139e23a853509cd2b6631184470881097e1ad822304bd2b3608192b89597125c2054ac7977a41e45fd4ac5a15e08622e9c0690ba6101a561c2a522412afe34e9102957b0ab443e88870a8a1bdc4238823109e3a9c170878519992ade147906a956b119c34990d49553020c9a84a9f809248ea546c795239529a61af870c94cb0efc8294a63877e4af2530c6e324810d6637283588207040c59d4a358dc61d3a4fac7251fb2196a4e1c73725a126be2288f78915300fc453c25b1ee521d6311829d2376196a02dc87500ba016c977487580ee01e41258f6a90c3114c2288d048d9b305c35dcc11022a1b2435d83071f0e308c4f5862f0d9a2e845b1803f172641bc6018bd918561cdc3a6831116651b3661189eb0c5e304408081150d9a1aec1838087193621d42dc8a1713ce21840f3825b138d1e8e268854d169d104606684c301890c2e3b18c82839702cc80941158396304408a827d138a0c2c08a84110506300a208c30b022a09fc606430b822a09f44e2811506160a24065430b8f46104408a827d06160c1c45485ff114e0862454c11504fa0c2c1838211114f011c5d044118396045413e8333064e099c20847a3822a09f4021936304ae1e8c08a81cb04fa36a435247a393ea0452208c6cd0d760c1c2d9821283974e3464081cb022a0a3460141cb83962dcc6118ba11b0a326a0e5d38d022a09f436686bb06160c2418385b30f46084a0c7c4690aea063c84841158396045408084110396384408a47ad951a41aa3d1c2e904e5045661181cb0f5a1e8c45386a30229229e0d3932d172627ac31786c90d760c1c3a38c4d17b2300c3998e3e8f471eb408a87a313d6184c0e586a310ea2e84626803b0e6640f23d6c7ad039621d43d687a313d6184c0e58ba1277646643e98c39109a1a8c666856b189921d65d08c9b180521865548c3889e740d427947a3914e311a38cc2ad08be409a0e5c1cb18450bfe325877b127d072e0e58231114e27ac31786a5261e0bfc38c8c0108211c6638c8c11188e2f0c22882ad009e409a38cc33306620b445c88b7916de0ab43d193dc85ff27ac1188257188e184c22881a70f5a0bfc6088bc31806490c5d042ffa22e30045d08fcf183630cc3e883ef25062f8a0e5c8a71822072c61189eb0c5e1a9c3bc8c17188e069c17f911724d22fa217fc9eb05fe21845e186f788a2184c43e88470dee221c4118f6d055a3a9c7c180a505c20d341d380090a42487438c8c7490c327ac17f92d10f5a2e848cb87d90fa240744488bc30f63114430986f71eda0ab47538f83014a0b841a68715074e0024290921d18e91eb64d88be88f470ab44f5830b06123db44238f831e1e4bf40268b830b7a09ec21c8406875733a41c2c58710ea21842d0434b93862df216ec3cf05c1072e6118c1105ba229c0d381cb0696058c5ec434b834e2f64186927e8397072c5ec430d860e0c345ff41cb834e072c1c2816117aa0d2c08d8c0e870b27ac64a87370c5e1b241858bb902be40ec04686110fb2151493b863f054e16545e941cb93d618bc0d38307070a0eac5d781cb026e460c2ca8bd318160a9c0f389ca83971b2435d874d06960a9c0e543ab82c22f541a5811b181608e45c5438593d6184c36486bb0c5e1d3481d83850696072c15380450d9d0e160d3816117410d2e02486ce85bb30444d788a70d921aec1838c23034e27ac31786a50bbe0e1416e81e10f460a9c0b281610e9a2db41a58ac30e6e1ec43d981c117be0c4455f8abd099628d21a5cb6d07560d2c56347a386120c1c55a8ab306e60dfc55b83ab06950b76623813713d6069c30987a30f5a2e8431786c90d7605943a68b6d05ba20748008bfd0c72302c2ca8c588f5b18bc36486bb064e0c2c18482a9055a4d5413984391742059414c874d18162efc0568b6d0e6e4f8c56347a393d602343ec8545203a18ec56682e2870b177c18483070f4629943d8834b0f5a0dfc1c28a608f5b0c241838ab9072e298a3d1c309060e1e8c1bb93ae8f470c241838a6106e6298a1d5c7b10f4a2b1a1a5c77906620c9c18483070f461eb43d983e315b62b145608ad915960df41a58a69113a06e445483ab153d2b0e184830715760dfc5614b6d86120c1c8618acd86120c1c1bc838b157126be45386a70c5e27ac6488c1506620c9c1848307138a0f9432583cf15762b0c1bf8ac6914f229c5cd81151845229e7f489af13622e6c4538acd0c5e27ac63d8c5116ea3c8402b9056959b)))) (q (q (ReplayFast.packedGroup 6 0x18041f986911c761c0c4b982e9030e1dc41fd8955122225ac1fa80ef0ffe20f42cf838709420784490832d244d061e1f986ff183e0fec4aa40ef9e42175425a87870cb20bfc32583f70c020fcc3488e3b0e0626143c28961120a0e9c1118973022a0ba421d842f07ea10d432085830af61dc40d0851707f62554250853101de0ce447882d1013a061a381c3f50f0624541c384cd124a239c26087031299196621e842f0cb2261c4bc4787896a0bfc79086431a5e0bfc32885d50b5610f41fb802d07ea14be7e28278896b22f42ea88f70a5e259c49e83f507e61334470889f096914be45e82ff0c9624ea25bc3631f010bfe30088bd0baa3c8425b897115e23fa434888df127a0bfc49f92230f0e24dc29784b5896a24d246fcf210baa12dc578897111be261c4c2877f1305237e1748601096e088c2ea8f21117a2bc47f48691004e0f0491182d1235228a23b8c3f3079e3ac225bc601117a175479088f7120e23fc47e878b120623ec348877124461ad4297924111f212dc46f4601917a180447b843d005a09d413d8c970c96240a64bcf2118d623f25c8c6f9087a10bc1fb84350e4631bc9ba46018baa10f41fb802d086a4d5413d8b910df2180c3008af121da1c8c9ba4b91887a00b413d8275117a3c845c88c6b05ff24f44a082ff12752e4621e802d04ea3c845c88987130a25e43bf864b1305261e3c48783130e192c4c04b91887a00b46364af1887a10bc30186010ca928a61e783d11ca922f6174843d005a22f41ad82ee92e310f4217865b0bfe4ffa4b3c43d085e180c3008658927327ac6114917812e3012484c7890f16258233ec1090be31c8c44a45eb887a00b4177d2e105de0f922f0cb910bc117660138435015517560f28ee107e65012177c3b104f5079617485df05de235c33e85f10c96190c0f285eb0bb107961fb802d00420fcc4b9896b1222175473c8679120a085448b81e505aa3a12389c32b1f6517663218f2107ee0fcc4b385d50bb219dc195833712de0f943c189388be319f438989090bde17c44b54909887a00b41f985df07ee0bbc46b867d0e2624242ea86790c8e09d2484c5f112e51c4e33e88d705de177c79088d107ee0fcc2ea83f707e639e433b8905120e1dec484467d8bbe0fdc1f9867d0bb20cac38948fd920e1dfc484467d85de23422f4c52f0939178617483e485df0bbc2ef843d085e4fe417789790e023c821c1c6fb0e3a4342177c2ef0706178464b4383a45223f4177c6470706177c17785e90cf903060608dd48cfb3c8438089048cbf19f47174383870628a432186470b7a3c8421e843512e21a3c8698af10bca197a602d1f11a7209fc6984971887a00b433e82748b6f236c46c878911910e0e2ef86a905d300b478390131e0e0ba43218647180a3c8417785b7070625c47fc890b0f12244a7fcc3f707ea401c497893f070e1e0c4918ff9130d401e1fb83f5072a0e3c3bd891b124e25047fcc6ef1f8925c632f891091ff3fe4483465f93060e3c49e45b7805a5002177c3f7005a008432f86e10b6d0ba678383f3180a0fdc4b885d5087a00b480c900712ce0bbc13a82e911fd0bbe17788ff8bde23fa80cd019004245b46a482971b7e3a5414588bea03300b4809c2e921dd401e21e842f200e0a5c32e50079e0e10f4016864b04ea0ba447ec5e10bd223f2783c42f180a0a5c9fe9262992328a41084971980a10f4217843507e61a5469f8f0712e230e48098c91200e4dca783c43d0d2a10bc9fc4971886a1a547838970a02710bc34a90f892e3301434a83f707e625e44b88e790be2240a803c43d085e0fdc21a8c6f0e3a3f527fcc8f70f1224127f4c97f12f21e2449d4fcf92be25fc3c3897897cb02d45f28cd29a5f26043c18978923b24743c28924980b30149c68d2e980b00848b6869f087a10bc83d8ba5180a0a2c14b890e9a5f1a7c14b8d2e9f3b26043bf897e9a5f10f4217802d07ea34ba45bc3f507e6236426584b1116e227c4654f87887610d490a854682630da4098438387060dd41bc89128707242c1c1893e97d3159c5f44d2f8cb2196c6978fe09ec3004c0f54c9b88761ad464d4f518462041c03a4f219dce0fcc736c40d1db538fe20c8efe8dcf0fcc6b042098dce16ca0fdc1fb041200ba6d4c32d1ff1171623385c49b27056415d414589a605147ab4d858aea3efa690c56526d9326e22186c70e7a4062288c50b01c2144264ac0e7260a038a0ebc32b0642075a648c22d1cd21a12647c4e51b21320e1448719055a00047ce4c7b859218a49734c798c961e943a54a6386c2298a3cac71d0dbe1e543a346f78dee4b4263ac7230e9928e651c84bf09962be2632c32906560c9c197832d23e53166129804300fa4ed41ab821084bf0b9c12f412986c21c1c038812898a3010464742ed86b60bb41f24c4d8382430260bc35b05da0f8a60ac4dd0a21303e227919c981b2ba4205470f86be1c3a605c35307c9300e455929c845b1a14116868a97ff4d6c1f64bfba2ce39b25f4c453273a11ba57ac61d0d221a12410c485090e2082357ceed27d63a422d1c3cd02a648422cfc59f0d5e168a535c37f14d52bc65788af497c73d846b74bdf89a6052c1468f5109dd2f6621b8f8c94c7088c5314bd58abe2f4e2299384979f2d645ad8789167d2c565b4869d16292f068f49122977f154c58b4bbd8eee) (ReplayFast.packedGroup 6 0xd2e1969342868f10cc8b9432f8ae614f2180c4511be50bfe2c68a5685d70a44998424188b6135a10bc05f2649082e01b90e4830f04e44d140ef84fe0daa071c1831c1503061d88c0a812b03040778137085e008404a80c3818605640a18d1a818737140a38d0c8183030c06080ef026e008401580eb14c2038a061d0f701833c8406081870b6d030610b80c30182082c07781871e42232418386eb07061e0c1bb8930818703bc09b81871e42008401583f3018603ac07186e91ab2090427e82eb0f1a0bfc4af82f18df61c7408a90d085d724d42588936848303bc09b8021005603ac37483f50911030e0c382411236030c24583e481873c840c380ef05d625043c0893709fa24cc061839306fa242c493826d0e46009c21a8dc506e204f447680af1b9e35cc2ba8aaa85d70df4635892684833c841fa878305d60c0407781371e4210ec217850d04820f441c483771b9e249448c85751f8d09061208c6b06ee24640618928848325340618924842f03bc0c3893d042e0e24490421781de061c49e80c104160ddc496420b8dd6402a077cf21087a00b445c832f076603bc105850305fe085c4b0834b0f2e31b210bcf2111720cbc1d980ef0416140c284878d0982250a105c4a109fe0fac46c40ef81de0304016802105e2082c10b83f70dc217f42d9420b87660cbc45c80c11e42082c28187950481082e07783b306e60d1c299820a86e73c841d98f9d01de0cbc45c843d07ee0fd437283591f8a058c9998a2885e30ecc790843d07ee00b41fa823124520bc47ce837314fe1b9429743739e4248a41d9823105e23e74077832f11720d1c105878b09190d1e016802119220862077c0ef243203bc1d9832f1172030479088d90f12236c79085030dd63f4c17f40ef830e030479080ef068e3fa406583730e66260a1b9c3471e420ecc3c488da86971e344bc43479e420ecc07788b9065e140c28483470f1a248417f837318d624b21a3c94312c2131425588e3242a253a17fc2ff12ca1e0c4b042ff8f1a1e144c242f1896e240a120c9810f0a257a077c0ef0dbe22e419785030766030479082410d921d1a120c6df0df243443ca8723123a0dcc4958785126103be178859507663c842cf8923068e1b7417f890701de079c2f7897f0bee25d410f85870b4221c440b83cf04810bfe1d9832f11723c842ea84ff129648a47ce834b05fd175621d842f0a161b8c7ff897e8b3f0ecc2998f2101821ccc06545338716247a246c95f069613fc4a984a912910bc61d9832f11720304790848d07ee140c178931712b21e344b542f185e225643c2879512dd12361d9832f11723c84246896d0f161dfc4ac896f09fe0d2c4a284a912a1123606082f111b23c8406083b307ee16e437683eb8f1213044a543e5898224ca10bd0f7042d0ece0c388c8865f3c840608a97065d0d2e1fa83f30bd10cbe46d830181821d2a17fc4a912ad0bc61fb82f08417030479083f707ea0bfc10586e1124616cc2fe8f9d1f8a0dcc49742ff805a008487b8217245225fa178c6e10b710bae374848e830f061c46b41c787664d920c3c187038e0fa20cec021004e01e20c3c187033a0d7c17885ea830f10f40168187033a00b41af843d25c209d20cec19d087a00b40c3819d05d60304177c1e5117d0bae2178021012d067617880c10d4e0bac3a582ef1e4200b40108027005641bc1538b9b11b2484c1f287811726237438e819c85df0fd41f984fd0aea12744ff88d885d7030479080cb0e66236a174c5331f8d07968b49088838f0bc421e802d030f0bac13a40ef920e25b48848922818317541a582e9087a00b4060835305dd0306174834b0e2607940608691022a10f401683010c8e03bc0c3843d08760fd419d83b707621cb47f0418785a209d2077c3010b56030432380ef0462061c174834b0e260fa40f281c7022a1804790843d07ee00b41fa85d907664b84196832f04f20bfc7e283eb04fe244c488877b12290fae1f98c491d190c06060869107ee0fcc174834b0e2617740e380ef0462182a17fc021004e32120f2c1c701821a441a580ef04620ba41fb83f30c861c4c2ee860a838f0d2c1af85e081830d2c21e842f018219542d5870f087a10bc06086550b5616b41a582e91e420fd47e7830105fe071c7f0833b07c9071e7908fcf07d20c7c0e381e485ff0d2c077823105d20084013833105fe0fac0e3807486030d2c174832f064e0d741a990d103cb3c847e7842f004200ac7fb80e3012a326c41388ea818303bc11882e9085e00840608641122e243a060c34b05d210f401680c106be0bba060c2e906961c4c07782310ca246ac0f2862f087a10bc1fb802d004210d41f98607018217748c383b325c2302c1938345172631bc48f896907ea079c36e859f1d2221c43e18301017e120c2468948818303bc118865123560d2c174843d085e0fdc010843500560edc38e8c0b07ca061c193835d18de418c0748969123e23944a481e701811906016802124890d2e1a588c88c0b1034759460185d218021a5c2e90696180675983f3096b103475844a19212260c3c6896286970f3c79042ff869630420c3c02d004216b410b40ef85fe03bc25a8f8121ee0c9c1b188f317220dcc47a40ef85fe18042ea83f707e61e1c07787971eb21812077cf210c5e07942ea84b50f0e196417f864b07ee)) (q (ReplayFast.packedGroup 6 0xf541f08f970d0e119c3948772922b02cc0a180cc92273e2c9bb40a7852e029a488c2b921b121ae0b1830d1b0902ae2168818814f21ac9c882b7004a02ac0539119144d231e463915e921f0c440ac80c8921715e497245158a2a49d2484cda3222e3bd2483c7390f6d24162b3815524e1240e39b9361207523fe915849d09be142a47ec2c711f706349d548f98836327247bc15f26e123d630e8ab491e737bc94748f1850200ec100c56517a50066269820101660da400c41fb80ae3db442080a303f645f2476c1d9053200fc12b8215215616bc19081d706520b449888837219123ae3b18ce091d313442a68f991add0c2e3b8830a91cf119c36986290bb923961b4910e91c71a8c8d148c58aea2312470c74315aa2c521cec1e70739237e14e862307124f2246ec29d0c460e249fd48db85724fcc635868691b3058491c48d79e464bdc7ba48d182c2405a2a3c431085a1db40c8854684bb445412e8b3c90ef134c39b8876919f1cdc99b8bfc89cb139422048cd8b060fa443989f2919715b444e433b86820cec0cb9064919311ac369443788d618743488d3f086d231e6d886408ff31fe466e48c588ce137483084450cb2189c0b38821236d230630e90b2917f111426e86d2917b32c445dd171196d22e622288b78c52196244fd19323f922761e692a490e70f341e88ebe90e3111426e846908811f263e487e901912126a048c16907b1cdc2b39099109a424c8008fa4902f36240808e848fff00fc02c8cc320ea0aa40b982df1ea206b23fccda302023aea3c5c62908ce19443c54013802637ea3e1c28d13851ea639b907e8f43119c6bb90608f3b0f3496a479788ce19943c54795862203223c6c4470c463e223c5c4671a7e3e142204787808a438a3c2c27f06221cd41d1477f807e48223bdc56b17a51dc623386508a833e4469041fb82e60aa42a04021804207ea3a3c02117f504a601081288e5b00845b0471f8042411a387c02114c908ae010822a82070084081470780422b62038c02100e11c0e010870681b7008406d46f380423e32251c02109451bb601093ca8dd700846ba46e980422a7a373c02122011b96010914a8dc7008494946dd8042455236ac02118f91b4e01090968d930084817466580421c7a32cc021238d089e01082268ca300848b3464180423e3a220c021088118d60108f4e805f008401746038ec615f2300d34f1ba226ba29cc0210c3a01642358f8d0596221482a907704521a243478693078614e424445ff9d063a022e3d1db1ca1164e010805903b20a6c71792a3153d161e6de9382886f0084348861d08863e342c384370d6e171c78d85928beb00845db45ef9096303a213c69b261907be2ac8b8320d211ba00bc017084e36ec0f745eb80163e0a2f4c4e31fc117960108e2f03b24a8c16285f314ca2b322f0c9af0e6a15947cc45dda7da09e229ec599047614f22ecc4d10a9a13ba2eac021088a4fdc23484dd1712330a2e9c69d217116e631193fa8b6f01140b391628b4313748da459f879e0b8a2cec5591ccd16360af8cba8b0f008430e846b08862f64876453d8c7e00141c582e28a6f09fc4e045338e7242ea297c849103d148e20a8ca08a1b08942fa8e688a1333ac95345038d361a1c5ff8463045113f637688e889eb1cdc5ef44d79b1e10848ff44b78efe1e0c51240cf8a2e05f427a40c9819e000c06444b1a33e4fd2250c49b23190e5e8cd830087270e5c1c989d886ab0d54102926c891b00841e0822a8913008462a93e10ee510f609d90b11f4510ee5dc87be84eb09d451f9106886b0404758442f85323a3a207c28d050e3a121fdc29b0cb90fde769840d1dbd0fce3098abd0c710d9693292fc85e3103476942ef88320faa110c49500ae3ab20cec2230d1102561968d56805b214c3c8402b93d6301a013d26b0d3a4e5a010c095033a00843d588d68043235c0108f21033a1e941774021804200ac4648027119900ae0ce86df119a0084464819d0f0a235c17888dc804f1e3446c4021833a00b40108027005602543d787a9094106760ce822111ad0d2e196833d04cd08861a5822107ee0fcc739811506c90fd61dc810886cb1d4421e8021004e10d41f988d10dce01dc1b283f514c61a3c46086651dfa3b642078ee487eb23443a883f507e622ec7c38e3111960fec2918ed286cb0fcc37f86f9119623641fd85e518b50d3e11192568697237404a87a10f3a0bba110c603044202543d982ef805a0084013802b094108861b2842f0042025434e8221012e0bba110c027086a232411080ab04da122446d4221919210ec04a86970d3a1de42ff86030bbe0fdc1f98e7306ca00b401080270056236c46888d9119e0d2c1a786f3113a21cc24688c1044223743d084a1916e484a246c22305a20ee4244c379118d10ee21d81ff1192236c1c588c4887707842ff86030bbe0fdc1f98e73012a1de446d88d111b2233c46488bf0daa0d3c31a85870de61fe42ce43eb88263b3a1b2c19d11ae10f40169340833b06741f98be486970fdc36986d90daa16e44b541f1807a07c2186c30d23d50cd619a834a86bb0d749e940638586018a175c38f15450b3601c82ea81e70d947d340d181e60342123c2cd048d0f9623a85368767118c2e94389803e438a1c1d32b1c290df62a890dc86e700e485441f1851607c21b5c0392635) (q (ReplayFast.packedGroup 6 0x350c7708e211dce3acc602803b028e0f3c11d8bcd011d0afe11482bf0ba309846cd8261045247642e886531d1e3b847598edd180a22bc773465388c61a5414b93f318d620622e8c22923b209843b28d4308c618743498d3f1d1e3b847598edd18463014891823b02be1f643e887d7203a3e447108c8b1dbe15dc47a87630552246411682db0ba20f141648f9523aa3dac397873f0f2e31a43298a328dc30aa447a426184c2210411442618452098437091d91111236e025864091131e142fa84191d2a3ae47138b5f1de62b7c89146e18452098415fc5f523b2118c4448695118215e43a183e1057e1efc19686e10e210afe34a88c10af21d0c1f082bf0f7e067c37085b51fc521068ec8cfc8b3f3a4c5998dd48a830aa447242618452210413091d91af636746c48da110760a2c3ec87d3203a21342a08d8d208608ec2cf82a91ade24b46d345419af6367441d87d71f22157c94787350eca369a130c541180a476402f88b511b6010408d84191d2a248475c8e270076022447884d30abe1f4477f8b4f19161a4c3978ef3076601ec7ca83df04c1236e92e808b0fae3e4420c8e27028a379a2a0d1d900be36cc2a048b588323baa2a0c76524ba106477589211bce3bfc04484830a821f5a457c23b0a5d222634a829727e63f1c40c4841845220c68ec8785883235223b2c3e10d2a0ae414b82f8845300647678765003208a43c2482985160a1474347859a823a3475891230fa621342fa8771981e3b4a3b6c0191d9e00643b4c4191da91d9600c8ecf003208a43b28d408a1b0c440ac850c8ecb36647468ed11d6223c414091231db61f443eb8f9102be157c70f84d3028a322c5758ddf1da6130c08d8577132508a648882288d13154c5e9460588323a521ebc44f08a636b215fc2bf0eca0f5c91a4569879e1e12284c3111b2607c428487d48a73134c0a48b4a8a470b2c437901f18d642d2286cf61019910de22388dc87f305741e78735217e00ae8f68784803300641fc802b126d03de3e8830480571a5415c829711b64fcc635881901ee00ac9b34305811e00ec747402ba3a6143417a4019803200ac639893684ef076414d93770cad006613b80190f0e00ae015894884ef00ac1828523086e103413b4437881a34046508bab086e263a291c3050056439c20683f91a022eac21b84430a710c1620683050c3a110c0158d3b0cb23b1402b8e1b21d61f7c3fa852312761a4422188dc8a4733e472b91711ece376a182c4430056103430e86890a4619642b48bad081a18742218659013a0664071917d053a1f8418289ad100e18122b4c02b0d12148c0b285690d2224da344c02b1299181613f8e171ca63aa409e88ae8ad3110c14e9127003e16e2071c17d01c511560ac81471b9100ae5fc802b0c0a15a43b48689126e103476f8d9b08aa125402b862f12723b7c61382850eda37840b18b151dce15547108d9b1dbe370c26c90eb2416149a3b6ce211dbe370c7954569926e1da43028bf9005610342b48d9b00ae17d49ef87708ed310345fc802b126a18bc49c84368d132fe42fa802a8b9b485c1d145698c3a1a444a085d3125609761f489f680571034759893704ba00ac00c840d184e15a2015c62f176a00aa18ac9a11cb5097612e8019126e1a4430e91230fa23db44948e7b22fa0aa45ba81730b9a119c9858315230e00943b6876916611736206893e862b3db48be81731cf60aa402b845910821a4430e84670d12461c2de85cd0eda0c544508493122d1dc672d91331dbd1c5e0c8888884bb006449b825d081a1a4430e846b1a7e010402c86c90ad31dcc747425d926e006402080590d921a4430e846b1a7e097438b840d22461f443eb8845100e396c0aa82cb21be05cc96685691dbe23d47734717881a3b7200cc40d00323b72181c23705ae20a41cd83a310621c5c1814019881a3acc20688b50ee2252c8f187d11eda39ec154803900ae020430e83ef1c5e3a3c14080191c4125161b48ddc928705c44d249418b5a3a3a45ac7711296478c3e88f69081a366c45a8e208ee3103476e8945129a148c4a0840d0ee23b7c340c6811c411dc622389370d22187420684670ee234fc22084e31285253e00f9126929b439c4a4494b881a37822b4c3d30ad206c24a2c40d1296253413bc27712892536291894b881a444c6cd4949881a350a4a2c415194d250e6118fe10f19148e20685229283103420a8cb29277103449d8ec6861b0c340e4493f9b86388249ec561251d24ee20b8cd08cff19fc2ee8440926f103449ac4131dc124ce1e990e8926305549ed492f861e0e8a23ac47508811c063cc91ca8a5f0f3c39a85610e02167c2978792925b23d46cf4929881a366a11ec23d125233d2495c87325be395a494c23d19a208ec6654333805e11e405e423da2223b1c11e8e88864f0c9c199826726c5249e2d6915e924b1c6c66f4923887e07ea212c733084924860af8eea923f093c7e5491da77e380a31bc637071e4a9248dc1d9005d246630e86930d0903ee08080590086076486f9087005e03ec1a84917a5720d0a460c4430d262302275c54d09d51dce02185e585361792310c4d325d5139631084e4887315e434e85d311c210e40db90748903120423f81ae89133f6c24486848e5333fc88b8d468d0f134c0998003237d08a634a82b9052e33dc9f982f90452) (ReplayFast.packedGroup 6 0x26744d481ff07162662349c2eb071f26744d4838f132d19f608480f68cef288450f878913ed18d607b84630c6a24fc5448677080d18d64a0836101ee0a6c33e821286c3099c23180f70c3a1a4c69f896512d6010c02f896706c2091478980f91bfe18d47fd90328c6b25ac4b2826701ee010c4b3836100be3c4c6ff89630d26195c7ca8e6b0c69259e07b895912d5025604a937e92873d744a1496584ce03dc4b3896b0086017c4b2807492d7099c0b78693127b099c4d2915d127925a614d899692cf1a4c4a0437f966e2c9c1bf8b46923b2474689815d1ad525961298963a7e225224b0d139005d257e33b904492b3010c879495781ee010c4a4494181ee0a6c32b42cf88c60f0c167492192423bfa33bc6791c5d12de4fe84b719da27e21a5c4630cee502c205426781ee0d2c08a826708c6017c3b986c38dfe1b0a133c0f712820c5c273895704ce088c717495781ee01248794907920e42ec3db49559de6156477f4307860e1dca4a9cbbb263d25464a8838b06fe2cd24a8cb1d06f22c8a4a6c9e313e20de41c589e092971efc3af90ba9293076414d82188697187413b80f6833b0d2c0ce82669237012448d43c387860efc345494181ee012449f8a50833b3d7c0ce437b92820dec6b6494182be051c724493f853603da49ec93d1aba0574687493d82be05646fb493ba036245a496c4fd080924a632786651fa91b8653d8a7914d629b21bdc14b1a4d0bae7028d1502ba35b206fc6e101be0bac594837b1671248620e8ce0923324641c78a85150e12b45164919945629cc2568a70922f245c48c8b2d070e2d0248cc395071e2c8a48bcae5160e0e2c57646e1878a4fa406f45ffa65e1b92273c71b01ed0df67a385fe81ef00643708ecf06fa03dc30e891681ef0df427380f70dc2335407b841f14251b8607b86e10032334c05a86e18c3a0df43708917888e35442708911888e0a7498046e18dc203dc1be915d09cf111c6a884630c3a172c2738af5004a31ac9c448358ad63afa393c045088e025a273c4630b962bd4205872709cd17d620e8da086fb17d474785f506fa17d441a8d4291eb1de42bd48358bea20d479b80f711ea3acc488823919a9244670e87d9203a0a2c15482de91eb48bc41a48eb883e3282472c7351279237678c8cd4906b17d407b8cd50bea3c6236ac8dd114917d607b80190bea1b5420d8cc88dab118c41a862f13d6187436a85f501ee331c46d85f581ee006420d8cd3106a18bc4f5861d08c61b5407b841b1946118c41a862f13d6187436a841b01ee17d4472803b0516106447548e5906a110c47245f581ee20d420d85f519b123ae04587d11952296465f48c1994a296465b46d58d22172c57a8fdb0c3a1a4469f844308821b546d888c091cb2294379806511bb0f94442483581ee106c41a8cc691b7107474a483581ee20d4457c41b19ad20d620c841b11b620d4370846301ee237465288e50a9a134466d85cb199e2bd43a888ae91cb118c66d85cb19b2333c57a88f111d5237620d86e101ee48bc66d48af889e448c3e88845115d236e78b86e0919b124c29248af8a4a222624988a2906b106c07b8c9c9033114c7b6884515b6393a400c14b19151b8607b80190d1f106c669453b8502161215fc10117b908a61188b3c81ef444c07b41dd878a4c9a07bd0e7057e07742fa80f683bb08a40ee8e3881ef077474781dd1b3607747108d431dbe0a2c64580f68a5f14ec34742bf8452077415f861d1002111c8fb898d1d663a3c6cd8edd099e388409f91d91dc208ec13f83cd10323b7c2b1852f013e1b847734819827e05d422e85510a824ada400c22903ba350c6cd8e211d1e3b740ba8155007646bc3eb88071f22158c8a084ec8f2f0f3416d46538076120c284422983ba08a472d4541900620043fa8f6d240112a643983e907cf160455641dd857e210415f861d0952111c4c691f723b208a41f385f509c206640ee84191d72389c7798e4b027a156c6458801251507762298e511cc2395472f823b04fe038c8ca82a9053a49dc8878a9d03ba3f9c41b43e788a612a48fb82bf23b208a41f384191dd63ae42b38e2702ea4ec2254c2bf08c6194c36e8541095208a46c18d891af6367c01d82bc8f170ecc7bd44a98ca617d42a084a908a60afc8ec84191d2a392c01d8ef31c4e186c09d876580163dba34ac28117a5194e3298841057d194e15f91d9116a0afc25491d90a8210640aa856708a63a542e8c03b24e116ae8ec88b48b4b1064779454190620afa254c229057e0f9e8ec83b18832398215fc2bf06fb006476742bf8032366411482bf088e18bc4f5876d0d22006414e878d162616ac2d2878b1d1a1cbc01f939b23ee00647589127026e0a74769856d02fa09fc1e68d551006200441a8f6d073e150472742bf8032366400c82290eda3a341be82bf00764e6c00c828b0116054c3e887d71eda201c1f385f51da2159c46688f505521b5c0268eb107620f346ef81b5020e359a1f3c1530ada3ac4769817d1aa90ec64658eb0857f0a5c9f9825b0d220ae417a83b121de007c012939b003212a415f930d07cd12a614b93f304b61a4415c82f5076243bc00f80250c3a110c55f83e6857f3b440a982be86fb00646a042bf88a635047698fef02fa12a4261837c84c30f3494b4229a1ce08a42e8826123b2118c15f88db1d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313a06fc29b01bd040e4fb838b13cd037e32b85b101be040c1aa821a82071c2c80d857b179e080c75f40df8cae16a45138019020607e41aa80f701be0ee487741038032195c17a92231b2a16c408140bd838a02f2126c3350211090e6ca8d60840f0b4471741038e162d1408240f783f2093471b8243040e040c6064021941e287c3c08a2280330d2c07b80190042476c8b54401850e109213bc62304ed0c9e22185b886131b8c2c941db86120c9a00ec01d03b5074e72381d287f7110c55f43e38dfe13f21ebc43f0bb90e5602c905a87271b8c98f434f889a0f5a173c2e7069d0e3e22d8b7c870f1144336438195aa31821bfc0830df90df614285a286ef010c5bc4375869643ea1b0c04715890d5e22288748683070c03e432d82be2d3a0fbc1090be225220fac1f7088103d6021807918b2345a054c059015247bc021832d068203d438f81f51fe50d2e010876c866b03048624333879e0dfa193c72b08f21b42190c7691d9d076e23b81da84ab051c70f421b8af624ea0edc1030949008607b802106422e6423185cb15ea1c74348861d1fb634fc2d681db04aa0cd43b1821b0c0e43dc36f86c115961b4212ac69108c618742e58fdb15ea34fc2d68f3703b6472c3808a8d0f364bfc4a5825504361264606432180421a4407b830785362d52175c4990da1008607b80d100863fec01042e98aa63ada16cc50b0a22487a010c46301a2017c36180f70042110c0ed861d18de263427084df1b220fea16ac08d028e38b20e4d0090a49071e22e889a833f07240cf81c7270e39da071c0e31afe361a133c2671b3e397c0ba8e2484cf038c6c181771af5094e231805f0d860ecc7b5807a841f38fc7734203967e2c1416c8ac883ef138c64741d3912e124410941c986fa3dfc73e41c78aba153c73a419f8ae23a0c2ac8e7e82533b742a78ede820b248477340d993aa271c16a89de817b02f450740d1a2ba237205eca230efa2882010c0f71f6e034401081d301ed0086231802101ee16c406880430252036402f86c309ce187405e81c7020a067c08c934504062714960419f81ee017c02184630d8601d410181f9138a4b040b788270916040c38240bd8042034406c80bd03ed04a62da805f0b7601d205ec1c9023203dc021805f033e07e4789812908ee02f20cfc0f70b62017c09083210086067a0e4c0f700be010c23186c30c3a01d410181f9138a05bc02181c907861c7c96041f781b2250a0e9c46312bd067e14d90c482db010c86240d981a20364231805f0d8603dc01084e7033e118c02f86c3008618740e3810512a6286c10193a70ee5041602183e32182416206cc0d901a203dc02f84630d860c1a06cc46301a2017c36180f7033e03dc068805f01b2187401081d302da286c0fc937701a2017c06c80f70042074c23186c30209074e1018a1b02d9036623180d100be1b0c07b80d9033f04543b940d981ee0084068846300be1b0c06c829b125203dc082c043239a40c42f240d981ee034402180210b6232542da811b03ee1efc30187b681a303dc01085b10c3a034432386450c8604140b7882701b23f446a882530dc10366082802101a2190c322864701ee16c4133832103fa083c9a5832d06520ba406c81d303923544296819e85d3019419986f284cf008406886430c8a191c07b861d1aa2094c06f419d9a0e372a082c02101a21914323861d020a0672129c72b24f1067601080d10c8a191c30e8d51033a00942ee419d923603da082c0290bba354206cc423071d0346068816f01ee034449f861d08c6139c06c8049064e067408280d581aa07fa082c93f09ce03dc024832701b2187423181c71a7e00842ff80f709ce187423180d9127e0124193819d2189036606880d902dd03864fb89ef06f2288206cc93f01a203dc01084e700920c9c08281f701c2035406c80f7062e118c30e8d3f0042473494686e515d23f6c1e1840102da151c23d81d11b22486c3b587b70af5041607b802103ee24fc32f878913ed034607b802103ee03dc49f8105004216c40688fd1040b08141c989e90732272a102c999132e0e544d441ff803a4aca068c0f7004207dc082802101a24d2c07b820506b224fc33e838f1eba24740e981c904a607fc717425385d60ba434941ff8f6e1a0c2f34105927e118c30e8d3f0042139c07b8049064e07fc18b8105038e2ba43728e2f017217ca082c1ff127e04148e8825304ce0e341c089ec84cf27341bb89ce84a7266c4cb83751339041601080f703fe07f418b893f09ce012419384630c3a34fc1298c6b1c5e08b41dc85f30e1e2ba405c87031e1a0412129cd07133626741bc89a883ff24fc27380f700920c9c231861d1a7e00840ed80d1033a0844012933b1f5624b20cec5c106b60672068c0f7004203440fbc64f27f9034649f8aa70cbe26741c3899880430d2c07b826706c2008402f825306421ad430e895903ee49da010c0f700be010c0ff802101a201d2129c04304a60d5c03a436192ae0d2e133816f127a139c31a85c104ce12dc3248d5106c2192c07b84630cca22548ee834b09223ed44a08827133a269c3c189aa92830bac4ce8999070e265a49ec26702de24f23c4c38713cd1a4e4fb8a1f0f06288a25bc26702de12da32fc9cf2652276225bc94109ce0d8431a84911f6a099c07b86930cbe12da349c2eb0d26) (ReplayFast.packedGroup 6 0x38401580191cbe0f442b88d471dee4dbc1cb83010066214466c880b0202099c94b419f80561de42bf819f141d07f60158e5f01c31de4015858101c207f43bc855d00323b943a983d1040907f6070802b1cb504162c0810483ef41e4631418d909e090c425412980323992070c02b0ef21604070410587d221cc59f40e18ab2283a053c46500ca1d4c2278559109607dc6c08845055216f478a852b081500b60a991e48057038476f80e1005610dc6a3402b8056110c070802d0252103476993fd00ca1194749918105ed00ae0708edf01c200b400c8105014e00ac21b8d6880570414015843718ce0634691402b879e35c47a28e4d17a23edc2b287350296134c7038eaf005613ba0c6c4d30bc1029e00c802d01c2041421b80a71a7904160438c67020a0a1404687d3109a34247bc8ee8820b021c6338eb71dd2040439a81048253029c75b40e18252110c07081fd0ef200649fe925f0eea42946a9876f1fb20ca4114412983fa063409480e10ea60c1c21b8d5c860f153c64f88b121264dc43398bd1140d08a635a831f066504a607081fd031a1d4c76e8129193e23dc84988b083fb063401680a71d6507de23280650ab2116c3a9884f1096360444888450b7a35f42058429119906360fb87790032063422181fd0eea42943928d531fb227d4194865522f60cca0fed25f01c106360fb855901c2116c3a9802d0ef200640fe87752446063478a840d1da23de44278853193d07f60fe80e083ef07dc070802d0ef200641838ccf066a497a0fbc307005a1de400c83410ef200b407087530ab20c1c0fb845b16ba08a41ab8d3883ef00640fb83418eea488c0c68f1509690cd63ba922311f508a6019846f24e2213442787d310a6022c1cc838d0f21038600c8ee501c200b400c8559089e08a45e084371a9908a622785591d320f3c7db8d4d050a11bc426884f0fa64074835919705c6337c1148dea860f029c01640e1805a00640538ebc805b10dc183802d01c21de431789391a86366c01082ad065b0bdc747402d81c200b4759430781c20b9e00c8ee481c310dc0708d47005a1de431789eb0042038400c82e71d6e11441838d8b0ad62f02183c2ad1d260bde89187d905eb40745c142e79d9a3abc6b88dc1054b15ac115420596ba354c59f41ef855a113c0f740e1803200b43bc862f13d60084102875301c1090e4488845071d081622785591d3208142ac8ebd1a9a08ae01d8694840f15945e040e1944642946a98fd901c108166cb8bc11a09035675e8d4d1b4a3bbc4788e98805b10dc016801901aa351c6a6875308861de414b822a8407449448741f9852e231a016c77905a61b3401080d5088600b400c8e8f05163b7c7728753052e27d44ed402d8ef20b4c3668021005a367c749828b00761dea016c01904061de416986cd004215640168207040a096c03f8fdf20fa37ac188815913ca0d044cc402d8ab2342410d875303f200b2115c9f5144500b66c48cc7006600b4237421b8836337a101c0190ef20b4c366802104063a4c145820e8407080c2ac8207040a00ec6d2821385162f4a103c2051d31080e101915b19b1080e2ac820300760a2c5e985f51949080e46d8cc6805b49c45e9884f07320e34016419d99be107477e40d5833a080c06a80191abe3594102c7530409080e06a82031dbd08161038a22840703543bc82d30d9a008476e82031d1d03560ce801901aa081c6a3925f1a9903560ce877905a61b340108019040e081477b845101a9083e14b89d481ab03547748e9302be1742102d25f0409081e3bc8d530ede3f649118fc90d6a19dc7fe82fa840b3bbc74c82039c3a3e4c47b41d7a41647d20cec19d03ad07f63bc85590ea607de2bd8b5c833b1de416986cd0042006406a8d0903ee11bc426884f1096424c4298845033a07e46a28d470e6a13443a984eb0f1e12ac29241f988de21343e98e1c83ef3bdc7778cdf1a9a3a6439a815f006e1e8a0ebcedd1a8604a476f873509a205b4196419d9d263a4447b8d3081bf3bdc6d28cdf0ce238aa010c0df003200840ec8109053638bc1dc93ef05a20cac19381090e46075c7ea819c83af0424391829b1faa4fc4109419d809207da06fc0df033a0a84493419d81be094401082a10c1a0424391874882db00cc66a41058aca05b45a78421020905b60198cbd0bc2337a082c56524e1037e06f80f788864ff206fc02101be04243918fd51d92041206fc2a1003200847ec81091c5e1c8c06f82e7112a3f5410940df82121c8c3a486df0d2503562b285591dd100861838021088602f2060c443087e138426f8d910ca902f6311829b0cb5008605e80210e26006492b8e2e8043006405e8d530542195c2d88a69041e15ec01040bd81820a6c05e82430032035471780d987ea4fba06ac0190cae16c406a90a524cd035605e82431ac2010c06c80190cae3b042d88b4501be07f40848e2f07720b4419e833f0656075c115811b003a035406b837b1432246479e8f4d11d23d2206fc16d1ac1036612180190cae16c438683290656081a060c447054a495205ec29b017a010c00c8a27249a195a05ec29b144e100c32b85a9144e037c00c80bd1f6a0f5407b40bd8032037c6a981f90e26495c06c8ebf017a0674060820483f3195c2d48a270032037c1ed83d515d2101c39082f681bf037c37c86fb168a)) (q (ReplayFast.packedGroup 6 0x40cc1a28709214e152444687510eaa1edc39791b907e21f144bb406b8452000c00b806b1b360d4476e406b8a12366c66a8edd009e3a3c141823922363b94314845d09a201ac2e584631e761a14154875101461f8443288a30926152c2924017800608a476e82210aba396c00b8d9b00b205b60ab82870aa20ea42a884d1050e2ea481b88550c2621140b640179dba005c72d455d89a2309c1a88d9b01f60e4c7108ecf01e23b9404283ef25b10d46268845d01060a1c1a883f78e6e0a1c8dc85931dc9088676e8e8f0506157472d83f704423b3c8ec8ee50c2640da110cedd1cb608846cd84d11752217442a8545108a4e5477290df02e64922110c2211cb50fde76e8e5b0aa23a3c2688ee10b320fda2aecedd09a2157402f80ef23b20d5c6d98ee51b363784245845b0106120c4a392d88abb3b74767854b0aba366c76e80930d023782049c11b02c23144049455d9c4202142ae88550c4103be7478ee10256166497a8881101e03bc6f08161152a052c71045938c520a640ec9377161d0ede3df83b70f690fde3d4903525e9000e1fb80030452473c144840d1da216362a684d1087d15fe04681491c3d0fde11483f71db915762688421a5b6444c77243f79a860a24167c4d10a9610fa0b6d27b1dc901ae0358cd481f736bc6444003859e05b4114844f000635142688d6f109603ec69883f719fe0dfc6a691d90256349450b43f79a8a35bc425884509a2153402f844f08ca49ec6a688430842300207dcd451ade212c268854d089e03ec67f837f1a9a118c31488190306346a07dcd451ade212c2a683f701f63534309857d12ba256c28a43f7974a4c846a688d307ed000e167816d0452113c001855d094a3a42001c289089e15746158003015236742a98c0f162e212c0008f6d21d6388a001c44f1cba40ac6858b17109a000c3fa93191c450b3e167816d045215fc46988d50b1a34c46a28cff193a0a0c11c8515009e1074609911b0c2235241548f3b1a991636114816d059e15c22bfc44f0ae234c46a28c9d050608e42a68d6f109e212c80e884505be0aa42484571889e154c5e08b170066331a167c16d04520b3c46988d50ae2351467f8c9d0a9a13446b78515009e2c6c42586111a9a3db436b82a91e7645722b8c8af0abb35bc18ac84d0fa64702167c16d11f208a40b68449089e0b3c66b8033177d0b3e040844f0a9a134458b800700662c6c1678cde82db05b411483151dba350c74791230fa2020429e91d907ee3b9229ece8f02563b842cc8a1689cf139c1bf44218b7a124c210431582da08a46a18edd051214f472d83150fae151e7c88ba88a7b350c1448c230152366c29e87d1011a0524710453d9a8614b69bc8e208a5709646f0450984c604ac77082331d1d05b61148d431dba05b45c684d10fae3e442a5858c89fb0a1c29e44e79d4e14848bb44e386560b4225bc84d181d12ae11d8599278d12962a98bc08923229497c8f1488f74814397838088f32f0430241dd8e5e077223bc10b030d10fe0af8db90b191096a048c4c84671664119401782fa4a62008c239006e005c008442389a224c2210c45b108a211c29392b527a1100e50784c913290fde30988d522a500468ac917f002222021edc14f1e950e660ac8508803b00a400e435185322432167c46500ca18a443783510da60b3c62a4351a10e21bc44283510ebe0dc21c6cef30b323a4a054c465229e02a44ea42299dbe08a42d2437b82ea4a2a19ac28904763d8a114ceb71dea3b7c1bd8335071a33e4114438d9dbe0e3411482f123b2351c6cf83af1ded0e3676f840d066a3b4c1cc822886f73bd41bd83351dbe08a4178805f23b23dc46d98ef71d26122c1c6838b897628021bdcedf06f60e2a1e8d2f5102a00121c5cedf04523bd476f833507ee0e641c58d9e875f320c11883ae871747641c582571dee351c1d7c2ad05122cec2ca86090b7a4bf444588930fa61f9478843999cde322483c8c33058e0b0c978438b88a60e2c69a8eab1d5e0a241cbc55f055a48821c5c38b055a0e5c81491231676320c3ec85950462224499e8608872f0a0c229822b08de2ec41aac84f06aa212a1c5cd711e8a0d2e2af822a866b3adc77a8e5f1dbe0fdc19a838b06960e5c7d88125132a04440868cb48027004c0df4397850e47641cb8d9f1dee0ab4749825708da207440d9001108e456468f92fc872f3bdc2b6838c871f0ab497e438d85063334426884f1096400480e88911b3e30c43d892d087170d2c76f837b881a3b4c1148357807e22ca1a5ceb71dea3b7c178834b04510d5637b901d11221ec21a5cf711d260a0c15389d486831f64448901d0fa230c46cf87b11ded0cd676f83338afa3464507421f8512184c156845f1676320c7c18ea71e1e45dc1a6866b043e33a402983af06490c7e1028620860f03343f884f085ef0764251419b88d6437c9fb91790152066a151c46300961b4a102c4bb09e107f618885cc81c3038476f81fd040a1de401581058ae204120cfc0e1033e3b7a121cd471d6e2f04749419f81c208140fe819f088615c400c8ef708a2351c75b8bc127fa3a4a102c0e10056067c2218205054644841218e771bf20f4473b814f23ee33cc0858e3d05ee06ac73b817302ea36dc61e8c891e110bde40187e90416176c7514243840a47dc070822988363362102c0e11dbe) (q (ReplayFast.packedGroup 6 0x283c1198465191239bc137844109c246f4511851b07ca2822119ce1f0286377a06fc17f01c61034001817b02ca1114199817f01c608a4001817b0af21034222835106e6037c11984b91af508ce2a9823281bf037c7b685ee86e70a8c8b543518af210346528cd3196e020c15184d9096e337a199cce11b4e3b6c1438cb91d360e9c11c835122363c120bfc00302f6059422280e319aa32e47d884f91c423a3c6f0823902860c4453392c514f905ee114817f06e635e40bd8333095e09a2199c40d1a52350468583cd066639ba1b9c47f02fe08a4071837319c2353c2068f251db61f6423280651242224460088690b7a3c148c093d086e711fc0bf8229000615e424483731a9a346c25cc4d9010a12de2a9895d16351226001847f02fe08a40718d79091204dc258c08d095f1f4c25b44ad9c3e4afc76c44898af212b40618488895b10342bc857103b20124244825500ca00bc73588a48913154c549447f82fe000c114890b1a9e38b41f88da6884340744488f6d043d05fe071822902fe38841b98d4309b23354144906b0fa20204772845b0c262354415441d9c4213646a1828901020a9c1b98ee508b6184c486882a86e70b2c974886e82ff33546a1828920d61f447b68d9b0ce23882071c00301c6170c0bf4303a0f2307a129c289232d04d6960825281c7038c114844f1af204d42a9846f109a21443e9880b04d2346c95b8d2884d34dbc04641359af2038c206817f000608a409a86e30152242c76d41359af2154c227846f10963db442687f50fa610341348a43060633fc68d911d09b2060c15482ad026a3532181c40d04d2023409b80c3060615e416a43038086046c17b8a43149e39ac5a984ad09722d345ac9233090e1c441ef8af284d335046cc83f11c3d05fe0718003045205fc12f844519f2433c9fb813704fa10340f3855b1a16213c428901d10161ffc232821da56e387a0f3c357273505fe001825f19f205ee0cc82671375038e001817b0b8605ec11480031dce038c6cd82691a860a240218e5b00b2054c04687d11ed2076401780b1263238820bdc22900063b9c0718d9b04d2396c02c8e8f050605ec222803f1f62433c7108de1026e00f48b880b30ff61fdc1e68311203a33ac0628107204505ee11480031dce038c6cd8e8f04d20a9c6a18e5b02a60f3489187d9107240742a28283184230948fe837d15de0aa410e88991e3e2a94772817f02f605dc8ac81e7060509a66138cf90af2350c0408289083a03ec1c98ecf01e23b941f7861304d2095c59e8de106e63882134c0fb1d9e0fbc61383931dca0164090804318463b8403c85bf048a09a48088b5727562abc15485191059107667c8d43051215e4153803087ff33e46a18e8f0102388426c883b08421f42071c22907fe027407143ff8452000c67c8d431c420fc652c87d1193105b62ad816c86a3118c2e5862909110cce1548e9c84bf0a9c12f426d88ba136409e826c85ef095c9f2426d8a824a2a132c13d14b5038e0718199137500c658284c9095e12ec51e8aff16ce2bda001c229000600c452242339fca467c66640319dda3b8c2a6844f081a3b5c1198da308ca099473183571086352c600815524e22f0401882f71d2d0996771840d1dae32041198da308ca017c6228eed20ea47bc0c484191df60d5c8c68d4b04b237a2119c40d1dae3bb420c8efb23b23c041568be31c5105b62588ccc802300047c140038452000c008816d066608cc14c825f850e2752119c40d1da230bc2278e91050608cc66b823906a2367423280651cde32244ea89c723de0b0c136825f03122a0c1324351881a3b4488d804f083a3bbc81393d71dd508ce141840d1da200fc607884d109e4004406901d09fa3bac1ab8f7323b2367411886b11ddd0676206832082db06741148011000623540b6419d80220674199421b807e072402c88fd0d92103460f805a839310346cc419d84521344008854d000635bc426884f1096400480e819d0392086c11983510a4639bc46a88d305522c6c66f91451d310d466528d89050608e416f82a91e7e1f0c6d24233881a36642918e1f11aa4b2476c421b84c604ac1199111138d072620684d10a9a23544698b1b0392086c1a2c35723b2369210dced9222636620e4c54d09a223544698b1b068a14520cec011045210341a8916b045235bc42584d1089e0dfc4228f6d033a086c268854d089e18a479d85cb08c60aa434286d70ea201340e4419d9ade212c268844f06fe3db42a68263033a04ac3148d6108c608cc888804f159e2b2448080a315520aa4318868b074e1e6456b43a7883a3bfa119ccc70466336a1a8c4d11ade212c46a8aa9089e0dfc4269001212615341a2835100be47646d98deb0906233a1a8cd6f109610344008e1e868b185430b854d141e35bc42690930256285c3188a2109d61d2c3cc87af0f4e1b6c51189f7143e1bd41d384c5090611fc1ff8995115a046c5eb81ae84433db49fa416d91a6145414c8ff113aa04dc31988e880d7118c96940178e962882008c00304523b740358011050e388404284d118fe0a64772890d08b64b62008c06b002e335476e82291d1e14240088edd1cb61054767806502d9004671080850bbe0a0c2688ee71846309c6108c250a463b94309841508b6004476785970b3611947378c8900ca47bc16181892146) (ReplayFast.packedGroup 6 0x3b8c6cd8c271846388476782870e6e020c22c84d307de46e40608ee50c222fd4164805a81df3b8c6cd8e211d9e020c22c84d307de0fdc07740a381463aca0c0c84306164112051cd43014600840c0813703fe13745b483fc83ff19cc0c0c0a300420604773911709ba2da40b1925b046d06c60d891231d1d060601080a30302445c11b81ff1b350c2e24d849704df172413741ff80323b94142808d0fa21f547b68ceb1f0600040058edd0042006488b82431bc2033418783111d1e0a6c7178a4301b207fa137c5cf206614cc1c142438906378211bc285003237840d8919683030084051811b00820a140408019222e090c76e8d9b1dca30847108c2509a60ab422f808d0fb21f443eb901d1eda3da47c88f8322ee002c007805500a60604846882b06d20db430c81091d1e08dc3e0848109e209bc1854237879208da185c2ad1f060b6c0058379211908de11b82da84b31d9c4834243850a090a051c0a31d65030639b83ef09a620ac42a831e8147350c7738ee30042096401080c101450776020811b27c9028e14481dd028e390c30982ad08be06f40518001171a40f43ec839116ed07761448577011a1f642a2901d11223b9415692051d4e077417043058942210a137c23127c9096688b8d9a8487445c04681b18fa23db477282291d9d062e0af808d0fae3e4481d8903085212ec21f40c19dc6030401081b123b200842bb87a11dba308c29e883f2606062c09ac043026906c688b8d9b05123b3c71081470361030614284e9004219cc04687d9203a15dc23380c10552112485b830a83631d8c2bb8459036202340b987d11246223a0dec2ad050a1f7c3f19001203a48141c882e0818318a40de90508043037c21b8020817b00ec3464021804234e4060802101be006431780bd13d6090c2218d4f174a35346a38b150af21d0c2a9813702c6343468d80b304b205046a0849511fe2d4a12ccb4919fd090e01080df003202f46a68d450486122c5b58a008487351c7e18cff055a2f8c68d40c180421e1405ecd430043037c31780bd13d600840608141096a037c00c862f017a27ac01080c1028221b42068ed30aa62f04119d1db1d19050602c907925e5030606080bd1c7e242c2d240c1804202f406f80191f86122c68482331402322407d925d104e269493881b7097e2652010c0df0c5e02f44f5825900423afc2bc8bdd11c2058c75b84b31c3205046ec402184b202f406f862f13d600640608d09004230d477c8b1502c6188c8ed8de52172497474982430b2a12ec1cc4021817a037c0108258818302f406f82590b4a008600c8d090c5e27ac2a98c0f1782213442587d30042030409b83048043008474d40c18c5e27ac2bc874316d22b540608e1314b2362212cc0bd04de0d4475b8eb51b1a103412c8eb11bb2010408d82f71d0a00ec5738e1886a309bc5ee80bc84df02f406f801904de16947748d090abe476c121426f817a037c00c844f06a20dcc2a9826f1bd609647774373889e154c1b9826f999a2f0442687d323b609ba1b9c11b008210346d28ed91dde0bdc74c91230fa24de47154351981e21343e991c111690c16142808c84df470474840bd817a3aca0ddc595073102f606f80bd037609bc7e1862f12723b9c6138b150af21d0c09b8e2106a2378405982850072309c317893908863a3c93e83111b62142c23e80cd0fda1f5c18243518b5a10e41ca426f9dbe02f476e8fc30a5506ee76f80df017a00640dd84431dce1d0c770841304de3b3a0ddc0bd1dc23b747e1854b1bc2122c0ad8483151e104c5a681bb1d9d02f606f8ee71d6602f41a88d9b05ce3b7c15685790e862b5431789391c422c5409b828517cd0d466cd91db1dbe0d4476e40bd80320dcc7728d9b1dbe110c3a18ee1017a0ab422f8e8f1c420a041d3c23b030646521b9cd9b1dbe006477282ad06df19cc1428be71c410d4674791230a5a1f42192c413064106167b68081055a3e0c8bb8a59069a015402981850a32147c415866f17e21864192836e8667369477b8deb223e38aa167c15f028e388a137ce6f1802391493e4233881a3b4c7688b331bbd01ce1db807284533acc7878d9a836346240464193a542408443140df81be000c75d40df8006037c759817903260d5c0bd4193800608a41198eb31caa154c0bc8d8d02f6020c0be81991c3213645ee91d91d7a23bc58d4179896a3aca052c45d0aa213445d480a510aa184c9ea40a582fa13445d4815710aa217c7b6884527aa202c8998179014a14a430b81b100aa477c1d681928467000c759817b0452000c06f8eb3096a33e404993b917ba3dc48ec8eb50e6e13ac42e85451d0a1f0c75e417f9d72476475e40df80063afc1148eb301be34e472a9273218d05ee20d8cce81bf3acc06f857905d2283a06fcd3902f6037c75a417b9a760a441678ec281bf0a442c640038452000c06f817b1dc608cc731855b079a38a40bb92b7027a200c3fa917102fe37a2119ce2902ca3ec44d281431bd105ee7718e291a96051c6bc84b081c73c048ec8efa81bf037c071817b045208cc2ad8d0b10a2202c20d92b7196d08ce20d8cc082f708a400180e302f6037c72d8cd5079a38840bb813d08ee37840bfc1671516226452e40df800605ec114816502fe037c7d882331c5a37b40a189a4846715e427c8fb102ca1114291840d134a)))) (q (q (ReplayFast.packedGroup 6 0x476c06c916f0422074c12685f116890bd618f851706d61ca41568d311a8a26bc17a884e86d7445c12f8011054b0a94748401191e226bc426884b1c261f4c7b68011237d0c7e88b80d51a9a010c77782d51bd6046c17b8258836303dc00b80210056118436e8017086e06c46a1801720e6008433983cf05cf0a145c241b18042005c01591171b36350c17381b100410b9e173801681ef03dc25a80f71d6508a6142803902b23e6a0d8c2ad0ce60a1418f881d10361f4c7b68011011d03de00b8019004200ac0d8836b222e10346cc822901ee103467c8d41055a114c2068829174d0dae01080170056445c6cd8021002e06c41e78cf905ce3b3c1568f0f0fc6407417082851a850c7e1e78b8305c20a1469941b1804206c400b802b222e10346cc8017003200840d8840d086e3504114840d1da210344d7884d10961f4c7b68f83000246fc70f4229881a3b620d8c01703623edc6a18017004200ac0d8911705ce3b7476782291c421f7c0a481090fa61fd41b486868363005c010802b0032445c18f81b11a850c7e21b801683170a440c540a980760a3c8e2906723d1016e7b88bdc802f008402d8cf90ef22a5c00b405b81523aec054805b063e2f7412b8043081a3dcc758431f80b600840548c111a723a14148803b0ef63634137cbdd028212d2054c05b015209bc185c043081a3b5c72082571ee509be054805b0042352c74b803b0ad62f0434a844f1211097e6c48da50ad611445e04237881a0a9474641ff831a11ba054c05b004235e405481ff173e2e842068d4123b205046a68cff157a4d4a0ffc0a904be3dc4010805b081a03c42b5846f109a1f4c64c8e1e8153016c3c2805b1af2008412f819d03fe10646d08c39015107fe39983cf08a615ac237884d109e1f4c800901d10a6326431f82e30f2617b471341818ab211ba02dc05b1d65028e0ad87311f520dac3eb84292691016e771805b004233e43bc874b2669016e77180a300b6350c14480211b3637846139117059a465c76f8ee50fa20e4c20e40a380b63f0c6cd405b9a8600843998287079e016c0518455011a1f642a2901d107218fc17183a30b2a08c43cf830f1d163a3a051c0210e660f3c08d81631c420fc40a38edf153628c45458575244a2a4c2658a9880b700843bc8016804300840518cf900b608dc2458ef11bda120c5004021814633e401080930aee122c1c58a0e8147016c01080a3030206ee6a78e6d08c21b7488b8da71d7e38fc77891db0abe08ac74d41818376016c051862f13d6008425a818117b906ee01080a300b618bc4f581bb03021e140dd80a300b600840ff826e8303017c23086c30aee0602137c05f08c21b0c2bb862f13d64114202849b092e09bc20c8de705aa1b74775425988323bf20ffc1bb0236010402f802108c21b0c02d80a30c5e27ac822807b080a089424d8497206607fc8c685c90bf609620ffc02100be1184202849b0d86016c051862f13d64114020811b00f608948198497003215dc88b8ecb1c6e475435b87671492483c3df9185089506ee02d840d1a82016c051802103fe06742068ddf19ca0b5431191db1da23a3458f90b908fa06ea0ffc05b0042028c88b8041023607fc20680191db23664206823384660c1615691231f421f441188f6d00f601347c141ff833a016a051c1ff1d7607fc051805b004234e475f8305096a017c23086c30aee30446ec8bdd1086411424d85cf20660e0c3978291232e1f649a68ebc860b12d48ec8bdc85ab120c2af84d6841300e4447815902e61d9406341ff80b600840ff8209190210347768ed71e06017c23084dd241a15d46228419080a101c77d849b092e0b52104c05b0042445c10480210aee016c0ff9117081a0c146a28d4117422e9467f84dd00be118490684191a9247642038d4d241e173c1568b191ed61324520430580b61034010857703fe028c88b830b09ba0c7c02f8461241a0db46b98bc304a61f642a284191b42210c8ec840709360c146d2436d89ba1184906805f0d8615dc1b6884323b20ebc203849b092e311c16ac5cf0b920b521b6c36d06a2094c3ec87d1083240744488f6d1dfa30dc61d821e86db114c144883f02e60d4401c825302b22f4c7b787d5099212ec00587ea86a310646f3431f8512445c6ef8c1b1b32307c01c8bd30642132425d83af1db2119c3b19303065e18a41168f6b148d0c2e2068de31da230b46148d9d04a61f643e88419203a22447b68eeb043e476477743058b9e11ea16ad033070203fc84041ff8146016c01081ff1e0613a4621848b0aee0b520ffc0a300b6008488b81ff1a9e0a246f68da700722f5216ac55f1699028e16a80210146016c75f84b500be11843618c111d6a13749068419060a3ae216ac0a31d76028c02d89bd1a720a4404687d71f22157c3108e18846f10346da8eda8413353c2068edb1b4e38fc1d791d91e09028e1048f030412353c104828700b6008488b811b00820b543e9884d1cda369c229846f1c7e028c17b82a6841300842bb811b080507fe010857700b6157c50740a3899228f202dceb3014610dc02d40ef880a3b2c4b0405b9dce00840518cf91dba024c2bb803f01de26c402f84610d8607fc7b9805b208a1d9c1ec85fb0f7907fe1218cf909163b8c7708287140a436c1048af716a2166421740ef812600fc88b8a0701de) (ReplayFast.packedGroup 6 0x51c7094071881a35046cc8ed91d1a306460e9123055a01c414093c50fb23b5480e869d05c20f3c76d404b83ba012c2fc81b08317322c28f8bed1b9a19bc4178dfb10f633a2051c011002e33e47478c21184a350c6cd80211dca01c414080a30d3a3b9c0c5925b055a0f3c114804b1bc1062e6cd8ee5055a2f1c76740a39b360ab422f8ee104761c648ca8e2100ae370c92d8ece80e3032c01591228097017c020811b02c622840ee910d0bf239ac2044021802233e400b8021081a012c8ec86971a82366411b8eda8097004467c80210f0a008467e8019002233e4153801703ca18142298011002e03dc0258019019633e4891822b0fb21f542a2901d102633ac27e855309761324779820906a2046c0b18b5f145500860088cf90032005c0f280cb1d1e350c01d8b8d0fb2151480e881300423b3c8ec84fd1dc100866a1803b0032032c5c687d11eda1f6441c901d0a8a366c73d82a9126a1a5c773801920a21ccc1e783690c7e0e741714011802200fc871801700e2016404e80110042407c3528357043501c6008803f21c600440c6805f007e005c08a80a323b23dc47b980770d4e092c2fc8119208a102421684610dfe0d2473590cf012e40cc35c86c700e22e1c3a682711299028e008818d002e1a9401f818b1fe20584051418d802200fc8718021002e00440eb81c9012607d4049818d08a6020c2068e8d1da2032c70f84d30b0e0c441418ed1271e230c4e58fd725b21a5c76c41f584ae40fc855934b24a5075e01081d703b7103476841d7802200fc871801700221a9404980a300420044049818d002e032c2068ed503ae3a320c6c40d1bbd00460108017022a00440c68d45081a3b4407d8e6f02823a4415490431dd5063600891170042005c08a81db01f639bc0a08c89055207d400c8d09031a1e1412190430b3d07d6232805908921a9433c867508160f944c641db8022445c0108fc3239e10347698ddf089e2cca0c6cc89031201642328115028239bc83c91170082046c59e8223278206347de840a831b188c1f685d70d8a1b2c220864d24ed00460108017002235146ce818d03b61064775869d23b60a9477841db9dde30a46168021081a3b4400b80cb0056320c129823103ba378a0c6c021002210342d58ed0802300842068017002233fc6a0845303b6353415681f503fe1a746a785651ef22134427818d212622446a38461208a16f42fc866b03ba10a4686815d1ead07fe01080110f0907d66a682ad08a610346a08d4b03ea351c23090450abe16f41b2846e83eb114c6b784d106fe212a0edc021002206ee20688311a81004601081db002236940dd824d08a210346cc80170082046c67e869d05ee369c1038d888377369400b80cb01ab184c81d401183b6008400b82f501aa07d48ed80170042076c17a80d503ea1a740088e9b0376406c11541f583fe08cc18f82ad066a017c23086c3022a188c717829b1486036487a864503e90cd616a8de517c6371218fc2d51bd508ce1218259278a0b546ea40d585ea076c01080170082046c18f869d04660bdc0088f05060a3a6a008c01101a908ce20682331db10c7e08d80410042005c08a831f00be0b3c12c8285065b4094707431f823601042068ed9183e0c147468e2f0536076406c83f525463fca17ac02108a6076c00b80cb0d4a0a2417a831f00720e5c6f5431f85122f5217ac04102360bd40ee82f7046217e46418e990456153482284611ded0bd6144840d1db2306460e802b0afd076e010840d03b621046cc424d85aa35ca0edc0170032032c010840d08a6076c8ec86971db615943988f7911e6387a121c2d51bcd07fe20682d51bbd076e00b80190196008414484191c4e157c269843e83a715640ff4021804200fc8718021002e3b740ed80931bc2122c1218edd1dc60a1c39b824d1d1e095c0e9424d82ba1cdc01e8311049a2ff49ca84291dca13c434b885d1dce20e42b4424d910233ac2c480cc83b7005c3528ee11dba3b8c01080931bc2075c74780a39416432c16480a283af0a1c188823b0b320f420e9d03f14160a642d78c7515f5028e05188368317017c3c540a38d6a1b142d983608043005c010877901ee3b746a1818b222e3f0c76f8de10146476c29d8e8e81473f0c6f08ee30512028a0c5cd43002e00843bc80f71b36062c00c8ee5055a476c196418b9a863b740c58ee28147090c05141b188c241120a4c1d7223903de35580190d51008600b8ee71dba008434e86971dc63b94309903b1a8500ae3ec84210fa100866a18edd1dc2008401580fb07d500ae88b8edf1d1e0a042c28fc31bc100867708d43184e005c6cd802100323b941568413278a3b3c74781d91c5e042414d86231486010c06c82150b6216a432281db088211841b78ede80433b846a1801708921a9477180210512198476e8c2518423b9c0af87372076023421486150c2e1f5c21f8f9103b2152c2788edf048612f425f84810ec6239c08d88ad0eae294c63c8a5480433b8c6a18e8f2332410c19a861105520754973401781ee005c010802b08c21b7400b8437002e008401591170032074c0d88d39036200843bc8017049a20d400c8ebd1d6a3a14228803b24e2052470c424d9d6606c607b8017004200ac23086dd002e10dc01081b101ee005c015911700320bd40e9c0430ef238bc08481d90536)) (q (ReplayFast.packedGroup 6 0x4caa101d06b0216080a10dc6a30ae60f741c1420987c21a8c3b087ba828305040bd4207814e0c02100c2a92595079647a8a0e814b055c0f280a483ff1cdc1468d6283f71eac3a541f58c464dca0f2c73111d1075e2a6844f0fa221142484185889e153492841418282106c0c2924719b906160a081850836079465b84510c26052c39b81d7198e1f0c4418f9110ed07966298cc1194a2fa465b41d7852a4f342ed81d9141610cc1b492771eaa1ad443e90fd06c106f60bc8d82830b0504629841b19be006466e8185196e134c39b814b052a1c6c9f99017198e0da40b0828d19620c447a188330741061600c8cdd194a114c660871b198e05e6146883c828323e40a0841b198e0a2c0bc8cdf08a2061491f8cc0830b00ec0bc8cdf1a0633740af82bb0fa621340c289af19c20a5c14581bd19b215dc2af89d2837b057c15d88c10fa105e60af82bb0fae3e4401d828b0032337439b85d919b205e46528201084e33820c6c297221d06162068e1119a505e620682c119a505060a088f90836012438d8cdf01aa337420c936b19b5050647c8179083632c48f180390fa621344d78ce11eee1a8c681814119b905e620d892482830944307835917dd04d63a9888c82430fa464340fb80b22124212807481974e541568887104611b2061c7790d2e037a051c23b0b324ab2038c4610ca1007681d8429087d005e015825280230044759801d002e0454137404b80864b0403a401d8096439c0088017003a012c34e8ebf1d6636342298d390ad611bc42687d31c3a476c742404b80223acc75d801d00e2476475e804b19f23dc40498eb51d0a37649dc87370abe1f0c0ae84f28097004475d801d00e2476475e86131d66363400b8d39052240ec75a804b1bb200e40ac919717a61f5426484bb19d6031c48780b114863a12025c04102360bdc0254071802205e2010c143030602cc8fa87fd228d00760088bdd1d6500460388021264601c40088cf9003a008407d8a90803b01c4010932300e2445c01080fb01461034769830300b2010c0ec802f003a407c0908011002e045407b80790d4a15e41228109202231ac28e40a380e200849918071222e3b7c613802101f6016402181d9005e007480f81210022005c08a80f700f21a942bc8245053604248088c6b050a2a82038c01119f2028c206802100e2030c7b88d408187005c01080710146103406180cb1ee23662065d1db01963dc4144840d1832307476c82ad005603f604681bd1e21030e051840d00e247646cc8453002e1a5c76d802123b6032c144856b08de21343e982550119028e038801119f2008400b8d9b01463b946128c211a86476c065828900562e340468001037a3e0a051c01119f2350c6cd807123b23b3c00b8019019618a422c82890d2e3b9c01083cf15620aa41588e2118d60fc464c8edf0fa215d40fd40718022005c010804300e2005c00880210146067400880170042010c03880c3002e004401080a39486017c08a8f1301fa028c9818e6a8147017c23186c3026901c60ec811501ee1a942bc84430c460a6c717874306ea44b41fa82d10b6216a4862833f0656323428891048043004400b81150042016488b901f11fa01c483c8e6f0282119416180f70d4a19048518f6b0af21d0c27083df031901c6038801119f20b92038c02111fa016480f91170022005c08a80710146103418181851cde05042328c89058603dc32081891ed640442bc874309c240cc0c6c7770f720d8c03e41858042028c2068059203e445c6848e8d094a3b4a051c071004223f402c901f222e004400b81151d1e309c0c28e6f0282119464482c301ee3b843208189202215e43a1823b09c243c481987771f7e1ee46f080a306c60c4455d8ac106f22ae20c2c02100b2407c77280711d9e030c88b8edf002e1a7477387531f86378422d8e8f02b2155424a8e2109b2149443187d30179030e49a8ece81470c8c90c831d06a61ad45de40718042016480f9117002233e400b81150d4a032c0a08fc310da4e640388b17081a154c76940718022005c06591171dbe0ffc7674021802233e400b8021014601c406181851a6233fc6a6818d24b61a746a381ef1a9d0636010801119f206146a68cff055a028c5cf801700e2030c35380cb03ca1de41aa8cf910c211bc0f282a7181e131c6a384dd08c2483482285f7241e2b720c2c0210146004400b8cf900e2063492d8d0901861a742ef840d180a012c9cc808b0fa62134237818b030a097c6d3418599f24e6404587d10fb2224480e818483630c440ac80c4830b3db47c182ad001e0b841e78ef9189606120c6c017002233e401080a300e2030c3538cf903ca032c153818d1b12369401d912308a22c5c3ea8ceb009612ec264890f1ae506363bc805f19f20454025939901162f4c0c684dd08c248343618843208a126c2fb85f90b9e0d0c8198f6b06ce0c8c3788a38831b1f447b687d911221514229818b06fe4b4475391770a420d020c5c5531ded030e00b801119f20084051807100be1a9492d8d09180a030c6988cff1a9a346c6a48d47055a0e9a061cd0923e2030c6c484a51b3d030e684840d19f20964156939308de06349cc80c301161f643e8901d102622447b682e1069a45dc1d286051eda3e0c0298055001a45dc70782ad278a30dc0c58ef2831b010408d8305065a) (q (ReplayFast.packedGroup 6 0x154c20d80fd19b2337c22880690c2604d46668b171096001c160418988ca42740c483e5093e11cc8eb4185883603f466c855b00ca119466f840509261144685884b108a4a8465b40fd8836337c228801d026a01a423081850a92080465282ad06820b941958c9d051203f2195c41b026a01a42228165182a1cbc195827d0506026c0238cc68657106c652813516f60d6403442e588360b940c24201830a106c59782e4830b118420d8cdf003a2dec5bf8069026a0614652834b055a213c425901d11223db410f8ea7071e3e0c8bb8c9d0ea216f402681730816422c848819f19c215d46638cc1050649620c2c41b19be11440348135199a21344279001203a22440c28c9d1cde0a245e092050552456436c832a830b04d4034801d165e0a1c20d8cdf00d23334428880b109a400409a92d10e5e33042228cdf26a622746708cb102f7059c8c7401d8836335c2af841b19ae01a409a817b194a0d840c28c9d051200720c2c069026a0a1c034813508a611bc426841b109e40740c28cdf08c6214c406900105a618bc1c28cc709fa336c2e580c304010d8620d8cd702f632940348135050e114c0c28360870b01a409a80470532432c0ec82a905be08c410a859525e90d86230841b19be18a4034813508de213c429901d109a400420c8cdb0b960c7c100c20119c1061620d8b7b00d20d8409a417b8836335c0bd8f1700d2106c66f861319b2113c6448e6f02e60aa44528493030a219c4489315180105ee20d8cd7165e106c0348135198205ec652838188a64b3a0bdc13508363304034817b19b2113c967417b88360e0466f80651e26106c232841919b6172c0bd4381826a106c660806906eb11449674341826a0ab403487d10fa63db41bf9177099e0d02195c135081a01a414482df25fa178c1d54315981e08d6427884b112208ce7b684e683df4d4c1aa41e583ca037a0c0c2870301067e023829903b2067a0a2c2390289067e1c0802e83034b3c0ab83a882f718a4165852f1109051611a838519c5050631782d31da6030c5d78eda814f1144053818080d31034347841b00d23372076c58f088101a60a0841b00d203b47db8ca524b6336409a8cc7028a336c11d82d304c6188c14e8f6706ea32c46638135221614da0a2c1350032337c1568623053a0fec6708559029232da076c0690282106c4f5925b003204d41698ca519b2188c0a28cc7053607640848e2f225a0ee4168832b01da16b48ae40ed83b20a6c31184430cba1d140764145826a006466f8c9d02da3304156828103de410c0cf8ce119b632c434e823280d3050400c89eb083601a40a28135194a337c66b8cd9055a2f8c65b414599ae3ddc65284531702118414e817b0e4e1a7465b8cb119c205146f78f7880d3050420d831500d204d400c8ca5193a337c66b8cd9055a35bc142939280d3118400c813505a601a218ac14108360c521a5c46f199a114c6554315826a329464e8cd70696331a0a0c41b19ba0c8c20d8cdd08ca32741c383150282335a18ac1350032337c2af831519990e1e09a801919be114464e8cc71782157c66b925b0707154c66c4381a24244e21b9c4e322090dbe13f8e5080d30a6c0848e2f00d20ee4907840686db02c4954436b879e462a1b3c463088a1b4c0ec829907ad0c7e233831e84031ccc1e7863b05c21e44308820086cb11143694361850e1cdc1accabd25a101a6311802500d209e4895922c869b38bc1a6830486a7111c46f43518c46187a1a6c5ad1c8a30021a4c4cf250d0d1e14d81091c5e43cc4a48b8f07722a0a196c4dd08ce0cec2b985a1107e1a6c3b1849b092e065c3a0832c868305cc1c343358c46110c26e8163249644bc5e484850e7a244a197c5050e810cb61da87ba864711943768c88863f1d8c34b8684863b113c75b4305809238bc4a483170dd10946222816517924f642ba84dd08ce41843968251065d0c06221824482f7111c272878d0bd21c1a09ac13502f5094622286590c4a118c0b293d90aea2f241a3872d092e16820a0c1d905360f5c3204135826a314c20d814119ae04d412891c919820c0466c8d0b109a1fd414a912111790c062068cd308c622fa160d285196d094620d8ca50282335c09a8cdf1a3a33042b68ccd10a2202c6608295224232c41608cb6826b106c09a8243881a334a09ac13522b908269f3800117a504d620d86cd0282335c9178134833f447c65b4135a2ba04d40cf8cdc826b337c104846500ca31dc3098cc104862cbc6708cb719b213642ac81348413067c64e8209194a33741488cb10072465c5e987d519d60942138c4c9121d094601c8271196d082664e8209033f1a7c92d82970c46067c1fd8ce084672e040b18b1504663382104cca519ba08246638251009236fc2ca829123060bd60a38cb68413184c01d828f238a2f4c81e87d90e5e15148ac85951ce20824172c56d198108262a48b81263a121c24286d10aa61dec66c820919c10b0e309856d199a2c0442688512002202c31b42c182ea4ea2158c291232d0a96059803d0622050c3ad87f719d61042138c159016612ec901426f8ada2f4a12fcfed019109560ba913f22c9093601b80351ba9092e1468b0083f31a7c0fc42458e861a840fa42438af20f843518065165e36ac9448709214d08de6df924f218908ce92d819e84471a7c2bc8b1507c2) (ReplayFast.packedGroup 6 0x39920bcc093081a007416980111cbe05e476941bb860607943bf86a4814b06dc2d28419186e30ec6d080a51dd506de00e811985a6046207dc0fb0d4a037c51489f6833f203425540938b4a303c0498c0f10a2202c427901d0aa64adc5f08e130476389a049c84f203a21344069001003a0b4c0088e6109fa3942009c079033a1e145ee8013003a024c0f4857d003a34640808181025628343579207071a11bc42690931751024e009819f08323bac39b8eeb003a024c6f3848303fd060622784531b3d034e2af85531dd1004e00e8cf901a63954174801302f304141b386a480270c74237884d101a1fa48008eb9003a33e472a812b1d0a166414691591d7a004c8898dd90966066470c816704c9034e9d0801c814f159c0c0407980f205e4069801d0022069c0dd80a708d206dc0e1840d060647e4206801d1a8247641ba8d4c838700740f38d28836f06ec053801d1a72068e1ab84b4814f0074008855f0386029c0db81a307020dd41a241b7803a4e6c6c1805f08c2476422984071cca11bc2de81b6814f00745cf8cff239e114c8ec828708de029c6a641c3803a004472a8d8d17d238620ddc01d0022351475a9049081a3b4402f846123b20d5c2038eef1b3a16f466681b7a4ca0e3a0d1c1bb259d01e600e8079008610340d188b30641068e069817903462f7445a8419070236820d1c01d023300441d8407982f21e1400e803f081a0c8402f846100f2101c1128f7a8027043400940ef8492118402f86c305a61aec08c8f6b0e2e03ba08cc46100be1b0c16986bb217a074429f83d50936339a03ac43118ca0b4c35d80750232070c0e081b705e626dc29f9139091905ee230805f0d8600fc16986bb034505e60bd8179042f00740f4d05d053e0dda0bcc17b03d2092c00e803f114e103474682172736007408081bb02f1085e2af825f0c42085c00e88d91b89097e00e803f114e096c42e8545081a3a345b787c31db1092e00e817b007e07a445380d303b507a60bd80d3116a07a400e8101083236847308e9508a605e20f4c8b5003a040420c8da108a6157c719801d2002092c46c81e88497424c2af8217890628720ffc15d1d2a389c01e81ef8622134c059830683d3379c0ff8dd48377113484241a38236058485e830c82f705ec20680d31a821e140d1801d081a35048ec8d4d1a8a157c666884d20021f0c69841a3842e1c6c6a6419f803a4d1c2c5417b81a600740bd81bb1a9905ee8e7801d1a8a10646a4825b268e077403f8d311a1a2dac08387c302ba0c4412f413584023d02069c4dd01a6119c1b280d303760072069c1a30582092c0698445003a13747328ebd081a3b6423085d5088236942b6861108a611bc42688512002202c143889d0c7637ac397873302ce463c782407185324484230805f088a13740ec807111da067c62e840b0e42175c1398337106d034e09a801d01a6118402f819f1085034e20680d303dd04d6222801d026a11841ab8843208a16f4161828703d20b1c1e6856d199a2134428900110164b449a992a50e5e369c0bd8d72858f1144156838f1126224441187e5109e0b845ce917683d30a1c22884451ca22fcc6c182ad07e62af41c7935325a2222c4498e6706aa1cbc3f488230fca463c23782df1f0604dc0b384bb099207a400580c71b9d0b0e230861308a2111426e8e851caa0a342b68ccd109a213c800889126a64b443338ebf0e5e1d442b9807121220b641b88c0312a104d6206813503df103460c8eb1273600742ea856d1b32333455e81ee84970b040d1801d0496010c8e7878505ee041c8268d291a9a34e4666885110161e7468d424ba39e092c6a6845108c2007482285bd1086126c02f86c3034e41346948d3908de213c428889110160e3c44e8cff00d23432125c24b1a990b0600e93a10582353210dc72f04350b060d182c1058e085e00e824f008634a47648293218a16541618d0d042e162a163cd4d0582068c00e805f08c21b0c0d3904d1a62092c666828d10862134822849b2002173c96893530e5e086c6a7424ba09a34c49db824a858300749d091ce85470c4c6c441a3858200740d191d905450b0600e80110346017c23086c305a61aec2ba8cf9222e137443082c104b63df482285bd0b9e4ce41ea8191241a42443a8916f07820bcc13e827b0c2235346a792b126a50b0600e82a399f21e12121c07f0403093c0218ec905264d2c86241a3803a33e48e7419582aa0f3467791c0831318e422988870a8a1f6c42791e7011a068c23741858e8615e42854105803a004408241838166050c6204135851a0a1c743410581be1de408240fd827e13b49508177094d029e300835480d34634026c195058e3c5200ec41b0486106c02683830836029c00e86290cb201342b58ce120824572026c41b00d204d407e8ca508a6013464e828908de21343e982f5011901ae8ab846e809b106c053801d088a06240c28cd9009a15641518ce0809b106c0c28cd90312007422280fd194a114c09a82d3014e118c237884b0c520a8c3698f6d19c2133c65b90eb030601345e58819092601ac07b4189883600746608fb11962061466c8d0b109a1fd445d4185803a111459080a681fb3c5c053c41b00d204d466f845101fa336405383151949029e2328065083603f466c8cdf003a029c6708405030a33042bc8189193a))))) (q (q (q (ReplayFast.packedGroup 6 0x10ea07fc0b70012003c0098057014e119403580fb851240543e9884d1a1640543eb88070fb240740a6801d00b215b416a923d083224cc0b98e3f04b23bac41f8ef2816f0024009800f00ae01ac2288013001215b423c40a78012004c007805700d61034746856d01e22f0203cc56d003a0164206814d021a0b547e6893303b605cc41f8eda80d7007402c82d3002239449cd83b117ee2fcc891846523b21f643e987db080e10147328545112221342de849308a2184c90291a125fa199c666933f181e1b6438a859705561d6425d88ad035e382c26d80b708e1015e206801d1b32015c7b88cfc80af007416980111b0610346cc8d89262601aa009c01d00ae00240098101002239542b6807923b2022c75e4079857e0072009c01d00ae004c0078d8d08324d1c6d04057801e103402b4013801e007440b8009002610348e287d3109a015c03581010ada333420c817e80d7007467e856d23b233346d24057803a10d46cc40138012003c00e88170076004c02d8057003a004408091d91b4a096c0ee8d730b0e0a8c68182cd056236746d387d50af21a8c6758d7b03062caa02dc01d1caa04046c14057801e0074008810119f9004e007801d2736015c008400f8012003c009805b0ada0024229806a80b70074169801100b63dc41d8405b803a0b4c0088453273615b400e82d3002201ac9cd4055855a45dc0d282e08027007400782d300220024009803b1ca215b407d860480270074169801108a62e3458b87d90fa215b480e88911eda4e6c1d88bf717e6087c8ec8e64801f015400e801300b6003a02ac01d0026003c9a3801d0026093c021800f00be0a4c7649191046d004e00e80130022002472a8e850522029a009c00f00120154009807901fe040c8e287d3109a1f5c403801d23b2096c2b68ccd1dee05f42b6801d23b2054c1ed81ad1bd6041c02093e482073a4c2ad820881ff04148e287d3109a1f642a2803b0ef600748ec825b013a03fc6668e6503ba0cca07fc01d23b2096c2a4855301a6062c77c8e5f25a21a8c1f080ff03ba01fc8a88102820b007412d8e931ca2077492e8688814f00ec1374079801201540098079007610643448ef280f33a4c1f88e1280ab00240098055014e01e207dc40d08a6000401d80a5199a40e470940a78ada1034137803b014a022e80190c680f3015400980090ada181401d8bd280ab004c007801d0d76002402a801d00be118420385cf1086126c8ec86c300f23944732803b0ef6184c06a8e67207a2f4c10d904880f3007402f8461080e173c12d86c3010e077499c93b524ba161c1ea8191056a022c3ec854517a615240e7816f21220ef413d86110c761cbc4a640558026003c00e805f076200746d9800924ba1dec04587d50fa633ac42684191d2a379c77f84271dfa333425d827080270a44004400f896a007400786bb00260024206801d049e1c6c1498ec91db21654309807900aa4e6a03cc595081a238c76d856b05222c02009c00900264e6c00e8ec90b2a1c6c2068ed90c26015614881888027007476482930086093c86286ef046e18ac13a82b50d7e3a7a007c40d1d62003c004840d1d1a47143e9884d0ee1003e00e819d0d760024007939b081a114c74691c50fa621346f98edb084e4e0476c400f881a00747468c1f00760a3c3bd8edb05664d5a004c013001e002400e8257207e16bc8558ff10fba494a007c07900aa002400781050226007400880fb081a06042068179089e0074008819b06ae029c0ed419b837a367207dc0fb0039044e0078055001236340d1801c820b01e40048055001e0414089840d003a05e4685884d10a21fd4405819b06ae3ec470f91711bbd066e2ad92b71af5060600e8d8906ae3a320bcc01d1b3e0d5c7694113801201540078105022611146c691c31d79044e004805500f23adc18e8613003a36341ab8fb11d62376484d8e18820b007400880fba7360d5c6c140a5803a3a348ec8e98801f004c02a80a5003a03ec8ec8453020a156c9f3846f001e214440581131d7a4adc71541139096114c3098235250a3862082c453003a004472a83151cc903ee229801d00224e6c2ad846f081a2144758880b0439029603c80550026114c04e801d00223adc72f840f079a103476991d91dee0ab41338f3280ab004c0048055003a00fc45380578202072202ac009042e0024009807900aa103400e803f114e096c5b78ed880ab0074080803f114e0d3c3308055014a4e6c9f3855b001e015c23784ad1095029600e803f114e33e42068ed10aa6097c3108e1e80ab007401f88a705e1014e7ef82428013004c03c801d1a8e113c0528d290ab6002469c8d0b081a213c4258d41112221148ec8d4d046633fc45284932542346a004c0a51a52156c00e810119fe473c041817d23b2353466693e71096003c02980550012090426a80fb268e34c207dc01d0202473c8ec8d4d19fe33344258f6d1c9e0abc428880b173e2e8c1468b010b36165c0d787c10796044c0d940a5803a00442068d41268e34c400e8011020233fc12d81dd012734341528d1a802701e400e801305a600440d38785081a024c68c81bb014a024e049801d007e0b4c00881a7088a04140cd93f701f6433a082c09305a606040bc81d1020a1a94222829903b2432c314867e83a3007416980112736360c607823506ce) (ReplayFast.packedGroup 6 0x449c3838351026e0d2203dc031001e007400491f70022360c05b800f081a01ec6cc403180120064018825880bb007408080111d26342c42691f10fa609a2018c03100ba022c05380931099029e9c0808a81271f4c14293a28117007408c803080f309e484a802e80bb007400490e70f0900c60188bdc809b076406d90c4806300740808cfd001f00c400780090536013400e800f00860274004862f13d6006471781d901b20fd410882d1067a0cfc02e80db00950136018804c80ab06842b39048809b00740078043013a002400c8e2f03b203641fa837280630074007800923b600c40268419001e114c00481091c5e0da41548c3f1c4d00c6004800f003a476c018404d803a003c00491db0762002400e8011001e476c706819c805b1a848d1400f809a00b4007800900323bbc5f48e2a809b003c026802d00f2015400480191dee062c0be826d1c5501e6016800924b6103400480191db1015600480191d7900b603c808b009a003c229802d007601544828eb4805b00b403cc01d0012439c045807880ab08ac89182810fb21f4480e8f6d00a9022e0078093011615b401d804d23e22f4a049c04d001e02740458093014e01ec05480b78ada00240d08623053a0fec1338199095102a669c816d1a8d029e05384191d723bcc156889f27e9029e03d8093881a114c75882ad079a09fc79981751c3d022e026800f081a00247468e8502da496c749404d809a00b4007856d012500b600784530ada11bc0078453005a05d4709404d801200748fb80310d3e473c03c804d1a9e496c0704079801e35145f48d1a806300740458008801f00c49cd800f0012394403c8e550456412c2a9925b1cbd01e603c8e5d0076157c1094079801200ec9cd8443048a496c7338e5f0ab2084a018c00f006201e400e801100121a7c22980a700763f7c2458ad3140212ec93840a7803a004412d840d1d223a3416a81dd1ba901e6004801d00221a7c12d89c700f23f7c2c389e703c6083a03cc00908860074008869f081a3a34453801f0c460a5c9bb81f4809b0c040044031801e00c402680d3014e00ec03c40a788a60b3c93840799d223a4c6b7884b26f2384a026c605009a01e4049c03b042501e620c8954809b0024221801d048a0042018c00f00f200c4302803b08a6024c2af804c812700ec778856b042500c600e801100121a841f08577265600c203cc00924b60672018c009003a004414b862f13d641b2007c0a700f2024c05480b70afa4e6c1d88453001200647328e5f1caa0ab40078e670d3a0dbc14e8030816f02a403c8093014e397c00480191cca3954156801d007e0a748939121026e382c52f8dce815301e40498d28814f01e4049801d001247dc6944093803a029c00480111fbe47dc69880931a8d01e600e807900be118436180b71086125c07180a9001218bc4f58019003a39946948e5d007e111c14e91270e0e07cc09b84cf0bc2399a071c461003a017c20385cf0d86002431789eb0022096c34f933907aa0ad417d40b7814e0ec2054c07b00f1029e00e80090022022e8fb878480f7496c0044079a7360074008800923ee473a009c7350241003e0e9801c8013002400e800f06163a5a007c009002600740078d4b081a3b5c16980111cc6448c3e9884d0ada106466680e2802700740048ebb0026103476b8419268e3bea009c0091d2e00240078d4b0076004c731856d003a01b43fc845300d3054c938405788c2101c39d84048027002475d801d081a3b5c02f8e010012004c776855f003a01b43fc8009001e352c74b803b08a601360af92708027002474b80131dea00240078d4b003a01b43fc8e1d0fa2296471440138012007475d8c4510d637a42ba800f1a963a5c01d8d9306221f5467580130b0e2792009c009003a31144358de9030638a2007c009003a103476b800f06ae368a007c009003a003c16980111cc615b4229846f10a2202c004801d001e0b4c0088e630ada0dec714400f803a00fc0048ebb081a3b5c4538e408013007400982d30022069c004840d001e015c18180690086029c054808b00f211948ec82f7108603e403d8deb231a431c3e9884d1a16013477b407b8ada40543eb8807113901e6045801d04ae029c021840d060601641698011034e3b6412380791bbe431c3e9884d1a163b4c7ad807b0d5a44ea03cc46b081a0a2401c901502821f643eb901d100e01e2054c0090026003c02b80690152007402c840d0606029c0ce80b705a600440d380fb0fa62134685841904b2379c77988a507661ab47ad92e281f70024009800f00ae01a486380a6816f029c0ce846501f502a60048013001e015c034808b814e022c2b680a7803a010c206830305a600440d3939b08ca06dc17b8843180203e40ec8a43094601348c6913880d71d04410850a80d30024009840d001e015c181801d05a600440d3806b014e119405491d9108602dc05291230ada1f5c5e088071a12126c46580691bd502de004800f0026015c035856d016d03fe24d8068816f00240098451199a2f0442687d323f6384a054c0a70012004c007805700d602dc07f800900261034181801d00b20b4c00881a7051215b420c8e951bce3bf48918bc1015201043ec844f0e5e40747798f5b114a30041d9849b0686047c03d823106c60d6c7d082e305520f4c78a8eff0a62)) (q (ReplayFast.packedGroup 6 0x73408e8ae8843f058c34f8223043e08ce070818a84573f7c02e422580da034210fc179052e0cd210ec1ff0311085e03482170011086e008805c842f0344109cdb300be01f649b83208013002403e80d30302017408781f3036507de08781f2801301f4004818102ca034c92e81f708861a7c14b90f922160a2c18889ca83ef01740ca8ab70faa33ac0fb820f816603fa0fbc159062206c426180cc80fb071c0c0800900fa1a7c7be8297064d01f6069800902ca096c03e810701fe065405982b1224a06c2004c1f70012083c108ce951bce336c08781f31d71083e00481f702ca083c20f8cad278a32ba107c16503ee00240ed8209883e029c06d82ad05020b7c40e87d31b25081e20f814883ff2d8c0ca41b1807606c20fbc009038f00440344021832203fc0c98495038d00260698165001207dc0c4844301fe0604177824524b6062c010819083ef06240c086bd032907d61e6827f05b5079e0f1803101b2079a0f9c037009e08e43e341e58222079489b41e788be3ec40b6818100ba03fc89b813903cb12ec12a416d822204340a440d9a74200fc06c807081fb20e46954071832a06cc893816701fe0604086807081b34e8422f81b3081e0ab41e68f33017305d407f404d82fa03f2000c001009a060a038c3cd02ea04f406c404d81a2062422285db03660f341568661064a02e4894813702ce01340868dc5013e155c038816c809b04dc1e684450bb6198402680d98fe645da05cc4450bb606cc19283cd055a117c3308195050e3ccc026c17d00e20642000c18301a200fc871804d0312034c0d980010329016e0be93f5227a3d2a026d3a101a1000611d8283009a000438c404d84760ab4141805a8097017c0218a43021238bc14d80b907720364026804a83c700740b2c16500d1077611c8e5082cb00c40b2829d09f1059667c8a450306003c0b284451a3a06cc29a8cb901a500862aa80208013002422a41db801208f20ebc0091255074e004928083a3002450341cf80124a520e4c0092521070e0048dc2837b002463841bb801234b20dbc0091e6906ce0048eb2835f002476141a780123cb20d2c0091e61068e0048f28833f002479c419d801230820cdc009184906560048ee283270024767419180123b7a0c5c0091dcd06260048ee0830700246cd4181801237820bfc009184505e60048c2682db00246fc4149801232ca0a0c0091a1d04a60048dd2824300246ed411980123b92089c0091e5d04160048e568207002473e40ff8012388207ec0091c7903ee0048f0a81f3002467840e38012331206dc00919a1034e0048e8e816f002474440a78012332a052c0091d41024e0048dd681170024604407b8aaa0522034c0091cb501760048cd480b71c6416f800d033e207202ac009002223aa018c0091a8500760048edc801f002467c8cd480130074018800900320154007805b081a3b6402e8c01011637ac02088a500f6128c080801100d215f477b805911423bbc75e81f70ada18bc4f591db014a0a04891842303ae130c5a1826b022e28ea03dc05d0012006402a840d1db2022c03d8dea8117002400c8055001e016c00e805d00d23bbc0808ebd0ada04340ca407b83ee029a034c05d0012006402a800f081a3b64452849300b615b40348d091dee38ac09d819280d30024375805c80b7016c00e82d3002201540948008801f103402a8031001e002400c801d1a9a0d1476c405d80aa002400c800f1b49016e02a800f0012006400e8da502023af202ac069003a00c402e810100f61144004805b00aa022c5e091db1d2247c491f408b80f6016c02e801d00d2040475a803108a2003c00491db0126205a02dc05d003a01a4080801100f61144018800f0012397402d855f1782171a02ec08b016e156c034807b081a0c0c01880090c5e27ac00e862323b6017401d82bd01a6119410386411b62174c71640d3803a01a4080807b08a22f04758405d816e145c03d808b00ba01a205bc08b00d2002405b86eb003a01a4080807b08a23adc2b68bc0816f01a40188009003a1bac8ed8e92811700740348101002201ec2288031001e002431789eb00b610349cd8ac708ca188c37591db0c82397c7288db11782174c2ce406980f6022c0348009003a00c48ed8451001e36746c4809382aa159c2e8408b80d2002400e803123b601ec0078d831b3a3624008869f04b60a5c0af855f05fa0a2c53a81c5160901a604580930ab601ec004801d0062476c228800f1b1200ec03440938116145c00484430062003c00e8d8300221a7c12280e11b4d022e206800f0012367c92d8d9880f7007400490e7011601ec018801d020200440e1805508a200245d28d391a8a4264206884f109621446a0901d108a202c8ed8d310126029c6a3849101530aa48fe40a7806200742328843001218bc4f580fe81272274686408b803a0024873808b0126007403d8101081a35042328031003a34e42068d4110862e946a3856d0022002431789eb0c46190426f8db107ca0f3424f8d1b0ba636a40bb83e681270024375807a8117007403d81010022070a03dc451001e002400e8cff23ee00446c1856d00f6367484c884d1096214484988451016022c6cf80fd1af5022e228800f003a00248fb80111b0642644269093006210346cc8447007e2f1431789eb08c2139442184971fc2) (q (ReplayFast.packedGroup 6 0x4440368021006e06cc01882ad1fca07cc3f180d3203a3edc2368a4480ab496c0c8402d829a40540be87d7100e3d2a010c02d00ba008401bc0550012117c9b78033009e02e47b7402d80da00b402b80370042015422f819520e604241b48c3f01fd015e8ed8195268e064c02a8021052210f407f40378c5e162a016c037005a008402a818902f2034c01d8057032a0c0434f811b0316038423081530516064c04787d11eda3e8c07f405780ba062412d8055004247143e887d7100e01f40c9805f0106060402093e5020e03fc0bc82d30d9a04ec0ba8c8b035a06442b780570315020e0108055021a47143ea8ceb0fa23db40bc82d30d9a0b340d8818b0016015c899819080fb00ec03dd13101fd00b60168037803a008402a80d3007646bc3e88f6d08be3da45d980fe805b00b4177925b060200242c080550322031c0c5402d804206545b180d2804300b422f8055022200842b1803701fd008603d803100420a7c890801c80f700b402a811100da0024092807b09d2122c359818080f700b402a803108be027400e844503ce3eec09b818103ca03fa02ac00900d100de09f8254805b00b4010805d0012117c041803100d247dc2b181950c26055c01b88a90326030407f4037a3ee065406981890b3213d407f402d80ba07a40184021813a079c00e40098342027401680870012008401b845f20e60154019807a80ab086c01680550066068404e80870012008401b845f20e601ee78e87df0fa6022202ac055034202740168087001202dc02e4055806e068404e802d010e0024010845f1c5e0aa402a8f1d0fbe1f4c8f1818080ab38bc15a82d30d9a0a8402e8179049e03d2016c03700a601ec0168031006e2f4402a81b280f7086c016c037005a014e7db8030805b00dc5f58030804300840d0809d03c6021c004803700a600740c8817902fe0174839841f031200b40c08163162a03fc03d818a805b014c0c88b0901fd008603e81a1013a078c0438009006e014c008891f0542093c0c0802d03161554010805f1e820804008407d80a6064201bc09d0342035404381e300a600dc0c881950366134403e887d272900de07780d5006e0172077c09d0342035404381e300a6117c0088191032a184c07780d320ba4f3409b80ff030240140e18f5281df004404e81a1010e078c39b861300a6064404180ef11b20602077c54b09a2120c0ae803d062210ac00a830681ab00c40ca805303220fc407f40758c46244202ac18103ee034a029c05500ea2f440778053013a068403a808703c603fc7f287df0fd20352029c05300b903be03a8055248e06ca03cd3950e6e4e7a02ac055013a068403a808703c6014c02e81951fca1f7c800939480ab014c02e81b300ea00de03c819501a63fac01b8613013a068404381e308be020c0c08483021e015426980fe80f302740d0808703c6117c04193cd01fe06540c084d30c26120c01a807880eb00c4029807500ba3f943ef87d301dd02260af808881df017401980a1a2ea03fa03ac1a1013a002402980d1036601d434f85ad04ed01d60d0809d0062014c004819500ea028400e40d583960602050c0d5032901d602e804f08be0a4483587ad0fb21f4415485451eda2f949a980a108c22d940c5817318d6422a029c09d0342014c03a81e9002101d604e81a100a6021c0f1803f08be020c00891f7032a184c03a88a7032603fc0a580c080eb068404e8053007e004404381e323ee065439b80d3051a05e467c812b03121664209819322c248e414a846100be05ec2188b0d161601d40fd80ee81470a0c05140c78ef2031a08ec0352349046e9c681f881f3006406140a58af20292067c4430309000e1698002819b111c1a840c78cc2033a052c69d11c101f622f837e80a7002403e8053002101f60048011016e029403e40b7923e0042052c05f0269024e10a90ad043101e608780558e6e0574278885510b220ac6758015018d002603480d30062002400881b322461f447b68fe500b90026069803100120b4c366816500aa01e405281890126062434f845f02be0a2c9de87d11eda017478e82a9052e06341b480ff18d63d543318b10814b06540af93bd0fae3e4403fc07f01fd024e02088a680f3015469b8fdf17c9015617781ff0bbe19840af93bd0fa21f5c0bc8f691f22107c02e8623052e010408d805f18ca03fc26988e500f2062c01481df05fe0fb41f086a10cae0be443c873f0e720ad411382eb0815002603480090062015400880a5012604840a493df1fc90296008925d014a056c24191e30fa21f547b68ceb016e0474188810f019a17ac06d40b7816e3f9405340a5814a06bc0fb80f880ab01540c0407f8e6e1884269820480ab00c492e80550012034c0b2807f0906073418887d519d6047448a810f196d01fe24181cd0faa33ac03f811c82cb002400e407f820e01fa02ac1650022015410881db0412081a02ac0551a910596004803101a605940c48dc7003a120c0ad848b24ba0734329828b06221f643ea881319d6143414b85ed15c6486457c41cd904e0aea0b2c21d01a504764138794801301a40b280090436013c06981b3050208e438c4009842e00240b2845f05a61b3411580d302f2087c0ca828f156e1f643e880b50a8a3db4793817301fe070c08e935303150476230857509ba058c1f0920d00ae) (ReplayFast.packedGroup 6 0x7e00c8194802f0f3439b80a280270a1c16e400f9d76398c1e681a700263c0a002c3cd0e6e0e7a001c74b07d200dc4fd40018002046400c8195002e01b400780050006007c011816100560084169828701a2007439b80d301fe08e40a58629016a172c18f874b031629e44e483cf219a0bb44fd4021800600140118161004100ae06e88c48047007c00b804f001e0014001802301ba034c0c082510472043c188801d03da057424187c88047008c39b80d30302043c0ae83110906032467580ff10b24df2011c6cd04a20072010d0170365007e0028003008e00ac0118161050e41bc00f8737004203fa00fc00302c2011c36781bd0c52432c18c82c9058a007c8384023802e00ac007800500060374128801d09160a1c0c084830532274200bc003002e0b4c10d4021829618a414c93c314f1005e0018005002e003c38d88d1002e1b341288021003a1cdc0e88023030203fc01e848303dd008e00b86cd014e022c01f8b6c8043007421380d30312062c07f80210ac213d200fcfab11ad003e0118005001e007c07c809d032203fc0e1818b08ba136433885550fc2105443281931112149a01bc7330e6e069200fc699201e0a549f9801f012e31ac0554023844a003a010c59901a5003e002800f00ba000c5b98010801f003c0688005000600440f480030022001400e8737201e0ae414a83c718d6140c2bd901b0e962c1c14680d2801f00140078002802f004406d4005800a01b402780310066005c0ca817902fe06cc1448b8d0faa1f2c01080d3083e08e40c4806f17ca13341d988691c6a019c63d8343054e26fc1b189d6804300140188195002e06cc0198b8d0fae3e443ea8ceb0f9601b4027800301a22f941d988690046019c0108037003a057c03f403782fe05e40b18dfd01fe4c0c1f88190804301b40688be510d2172c2d388a300660604087806f046200842d7874f02b200dc0b7818117ca118c06888a302fe05e464686d30a0203fc57e84bb0982264c0798a10806f26244cf80f31a21005e002806d083e005c0c4402d828e03fa002c003000a086a010c6090c161b0434b90f6800b00c400182d300ba1b340028179057200840c4825b0d323f246ad8a1a8043000c00285df04250016001800503121a640ca81810e36034c14782b926ae3f240c583c50e660ac40ac81fc800b000c0ca81810e36034c2cc82b90c520a3c0f882b102b20c440ea87d904f6204c41c8369000a0e8411887331f5e062a001c069006e00640008119000600840ca801d0ac603fc310885706f5000e0258be50042012c01682d3000601340c5856f07a613742338057017226e44d989bb0da613ec07b89b51c6a130c5cd835d1315015e010804b005a0b4c04e8003009a062c2b783d311563f744f980570a62228a026c09d09ba119c19d85730b4220fc24d8497032e0cc41df804d17ea1a5c068404b805a3ec40ca8021009600c414480ff087a064a02bc2d301ee062c1e989f68097000c010802d08ce017c36191d9009615bc0c585a10936152404e85a1107e125c0cb8331077e0ed41dd804d17ea12ec263805724361e944a640578ec61ee41978a02809b137423384330c4e01aa025c05f1ace47641698117009603dc0c583d304b9012e04e8573107e065c1da83cd13e5000e00185570321000e04e8199009a00844dc85810ef2000c04e804d033226e43d983cd136500b60c08195005a0434010801d0ac60544241804a805b00b422288b700b500b60ca802d00ae008202dc10d0322155c81680fe80af0434018814d04a61f5c4038a4d031620fc0b983cd035500b60c8802d0061012e1e692ae804306cc0258021088a16dc0258021274201740c080ff02ea04e40f29137228620247fa40558aae15bc0cf404b836600740ca85630096000401080550232064407f8ad10c42215414a93f31ed204c202ac563000204645b9871b0312034c0958599051a0a542138583160500860108030809700dc00b80d0806f000408c4021832a000401b80210d9a000404e8119036605e406991c50fa21f5c7b688070096007407f813b02ea3e8c64581930322118c6fa818b0d360cb42d0883f0ec610cc24d88ab078608b41a1404b831216642b181550c7900860008021006f0464015c71b0365008601080010232034c8ec803b00f6064a010c0d10366000408c801780ba105491781928013120c4e84001801201a401b802100ba000400b803f00ae01c400e4017800206540158181021a00840d982ad006e01740048661013a00c40a68017003a012c0c484130326016c02a404b829a00e40d9804b03263c3c3ef87d323b647c4047404b9ee2034c140925b011e064411087d0802f13a4241848b13ba012c4c84001833606740158181004206cc04e8017006201f400e800100fa007401081b3005606040ce819b002e00c401b805d0cc2027447680d880974dec16883390652049a015c02b013a012c0438057003a2b0c0f3405780ae0f34156856302ae027c07f404b8056015c01b80210cc2027402e817f02f200c404191db0312104c025819281070104069828100760ab41e68153011e1f643e8901d1eda0b6c78782311ee6064a015c09d0056021c0ca807d003a111495581e680fb032c02b402b80ae06540ce819b00620a2401593a2809b05d40264057804206ca01bc00900d2)))) (q (q (ReplayFast.packedGroup 6 0x1f6441c862f010e41441b4802d080100860028097055239bc5f24009800a017404b841503261194032840525f601340d9800500ba015c0ca8f250fb215140048119240a1cbc309845b012e021c3e884150326018c42282890066124c07f84d900423cac29380690302152498e40159ed213649848015004d018e032807d08921b54464405781fe006426c805700f9008e0bc817f012e08e411f80d30046062202bc04d00ae01a40a381b3000a017401991750fb21f443ea901d1ed233ac0318163030202cc7a183690212034c08781b080c701340d9828500ae01a4002805d26d225a40c5836b01a5015e02681b3000f054c003404d809a025a028c09701161bac00e4029812e022400e401b822201a2003c285000a017404b92610fb2407400380290092034c00d807080931e5c01fd073032900a60038195000a017493087d9203a08e406983cd20e60b82003c00500ba49843ea87cb0066025c0038181021600fc737819300a201bc02082d70051010604b8e6f03261f5c40387d1010206ac0da81731e3e02b408c846925b614640c8403f855200a6002805d24c21f6480e846c800f001402e8007009200a2003c00500ba49843ec901d0a8a1f440d08033012e018c004811922b2184c2ca803f03b211b41be82a9046239bc94d86c101fe064c18b8021000e4bb40c8403f800a0174014d261012e1f6480e80d30472006c16f4009812e001402e8f170169001e0bc817f012e45340c88b2501fd00160038004800300046d24007807e025c018810100224dba002c097000e437c0b982cb007e0064018810103660654144801100d202343eb88070fa23da43ec8839079a098482881ab0a920da40838005073e0e6c00e872f061e143c0b480ff008203a4058812c800f00040048029000e00fc04b8101002202fc0b4404f812e04040e34007805201dc01f809702020044027800700f606ec0948e0b012e040402b407b81fe025c01f8101002200a40b48077009e001c09b81790062064418480d3257602f2003c137012e040400881951af201a408c80310322184c22d808d01fe1f4494180070041013e014813700ee00fc04b810100221bac034803103020f3417382a90b2205cc03b803f012e00c4080801100d200a409b83cd1af202343eb880703561f6480e8059008206a41304029807e00c403b82850052025c0808011039e01a408c8181079a00e404787d90a8a407404e80d30086013c04a807b061e027e142822905c60aa41188e2f18be48c40ca404f812e04040088069079a013c71782a905cd0276000802903020c44004807b80ee025c080801100d20f341428029039e060401c808f0fb220e41d1872f0fae201c2878549113900a604b8101002203fc03b811902f2027405d80b10052016402086c9258601ec04f80e7023e2d0c94d409f812e04040088069079a00fc0188285027605e402c80410d920c3c04f80d306120c6c18b805f18ae1ba43ec80fd209d027e04b8101002201a41e6803f00620a1409d81e1017a1f643e888391ed20e8c1cd91490e5e0da40c893070dd6083204ec0010082039400480eb020e478404b8059005e1b249618077007e0404008806902f200c407f8b4303b204ec06980bd0fae489c40385130a1e2f6c0574077812e04040d9403f813a00fc04b81010022016403480d3013e3ec40c080ff016617540c891710fee33ac03b8107037d027e04c807c813b025c88980010b86002204cd113012f00040c1409580f6044a045c4e90105022603481950366314c0448031089231dc8d881190fae23247c884cf10b6062c213854703210226629815f02ae06ea011c5ad0045021601290fe8107000400c800880ff01740c881810eba03fa030c28900c101f6000800880f70004330800880cf019c5594075a21608bc0664071847207d2035d129088e0a743118a8100cf08bc885865c80c302347b2920480bf32640ca405b8d4a037a02bc05702f20c240694057802200ec8ba87d7100e01a4937819080a7285481a93948013060c004804d820238445f240098012007201bc285172d008630d80152611002600481b3004201a42b18195009e220c7c8862101fd00ae0158157032a046414380368057065402e828701a6046411c802a804306cc026806900ae008487383cd02ae05c40a08483021a122c51780951509008602b806902ae05b4010805b02da0f340ab8563036a20143e58fb700a6017202dc4650e0e0a740b5894f07ad015e026804b21c600c2029c0d3032608e402881ec809f06549ca8118809b06cc0e4806901fe0a1404687d7100e158c1e681b51f22130c8d6404b808a00c200dc415055239bc0c940098012006a013c147026604bc1bc81731f820b9a00dc01d023206cc0ca93950e6e03fc43e8883010a134c0a58f9125b613bc0c9854b165e0642004c01b00a60074013848b03660a6c14280090301009e0268049177641e4032834c8037012c02780570062111c311829d086e0e241a9807521c602649bb910b0d8e49ac013801b0bfa46a424e857b2036292c0e0891680af013c0088bd1246d013e19180308097012c026c01117c9012e069828b0366007410d823902be39bc1548e08806f4e5439b83cd0056220c118909f125e42aa015d395079a4a7a011c049060a01841a3402182e20f344ce81231311) (ReplayFast.packedGroup 6 0xaa401c8b710025000600a80010886107c20a801f01f5000600a801900160124000801b0d3a00442c0899300aa397c2aa81028033005405a800d0012004c0158b710079000600c800b000200ac00a8a35002602d200cc00b0032013c3a18051000a15e403986c70d6a138424780ce80a3013c3a1800b0002110c006857302d23052027c011046500a60dc8028809301b409240038092000a01bc03710fd011600c80528083002c413403381e200d200ac0510009003e0c0800b801e0014027804100fa002c02e800d008a01640ca80350322046401880ff0512184c7928033002a1f4202cc163008a013c0068023004e017c02c8061022a101403184990dce39c43208c8d090e00aa031c4432142127c5ca847480c3013c00680e1003205fc0c5807d02c60292027c007009e0342007c05f0325000e001800e80bf016c002403380160174019903c808b0114837405b80162fe202cc303012d005600a809680af021404b404d809a016a029c04d0185003e026800e800701340014051809a086a025cf17012d012602681d6808f470c04b4043a03e025a020cea5012d00fe8d98096807b322404b403b9926025a01cc0af012d00de2358096806b01340d9402f809a1a9a016c2cb012d00a602683e8804f119404b402380ca025a010c825012d007e04b8465114a30047378c8907ca03b200bc1d3034613647114013914a025a008c6eb012d003604b8b2f222e2f92005c00b002100263c380019f6e001c14e8019000213e403e400180ea0004629829d0c46439c22381051c1604a40718e5102860024035831104fe05ac033826317160fec0eb8ae080130774082400180120064000400b8202025a004c661001213a403e4009800e021c0f1400783420016004807d000e034c0058031053201a40058031000e034c04b84450bb606cc1e68047000a11f40bf912101364fdc0c0813709fe13dc07f807f00ba042c01a913508d221c46758c5d0c5a0764402809303560f8c0b9867a8017002c03480870012046400380d3050a004a005c069001a0534005805d0066001423e92610faa33ac89a80fe8027004c04b400d8302001c0698069010e002408c8097001a004e0d98c77211e0652006c0690016017400380d3050a00dc3ec901d001a18bc0118048801b00dc3ec901d050a0f340a9819505c20aa408880408017002408c800701a6001404b806902f2040402c80430366002c0c0828503b20c24017819501fe035c309805f06fa1f64118900d18bd002e0348097020206cc00380d3001618bc01f83cd0451002e0348097020206cc00380d300120464002847d032a094c3ec87d50a8a40746758039029a025c08081b3008601641e681d9013e0db401740098132017400f800701a6025c63f871b059600c40138f170316064c0048417031100262e280f8800f0024003801d012e06cc080805d011600a2004c097000e06cc080805d000a11f4034817902fe0024018828b02a62e5c3eb8807001606042428487082a064c9ac8c57056e05cc6fa8df1031606447d68301023231dc0ca400b8516080a004c0970042001e00381810012002c7d8801c801713a4041800901fe134c0348157000a11f40ca800b00f2004c08c400b80d206442a884e9079a0b4c002847d032a005c0018053031203e408c4009800e060400280690062002407f8069003a09fc01d800508fa158c29c400984fe00c40a9803b011e1f5c40387d9203a0f340f08097090a121c07f926f0322002400581b50222017405485908017137404b846905a605e40bf85490ade150c0c58c6b0ec21b443758c5703be0832004c03124de064426e809708d2054c1e682d302f205fc0b98d550356132c3758747054e141c82f8a6f14ee0d7c8a6400780d2001423e810d000e0174188814f01921fbc675901d100a025c1e681ab02e602a49d540078622053c01e827f0472042c00580c903d61fb400687cd00dd00160348009000e060401680048017042c40888130fda1f3c0df800b03d90016002805d021606440d983cd030e03fa003c00900d200b402881b3032203fc0bb800500ba001c0258031050e0f3494c801d02ce448402b82e304720a640694057827a05dc26c881d103e1fd4403812f21c24b72028c00700621e1c0ca402d812e001c62980308013025c003803100120082015c0070061008662981b28013002403480ff05a6001c018800500ba0f340098051032a00ac143801d088a059c26e8181021600840698125053228f451b8e590d4d00861e6823904160b8c80e87ee801303fc00380310012004e00f801900d20f34169809711720b2c63f801d0006171406980170311002603483cd027a0b4c0038031000a0174004801301a608e413f82e3103a1fa410581811f7200ac353801d088a4b5a009c04722520a64015809b003900260049129053206541438a74801301a41e68a8b05a601740698b8b0472299a003c04d036600240038068801301340d9800500ba00cc05087d9112240742a2804d03660a140098119004200240c8800500ba025c07f8147005a1bac0c781950ea24564309806119f63e7c16f86690db2115c0a2402d80fa004e0108009032201340d9800500ba025c009818b0ec621bc00f82890d2e3e7c0c44013809a06cc002805d003e3c943ec901d0042004a013c1b31e4a)) (q (ReplayFast.packedGroup 3 0xfe40c840038026000c4d2827d002a004c01892610fb220e40058011006a1de401789450011004e000804080170004020801100061cd44d4864b1349000e0008003001605ba004c0570085000e00080350ef2002404880470e9600bc1e78003001a005c008873512fa25ec5a381c500522d6c01e854f006606dc96c8ef68023000400e4003800200243bc80028003001400893cf000206540078015006a00c40158f2508fa1f54675820f02b20472008c011002a00347d8824d0322034c00780ff021e050c18880b3018a1f9c7b49147082a05cc01e81928023005401a800d01a600c4015823900b6064c7d08023004e) (q (ReplayFast.packedGroup 1 0x13401d8009009600fc0168c6b006e20da002c0010006003403e80450315000e000800300fa00840128042800700d400880030532001400780d3001a) (ReplayFast.packedGroup 0 0x38069000200140418003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34373 : (runProg 6 (evenMask 217) (s34373,get4 s34373 0) p34373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h36 h38 h44 h56 h72 h77 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R (R (R Z4872 u8 8) u56 56) u72 72),Z921,Z921⟩,⟨Z1811,Z6342,Z1811,Z1811⟩,⟨Z2688,(R Z7271 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3813,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1107,(R Z5134 u56 56),Z1107,Z1107⟩,⟨(R u44 Z2129 44),(R Z6618 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2845,Z7478,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z557 91),(R Z4299 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5487,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2370,(R Z6893 u104 104),Z2370,Z2370⟩,⟨(R u44 Z3069 44),(R (R Z7766 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z738,(R Z4720 u56 56),Z738,Z738⟩,⟨(R u30 Z1508 30),(R (R Z5992 u34 34) u98 98),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7064 u77 77),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R (R (R (R Z7354 u34 34) u77 77) u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3861,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1134,Z5214,Z1134,Z1134⟩,⟨(R Z2220 u108 108),(R Z6723 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2900,(R Z7540 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z608,Z4460,Z608,Z608⟩,⟨(R Z1356 u94 94),Z5596,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2398,(R Z6926 u77 77),Z2398,Z2398⟩,⟨(R u121 Z3137 121),Z7791,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z777,(R (R Z4760 u8 8) u72 72),Z777,Z777⟩,⟨(R u30 Z1525 30),(R (R Z6062 u34 34) u98 98),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2565 u34 34),(R (R Z7133 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1011,(R Z4975 u56 56),Z1011,Z1011⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6558 u34 34) u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2781,(R (R Z7374 u77 77) u104 104),Z2781,Z2781⟩⟩,⟨⟨Z475,(R (R Z3996 u8 8) u72 72),Z475,Z475⟩,⟨Z1184,Z5350,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6783 u34 34) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2937 121),Z7656,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z676,Z4552,Z676,Z676⟩,⟨(R u91 Z1392 91),Z5736,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,(R (R Z6992 u34 34) u98 98),Z2431,Z2431⟩,⟨Z3196,(R Z7816 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z815,(R (R Z4786 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1597 91),Z6122,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,Z7165,Z2616,Z2616⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,Z5075,Z1037,Z1037⟩,⟨(R u101 Z1995 101),Z6594,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,(R (R Z7449 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z504,Z4080,Z504,Z504⟩,⟨(R (R Z1225 u8 8) u56 56),Z5432,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),(R (R Z6847 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z708,Z4664,Z708,Z708⟩,⟨(R u91 Z1428 91),(R Z5857 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2447 44),(R Z7012 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3240⟩,⟨⟨Z883,(R (R Z4826 u8 8) u72 72),Z883,Z883⟩,⟨Z1652,Z6218,Z1652,Z1652⟩,⟨(R u36 Z2650 36),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3473,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R (R (R Z4879 u8 8) u56 56) u72 72),Z926,Z926⟩,⟨(R Z1815 u100 100),(R Z6372 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2696 u100 100),Z7287,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3818,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1111,Z5143,Z1111,Z1111⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6622 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2855,(R Z7504 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z570,Z4312,Z570,Z570⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5493,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2374,Z6903,Z2374,Z2374⟩,⟨Z3096,(R Z7771 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z755,(R (R Z4733 u8 8) u72 72),Z755,Z755⟩,⟨(R u30 Z1512 30),(R Z5999 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2516 121),(R (R Z7085 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),(R (R Z4903 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),(R (R Z6545 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7359 u34 34) u77 77) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3880,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1148,(R Z5243 u56 56),Z1148,Z1148⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6744,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R Z2910 u104 104),(R Z7545 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z615 u108 108),Z4480,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1379 91),Z5606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,(R (R Z6936 u34 34) u98 98),Z2406,Z2406⟩,⟨(R u121 Z3144 121),(R Z7803 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z796,(R (R Z4766 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1564 27),Z6068,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2574,(R Z7137 u104 104),Z2574,Z2574⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,Z5026,Z1021,Z1021⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6564 u34 34) u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2793,(R Z7387 u77 77),Z2793,Z2793⟩⟩,⟨⟨Z482,(R (R Z4008 u8 8) u72 72),Z482,Z482⟩,⟨(R u85 Z1189 85),(R Z5399 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6797,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2941 121),(R Z7664 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z680,(R Z4608 u56 56),Z680,Z680⟩,⟨(R u27 Z1396 27),Z5789,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,(R (R Z6997 u34 34) u98 98),Z2435,Z2435⟩,⟨(R Z3207 u94 94),Z7839,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4797 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1617 30),Z6136,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2623,(R (R Z7180 u77 77) u104 104),Z2623,Z2623⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,Z5086,Z1041,Z1041⟩,⟨(R u101 Z1999 101),Z6600,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2828 u56 56),(R Z7453 u104 104),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,⟨Z1234,Z5443,Z1234,Z1234⟩,⟨Z2329,Z6852,Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),(R Z4680 u56 56),(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨Z1447,(R Z5870 u56 56),Z1447,Z1447⟩,⟨Z2451,Z7022,Z2451,Z2451⟩,Z3251⟩,⟨⟨Z899,(R (R Z4836 u8 8) u72 72),Z899,Z899⟩,⟨(R Z1656 u94 94),(R (R Z6262 u77 77) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u36 Z2657 36),(R (R Z7254 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z930,(R (R Z4886 u8 8) u72 72),Z930,Z930⟩,⟨(R u36 Z1825 36),(R (R Z6454 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2700,(R Z7301 u77 77),Z2700,Z2700⟩⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨(R u30 Z1115 30),(R Z5168 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6626 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2886,(R (R Z7525 u34 34) u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u44 Z583 44),Z4360,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u30 Z1324 30),(R Z5505 u56 56),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2379,Z6911,Z2379,Z2379⟩,⟨(R Z3102 u108 108),Z7782,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z760,(R (R Z4742 u8 8) u72 72),Z760,Z760⟩,⟨(R u30 Z1516 30),Z6022,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2529 121),Z7113,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z989,(R Z4917 u56 56),Z989,Z989⟩,⟨(R u101 Z1891 101),(R (R Z6549 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2758,(R Z7365 u77 77),Z2758,Z2758⟩⟩,⟨⟨Z406,Z3888,Z406,Z406⟩,⟨(R Z1174 u21 21),(R Z5308 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2229 44),(R (R Z6754 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2929 57),(R (R Z7643 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z642,Z4512,Z642,Z642⟩,⟨(R u91 Z1383 91),Z5641,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,(R (R Z6949 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3172,(R Z7807 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4772 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),Z6081,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z7143,Z2585,Z2585⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,Z5039,Z1028,Z1028⟩,⟨(R u37 Z1961 37),(R Z6570 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,(R (R Z7401 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z488,(R (R Z4032 u8 8) u72 72),Z488,Z488⟩,⟨Z1199,Z5405,Z1199,Z1199⟩,⟨(R u37 Z2278 37),(R Z6821 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),(R (R Z7735 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z684,Z4628,Z684,Z684⟩,⟨(R u27 Z1402 27),(R Z5803 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2439,(R Z7001 u104 104),Z2439,Z2439⟩,Z3211⟩,⟨⟨(R Z828 u72 72),(R (R Z4804 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u30 Z1622 30),Z6158,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2632,Z7193,Z2632,Z2632⟩,Z3372⟩⟩,⟨⟨⟨Z175,Z3783,Z175,Z175⟩,⟨(R u85 Z1073 85),Z5093,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2086,(R Z6608 u104 104),Z2086,Z2086⟩,⟨Z2833,Z7459,Z2833,Z2833⟩⟩,⟨⟨(R u27 Z524 27),Z4244,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1242,Z5461,Z1242,Z1242⟩,⟨(R Z2354 u38 38),(R Z6857 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4696 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1496 u77 77) u94 94),Z5962,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2455,Z7029,Z2455,Z2455⟩,Z3259⟩,⟨⟨Z908,(R (R Z4847 u8 8) u72 72),Z908,Z908⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6291 u77 77),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2667 36),Z7262,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R (R (R Z4894 u8 8) u56 56) u72 72),Z934,Z934⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z6533 u34 34) u98 98),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u37 Z2712 37),(R (R (R Z7333 u34 34) u77 77) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3835,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),(R Z5187 u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2211,Z6674,Z2211,Z2211⟩,⟨Z2892,(R (R Z7529 u34 34) u98 98),Z2892,Z2892⟩⟩,⟨⟨Z596,Z4424,Z596,Z596⟩,⟨Z1348,(R Z5568 u56 56),Z1348,Z1348⟩,⟨Z2386,(R Z6920 u77 77),Z2386,Z2386⟩,⟨(R u57 Z3117 57),Z7786,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4755 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1520 30),(R Z6038 u77 77),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2554,(R (R Z7128 u34 34) u98 98),Z2554,Z2554⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1001,Z4957,Z1001,Z1001⟩,⟨(R u101 Z1896 101),(R (R Z6554 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7369 u77 77),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3980 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1178 85),Z5340,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2233 44),(R Z6770 u77 77),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2933 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z672,Z4532,Z672,Z672⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R (R Z6972 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3186,(R Z7811 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z806,(R (R Z4777 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1590 91),Z6094,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2592 u98 98),(R Z7148 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,Z5061,Z1032,Z1032⟩,⟨(R u37 Z1971 37),Z6582,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2802,(R (R Z7444 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨Z497,(R (R Z4040 u8 8) u72 72),Z497,Z497⟩,⟨Z1212,Z5415,Z1212,Z1212⟩,⟨(R u37 Z2291 37),(R (R Z6843 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),(R (R Z7739 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z688 30),Z4652,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1424 91),(R Z5847 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,Z7007,Z2443,Z2443⟩,Z3233⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4811 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1642,(R (R Z6194 u34 34) u98 98),Z1642,Z1642⟩,⟨Z2644,(R (R Z7228 u34 34) u98 98),Z2644,Z2644⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3789,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5100,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R Z6612 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2839,(R Z7465 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),Z4284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1251 u72 72),Z5478,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2365,(R Z6861 u104 104),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7762 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z729,(R Z4712 u56 56),Z729,Z729⟩,⟨(R u30 Z1504 30),Z5982,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2477,(R Z7056 u77 77),Z2477,Z2477⟩,Z3264⟩,⟨⟨Z913,(R (R Z4856 u8 8) u72 72),Z913,Z913⟩,⟨Z1765,(R (R Z6312 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2680,(R Z7267 u104 104),Z2680,Z2680⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z4873 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1812 u100 100),(R (R Z6362 u34 34) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2691,Z7279,Z2691,Z2691⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3814,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨(R u44 Z2130 44),(R Z6619 u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2850,Z7482,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z558 91),(R Z4300 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5488,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,Z6897,Z2371,Z2371⟩,⟨Z3074,(R (R Z7767 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z739,Z4724,Z739,Z739⟩,⟨(R u30 Z1509 30),Z5994,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7072 u34 34) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7356 u34 34) u77 77) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3866,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1137,Z5215,Z1137,Z1137⟩,⟨(R Z2221 u108 108),Z6727,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2903,(R Z7541 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z612,Z4464,Z612,Z612⟩,⟨(R Z1358 u94 94),Z5601,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2401,(R Z6927 u77 77),Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7794,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z781,(R (R Z4761 u8 8) u72 72),Z781,Z781⟩,⟨(R u30 Z1526 30),(R (R Z6063 u34 34) u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2567 u34 34),(R (R Z7134 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z5021,Z1016,Z1016⟩,⟨(R u101 Z1939 101),(R (R Z6559 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2790,(R (R Z7375 u77 77) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z478,(R (R Z3999 u8 8) u72 72),Z478,Z478⟩,⟨(R u85 Z1186 85),Z5352,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6784,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2938 121),(R Z7661 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4596,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1393 91),Z5745,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2432,Z2432⟩,⟨Z3198,(R Z7817 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z816,(R (R Z4787 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1598 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,Z7167,Z2618,Z2618⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,Z5076,Z1038,Z1038⟩,⟨(R u101 Z1996 101),Z6596,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2821,(R (R Z7450 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z506,Z4096,Z506,Z506⟩,⟨(R (R Z1227 u8 8) u56 56),Z5434,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),(R Z6848 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z710,Z4668,Z710,Z710⟩,⟨(R u91 Z1429 91),(R Z5858 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2448 44),(R Z7013 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3245⟩,⟨⟨Z894,(R (R Z4827 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1653 u94 94),(R (R (R Z6254 u34 34) u77 77) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2651,(R (R Z7251 u34 34) u98 98),Z2651,Z2651⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4882 u8 8) u72 72),Z927,Z927⟩,⟨Z1817,Z6378,Z1817,Z1817⟩,⟨(R Z2697 u100 100),(R (R (R Z7297 u34 34) u77 77) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3820,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u30 Z1112 30),(R Z5144 u56 56),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6623 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2856,Z7509,Z2856,Z2856⟩⟩,⟨⟨Z576,Z4328,Z576,Z576⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5495 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2376,Z6905,Z2376,Z2376⟩,⟨(R Z3099 u108 108),(R Z7772 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z757,(R (R Z4734 u8 8) u72 72),Z757,Z757⟩,⟨(R u30 Z1513 30),Z6006,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2519 121),Z7090,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4906,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6546 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7360 u34 34) u77 77) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3881,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1157,(R Z5254 u56 56),Z1157,Z1157⟩,⟨(R u44 Z2226 44),Z6746,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2911 u104 104),Z7552,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z617 u108 108),Z4488,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),(R Z5634 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2407,Z6937,Z2407,Z2407⟩,⟨(R u121 Z3150 121),(R Z7804 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4767 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),(R Z6070 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2578,Z7139,Z2578,Z2578⟩,Z3304⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3689,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1025,Z5029,Z1025,Z1025⟩,⟨Z1958,(R (R Z6565 u34 34) u98 98),Z1958,Z1958⟩,⟨Z2794,(R Z7388 u77 77),Z2794,Z2794⟩⟩,⟨⟨Z483,(R (R Z4020 u8 8) u72 72),Z483,Z483⟩,⟨(R u85 Z1190 85),Z5401,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2242 44),(R Z6798 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),Z7678,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4616,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1398 27),Z5793,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2436 44),(R (R Z6998 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3208 u94 94),Z7843,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4800 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1618 30),(R Z6138 u104 104),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2626,(R Z7182 u77 77),Z2626,Z2626⟩,Z3353⟩⟩,⟨⟨⟨Z139,Z3757,Z139,Z139⟩,⟨(R u85 Z1069 85),Z5089,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z2000 101),(R Z6605 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2829 u56 56),Z7455,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z510,(R Z4176 u56 56),Z510,Z510⟩,⟨Z1236,Z5452,Z1236,Z1236⟩,⟨(R Z2350 u38 38),Z6853,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7755 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4684,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u30 Z1450 30),(R Z5871 u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u44 Z2452 44),Z7023,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3252⟩,⟨⟨Z904,(R (R Z4837 u8 8) u72 72),Z904,Z904⟩,⟨Z1657,(R Z6278 u77 77),Z1657,Z1657⟩,⟨(R u36 Z2661 36),(R (R Z7255 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,(R (R Z4888 u8 8) u72 72),Z931,Z931⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6458,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u37 Z2703 37),(R (R (R Z7310 u34 34) u77 77) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3825,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),(R Z5174 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2170,(R Z6627 u104 104),Z2170,Z2170⟩,⟨Z2887,(R (R Z7526 u34 34) u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u44 Z584 44),Z4364,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u30 Z1325 30),Z5506,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2380,Z6913,Z2380,Z2380⟩,⟨(R Z3103 u108 108),Z7783,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z768,(R (R Z4744 u8 8) u72 72),Z768,Z768⟩,⟨(R u30 Z1517 30),Z6030,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2537,Z7114,Z2537,Z2537⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,Z4937,Z990,Z990⟩,⟨(R u101 Z1892 101),(R (R Z6550 u34 34) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,(R Z7366 u77 77),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z411 1),Z3890,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1175 85),Z5314,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2230 44),(R Z6756 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2930 121),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z643,Z4520,Z643,Z643⟩,⟨(R u91 Z1384 91),(R Z5648 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,(R Z6951 u104 104),Z2418,Z2418⟩,⟨(R u30 Z3173 30),(R Z7808 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4773 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1584 91),Z6082,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u98 98),Z7144,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3706,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z5055,Z1029,Z1029⟩,⟨(R u37 Z1962 37),(R Z6572 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2799,(R Z7403 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z489,(R (R (R Z4033 u8 8) u56 56) u72 72),Z489,Z489⟩,⟨Z1201,Z5409,Z1201,Z1201⟩,⟨(R u37 Z2285 37),(R (R Z6839 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R (R Z7736 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u30 Z685 30),(R Z4636 u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1421 91),(R Z5819 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2440 44),Z7003,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3219⟩,⟨⟨(R Z829 u72 72),(R (R Z4806 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1626,Z6162,Z1626,Z1626⟩,⟨Z2639,(R Z7194 u104 104),Z2639,Z2639⟩,Z3373⟩⟩,⟨⟨⟨Z181,Z3784,Z181,Z181⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5094,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z6609 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2834,Z7460,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z541 91),Z4264,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1248 u72 72),Z5462,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2355 u38 38),(R Z6858 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7759 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨(R u30 Z1501 30),(R Z5966 u77 77),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2464,(R (R Z7043 u34 34) u98 98),Z2464,Z2464⟩,Z3260⟩,⟨⟨Z909,(R (R Z4852 u8 8) u72 72),Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6309 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,Z7263,Z2675,Z2675⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R (R Z4896 u8 8) u72 72),Z935,Z935⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z6534 u34 34) u98 98),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u37 Z2714 37),(R (R Z7335 u77 77) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1128 85),(R Z5188 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2214,Z6702,Z2214,Z2214⟩,⟨Z2894,(R (R Z7530 u34 34) u98 98),Z2894,Z2894⟩⟩,⟨⟨Z602,Z4428,Z602,Z602⟩,⟨Z1353,Z5587,Z1353,Z1353⟩,⟨Z2388,(R (R (R Z6922 u34 34) u77 77) u98 98),Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7787,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4756 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1521 30),(R Z6040 u77 77),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2559,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2559,Z2559⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z4959,Z1002,Z1002⟩,⟨(R u101 Z1898 101),(R (R Z6555 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7371 u77 77) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3984 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,Z5341,Z1180,Z1180⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6771 u77 77) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2934 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,(R Z4540 u56 56),Z673,Z673⟩,⟨(R u91 Z1389 91),(R Z5694 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z6974 u104 104),Z2427,Z2427⟩,⟨Z3187,(R Z7812 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z807,(R (R (R Z4780 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨(R u91 Z1591 91),Z6110,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u98 98),(R Z7149 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,Z5067,Z1034,Z1034⟩,⟨(R u37 Z1972 37),Z6588,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2803,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2803,Z2803⟩⟩,⟨⟨Z499,(R (R Z4044 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1222 u8 8),Z5417,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2294 37),(R (R Z6844 u34 34) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2954 57),(R (R Z7740 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z689,(R Z4657 u56 56),Z689,Z689⟩,⟨(R u91 Z1425 91),(R Z5848 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,Z7008,Z2444,Z2444⟩,Z3234⟩,⟨⟨(R u65 Z866 65),(R (R Z4812 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,(R (R Z6196 u34 34) u98 98),Z1649,Z1649⟩,⟨Z2645,(R Z7230 u104 104),Z2645,Z2645⟩,Z3380⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3792,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5115,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2112,(R Z6614 u104 104),Z2112,Z2112⟩,⟨Z2840,(R Z7466 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z550 91),Z4288,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1252 u72 72),Z5479,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2366,(R Z6862 u104 104),Z2366,Z2366⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7763 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z731,(R Z4713 u56 56),Z731,Z731⟩,⟨(R u30 Z1505 30),(R (R Z5989 u34 34) u98 98),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7058 u34 34) u77 77) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3265⟩,⟨⟨Z914,(R (R Z4857 u8 8) u72 72),Z914,Z914⟩,⟨(R u36 Z1773 36),Z6316,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2682,(R Z7268 u104 104),Z2682,Z2682⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z4874 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1813 u100 100),(R (R Z6364 u34 34) u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z7282,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 Z1109 30),Z5139,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2150,(R Z6620 u104 104),Z2150,Z2150⟩,⟨Z2853,(R (R Z7502 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5490 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2372,Z6899,Z2372,Z2372⟩,⟨Z3089,(R (R Z7768 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z744,Z4728,Z744,Z744⟩,⟨(R u30 Z1510 30),Z5996,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2488,Z7073,Z2488,Z2488⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R (R Z4901 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1881 37),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2738 101),(R (R (R Z7357 u34 34) u77 77) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3868,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1140,(R Z5218 u56 56),Z1140,Z1140⟩,⟨Z2222,(R (R Z6738 u34 34) u98 98),Z2222,Z2222⟩,⟨(R Z2908 u104 104),(R Z7543 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z613 u108 108),Z4468,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1377 27),Z5602,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2403,(R Z6928 u77 77),Z2403,Z2403⟩,⟨(R u121 Z3142 121),Z7795,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z787,(R (R (R Z4764 u8 8) u56 56) u72 72),Z787,Z787⟩,⟨(R u27 Z1559 27),(R (R Z6064 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2568,(R (R Z7135 u34 34) u98 98),Z2568,Z2568⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5022,Z1018,Z1018⟩,⟨(R u101 Z1940 101),(R (R Z6560 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2791,(R (R Z7376 u77 77) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z480,(R (R Z4000 u8 8) u72 72),Z480,Z480⟩,⟨(R u85 Z1187 85),Z5361,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2239 44),(R Z6785 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2939 121),(R Z7662 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z678,Z4600,Z678,Z678⟩,⟨Z1394,(R Z5747 u56 56),Z1394,Z1394⟩,⟨Z2433,(R (R Z6995 u34 34) u98 98),Z2433,Z2433⟩,⟨Z3201,Z7835,Z3201,Z3201⟩⟩,⟨⟨Z819,(R (R Z4788 u8 8) u72 72),Z819,Z819⟩,⟨Z1606,(R (R Z6132 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2619,(R (R (R Z7178 u34 34) u77 77) u98 98),Z2619,Z2619⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3754,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,Z5077,Z1039,Z1039⟩,⟨(R u101 Z1997 101),Z6598,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,(R (R Z7451 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z507,(R Z4108 u56 56),Z507,Z507⟩,⟨Z1231,Z5436,Z1231,Z1231⟩,⟨(R u101 Z2316 101),Z6850,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,Z4672,Z712,Z712⟩,⟨(R u91 Z1430 91),(R Z5863 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R Z7014 u104 104),Z2449,Z2449⟩,Z3246⟩,⟨⟨Z896,(R (R Z4831 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1654 u94 94),(R (R (R Z6256 u34 34) u77 77) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u36 Z2655 36),(R (R Z7252 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,(R (R Z4883 u8 8) u72 72),Z928,Z928⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6390,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2698 u100 100),(R Z7298 u77 77),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3822,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u30 Z1113 30),Z5146,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2166 u108 108),(R Z6624 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2857,(R (R Z7522 u34 34) u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u44 Z578 44),(R Z4355 u56 56),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5497,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2377,(R (R Z6907 u34 34) u98 98),Z2377,Z2377⟩,⟨Z3100,(R Z7773 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z758,(R (R Z4736 u8 8) u72 72),Z758,Z758⟩,⟨(R u30 Z1514 30),Z6010,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2523 121),(R (R Z7108 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4910,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),(R (R Z6547 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7361 u34 34) u77 77) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3882,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1158,Z5261,Z1158,Z1158⟩,⟨(R u44 Z2227 44),Z6750,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2914 57),Z7557,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z639,Z4504,Z639,Z639⟩,⟨(R u91 Z1381 91),Z5636,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,(R Z6938 u104 104),Z2412,Z2412⟩,⟨Z3155,(R Z7805 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4769 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),(R Z6071 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,Z7140,Z2580,Z2580⟩,Z3305⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z1026,Z5033,Z1026,Z1026⟩,⟨(R u37 Z1959 37),(R (R Z6566 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2795,(R Z7390 u77 77),Z2795,Z2795⟩⟩,⟨⟨Z484,(R (R Z4024 u8 8) u72 72),Z484,Z484⟩,⟨Z1193,Z5403,Z1193,Z1193⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6801,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2943 121),Z7680,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z682,Z4620,Z682,Z682⟩,⟨(R u27 Z1399 27),(R Z5798 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2437,(R (R Z6999 u34 34) u98 98),Z2437,Z2437⟩,⟨(R Z3209 u94 94),Z7845,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z826,(R (R Z4801 u8 8) u72 72),Z826,Z826⟩,⟨(R u30 Z1620 30),(R Z6140 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2627,(R Z7184 u77 77),Z2627,Z2627⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R u85 Z1070 85),Z5090,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u36 Z2016 36),(R Z6606 u104 104),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R Z2830 u56 56),Z7456,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z511,Z4212,Z511,Z511⟩,⟨Z1238,Z5457,Z1238,Z1238⟩,⟨(R Z2351 u38 38),Z6854,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4688,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u30 Z1457 30),Z5954,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u44 Z2453 44),Z7026,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3257⟩,⟨⟨Z905,(R (R Z4838 u8 8) u72 72),Z905,Z905⟩,⟨(R Z1658 u94 94),(R Z6279 u77 77),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2662,(R (R Z7256 u34 34) u98 98),Z2662,Z2662⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R (R Z4889 u8 8) u72 72),Z932,Z932⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6462 u104 104),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u37 Z2706 37),(R Z7311 u77 77),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3830,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),(R Z5179 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2175 44),Z6666,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2889,(R (R Z7527 u34 34) u98 98),Z2889,Z2889⟩⟩,⟨⟨Z592,Z4368,Z592,Z592⟩,⟨Z1331,Z5507,Z1331,Z1331⟩,⟨Z2381,Z6916,Z2381,Z2381⟩,⟨(R u57 Z3106 57),Z7784,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,(R (R (R Z4747 u8 8) u56 56) u72 72),Z770,Z770⟩,⟨(R u30 Z1518 30),Z6034,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2541,Z7115,Z2541,Z2541⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3599,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,Z4939,Z995,Z995⟩,⟨(R u101 Z1894 101),(R (R Z6552 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,(R Z7367 u77 77),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z417 1),Z3891,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1176 85),Z5315,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6759,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨(R u91 Z1385 91),Z5656,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2420,Z6954,Z2420,Z2420⟩,⟨(R u30 Z3174 30),(R Z7809 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4775 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1585 91),Z6086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u98 98),(R Z7146 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5056,Z1030,Z1030⟩,⟨(R u37 Z1969 37),Z6578,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2800,(R (R Z7424 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨Z491,(R (R (R Z4035 u8 8) u56 56) u72 72),Z491,Z491⟩,⟨Z1202,(R Z5412 u56 56),Z1202,Z1202⟩,⟨(R u37 Z2287 37),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2947 57),(R (R Z7737 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z686,Z4640,Z686,Z686⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2441 44),Z7004,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3225⟩,⟨⟨Z830,(R (R (R Z4809 u8 8) u56 56) u72 72),Z830,Z830⟩,⟨Z1640,Z6178,Z1640,Z1640⟩,⟨Z2641,(R (R Z7205 u34 34) u98 98),Z2641,Z2641⟩,Z3375⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3786,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5098 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2102 121),(R Z6610 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2836,(R Z7462 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z544 91),Z4268,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1249,Z5463,Z1249,Z1249⟩,⟨Z2361,(R Z6859 u104 104),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7760 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z726,Z4704,Z726,Z726⟩,⟨(R u30 Z1502 30),Z5970,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2465,(R Z7045 u104 104),Z2465,Z2465⟩,Z3262⟩,⟨⟨Z910,(R (R Z4853 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6310 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2677,Z7264,Z2677,Z2677⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),(R (R Z4897 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1837 36),(R (R Z6535 u34 34) u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u101 Z2729 101),(R Z7339 u77 77),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u85 Z1131 85),Z5193,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2217 u108 108),(R (R Z6721 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2896,Z7534,Z2896,Z2896⟩⟩,⟨⟨Z603,Z4444,Z603,Z603⟩,⟨(R Z1354 u94 94),Z5591,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2389,(R Z6923 u77 77),Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z7788,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4757 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1522 30),Z6042,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2563,(R (R Z7131 u34 34) u98 98),Z2563,Z2563⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z4962 u56 56),Z1005,Z1005⟩,⟨(R u101 Z1899 101),(R (R Z6556 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),(R (R Z7372 u77 77) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z3988 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1182,Z5345,Z1182,Z1182⟩,⟨(R u44 Z2235 44),(R Z6774 u77 77),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4544,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1390 91),Z5730,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,Z6977,Z2429,Z2429⟩,⟨Z3192,(R Z7814 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z809,(R (R Z4783 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1592 91),Z6112,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R Z7150 u104 104),Z2594,Z2594⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R Z5069 u56 56),Z1035,Z1035⟩,⟨(R u37 Z1973 37),Z6590,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2804,(R (R Z7447 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z500,(R (R Z4048 u8 8) u72 72),Z500,Z500⟩,⟨(R Z1223 u56 56),Z5428,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2304 101),(R (R Z6845 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4659 u56 56),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1426 91),(R Z5849 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,(R Z7010 u104 104),Z2445,Z2445⟩,Z3236⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4817 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1650,Z6198,Z1650,Z1650⟩,⟨Z2646,Z7234,Z2646,Z2646⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3810,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1095,(R Z5123 u56 56),Z1095,Z1095⟩,⟨Z2117,(R Z6616 u104 104),Z2117,Z2117⟩,⟨Z2841,(R Z7467 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1253 u72 72),Z5481,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2367,Z6889,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7764 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z733,(R Z4715 u56 56),Z733,Z733⟩,⟨(R u30 Z1506 30),(R (R Z5990 u34 34) u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7059 u77 77),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3267⟩,⟨⟨Z918,(R (R Z4858 u8 8) u72 72),Z918,Z918⟩,⟨Z1782,(R Z6320 u104 104),Z1782,Z1782⟩,⟨Z2684,(R Z7269 u104 104),Z2684,Z2684⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,(R (R Z4876 u8 8) u72 72),Z925,Z925⟩,⟨(R Z1814 u100 100),(R Z6370 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2695,Z7285,Z2695,Z2695⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R u30 Z1110 30),Z5140,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2162,(R Z6621 u104 104),Z2162,Z2162⟩,⟨Z2854,Z7503,Z2854,Z2854⟩⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5492,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2373,(R Z6901 u77 77),Z2373,Z2373⟩,⟨Z3091,(R Z7770 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z749,Z4732,Z749,Z749⟩,⟨(R u30 Z1511 30),(R Z5998 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u57 Z2490 57),(R Z7074 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),(R (R Z4902 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1883 37),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z7358 u34 34) u77 77) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3875,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1147 u94 94),Z5221,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2224 44),(R Z6740 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2909 u104 104),(R Z7544 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z614 u108 108),Z4472,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1378 91),(R Z5604 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,(R Z6931 u77 77),Z2404,Z2404⟩,⟨(R u121 Z3143 121),Z7796,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z793,(R (R Z4765 u8 8) u72 72),Z793,Z793⟩,⟨(R u27 Z1560 27),Z6066,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2571,(R (R Z7136 u34 34) u98 98),Z2571,Z2571⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z5025 u56 56),Z1019,Z1019⟩,⟨(R u101 Z1941 101),(R (R Z6562 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2792,(R Z7383 u77 77),Z2792,Z2792⟩⟩,⟨⟨Z481,(R (R Z4004 u8 8) u72 72),Z481,Z481⟩,⟨(R u85 Z1188 85),Z5371,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6796 u34 34) u98 98),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2940 121),(R Z7663 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4607 u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1395 27),(R Z5748 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2434,(R (R Z6996 u34 34) u98 98),Z2434,Z2434⟩,⟨(R Z3206 u94 94),Z7836,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z822,(R (R (R Z4795 u8 8) u56 56) u72 72),Z822,Z822⟩,⟨(R u30 Z1608 30),Z6134,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2621,(R Z7179 u77 77),Z2621,Z2621⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3755,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1040,(R Z5084 u56 56),Z1040,Z1040⟩,⟨(R u101 Z1998 101),Z6599,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2827 u56 56),(R (R Z7452 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z508,Z4120,Z508,Z508⟩,⟨Z1232,Z5441,Z1232,Z1232⟩,⟨(R Z2325 u77 77),Z6851,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2977 121),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨Z1446,(R Z5869 u56 56),Z1446,Z1446⟩,⟨Z2450,(R Z7015 u104 104),Z2450,Z2450⟩,Z3247⟩,⟨⟨Z898,(R (R (R Z4834 u8 8) u56 56) u72 72),Z898,Z898⟩,⟨(R Z1655 u94 94),(R Z6258 u77 77),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2656,(R (R Z7253 u34 34) u98 98),Z2656,Z2656⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,(R (R (R Z4885 u8 8) u56 56) u72 72),Z929,Z929⟩,⟨(R u36 Z1824 36),Z6394,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2699 u100 100),(R (R Z7299 u77 77) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1114,(R Z5161 u56 56),Z1114,Z1114⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6625 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2858,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u44 Z580 44),(R Z4356 u56 56),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1307,(R Z5504 u56 56),Z1307,Z1307⟩,⟨Z2378,(R Z6909 u104 104),Z2378,Z2378⟩,⟨(R Z3101 u108 108),(R Z7774 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z759,(R (R Z4740 u8 8) u72 72),Z759,Z759⟩,⟨(R u30 Z1515 30),Z6014,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2525 121),(R Z7110 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z4912,Z985,Z985⟩,⟨(R u101 Z1890 101),(R (R Z6548 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,(R Z7364 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1168,(R Z5303 u56 56),Z1168,Z1168⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6752,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2916 57),Z7559,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z640,Z4508,Z640,Z640⟩,⟨(R u91 Z1382 91),(R Z5639 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,Z6940,Z2414,Z2414⟩,⟨Z3158,(R Z7806 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z800,(R (R Z4771 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1572 27),Z6078,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,Z7142,Z2582,Z2582⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R Z5038 u56 56),Z1027,Z1027⟩,⟨(R u37 Z1960 37),(R (R Z6568 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2796,(R Z7392 u77 77),Z2796,Z2796⟩⟩,⟨⟨Z485,(R (R Z4028 u8 8) u72 72),Z485,Z485⟩,⟨Z1194,(R Z5404 u56 56),Z1194,Z1194⟩,⟨Z2276,(R (R Z6819 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2944 121),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4624,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1401 27),Z5799,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,(R (R Z7000 u34 34) u98 98),Z2438,Z2438⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z827 u72 72),(R (R Z4802 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1621 30),Z6154,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2630,(R (R Z7192 u34 34) u98 98),Z2630,Z2630⟩,Z3357⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3778,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1072 85),Z5091,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6607 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z7458,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z512,(R Z4239 u56 56),Z512,Z512⟩,⟨Z1240,(R Z5460 u56 56),Z1240,Z1240⟩,⟨(R Z2353 u38 38),Z6855,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7757 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4692,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R Z1473 u21 21),Z5958,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2454 44),Z7027,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3258⟩,⟨⟨Z906,(R (R (R Z4845 u8 8) u56 56) u72 72),Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6286 u77 77),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2663 36),Z7260,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3515,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,(R (R (R Z4890 u8 8) u56 56) u72 72),Z933,Z933⟩,⟨(R u36 Z1828 36),Z6470,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u37 Z2708 37),(R (R Z7312 u77 77) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3833,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),(R Z5183 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2207,Z6670,Z2207,Z2207⟩,⟨Z2890,(R (R Z7528 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z593,Z4412,Z593,Z593⟩,⟨Z1347,Z5508,Z1347,Z1347⟩,⟨Z2382,(R Z6917 u77 77),Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7785,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4753 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1519 30),Z6035,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2548,Z7116,Z2548,Z2548⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,Z4955,Z1000,Z1000⟩,⟨(R u101 Z1895 101),(R (R Z6553 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7368 u77 77),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3976 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1177 85),Z5316,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R Z6769 u34 34) u77 77) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2932 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z4528,Z671,Z671⟩,⟨(R u91 Z1387 91),(R Z5659 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,Z6956,Z2421,Z2421⟩,⟨(R u30 Z3178 30),(R Z7810 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z804,(R (R Z4776 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1586 91),Z6090,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u98 98),(R Z7147 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3743,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5060,Z1031,Z1031⟩,⟨(R u37 Z1970 37),Z6580,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2801,(R Z7426 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z495,(R (R (R Z4036 u8 8) u56 56) u72 72),Z495,Z495⟩,⟨Z1206,(R Z5413 u56 56),Z1206,Z1206⟩,⟨(R u37 Z2290 37),(R (R Z6842 u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2950 57),(R (R Z7738 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4644,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1423 91),(R Z5843 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2442 44),Z7006,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3232⟩,⟨⟨(R u65 Z859 65),(R (R Z4810 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,(R (R Z6193 u34 34) u98 98),Z1641,Z1641⟩,⟨Z2642,(R Z7207 u104 104),Z2642,Z2642⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3787,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5099,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R Z6611 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2837,(R Z7463 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1250 u72 72),(R Z5477 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2362,(R Z6860 u104 104),Z2362,Z2362⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7761 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z728,(R Z4711 u56 56),Z728,Z728⟩,⟨(R u30 Z1503 30),Z5974,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2471,Z7049,Z2471,Z2471⟩,Z3263⟩,⟨⟨Z911,(R (R (R Z4855 u8 8) u56 56) u72 72),Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6311 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2678,(R Z7266 u104 104),Z2678,Z2678⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z6536 u34 34) u98 98),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u101 Z2732 101),(R (R (R Z7353 u34 34) u77 77) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3859,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1133,Z5206,Z1133,Z1133⟩,⟨(R Z2219 u108 108),Z6722,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2898,Z7536,Z2898,Z2898⟩⟩,⟨⟨Z605,(R Z4456 u56 56),Z605,Z605⟩,⟨(R Z1355 u94 94),Z5592,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2392,(R (R Z6924 u77 77) u104 104),Z2392,Z2392⟩,⟨(R u121 Z3136 121),Z7789,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4759 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1524 30),(R (R Z6061 u34 34) u98 98),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2564 u34 34),(R (R Z7132 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z4963,Z1008,Z1008⟩,⟨(R u101 Z1901 101),(R (R Z6557 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7373 u77 77) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z459,(R (R Z3992 u8 8) u72 72),Z459,Z459⟩,⟨Z1183,Z5349,Z1183,Z1183⟩,⟨(R u44 Z2236 44),(R Z6775 u77 77),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),(R (R Z7651 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,Z4548,Z675,Z675⟩,⟨(R u91 Z1391 91),(R Z5734 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,Z6978,Z2430,Z2430⟩,⟨Z3195,(R Z7815 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z810,(R (R Z4784 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1596 91),Z6114,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R Z7151 u104 104),Z2600,Z2600⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z5071,Z1036,Z1036⟩,⟨(R u37 Z1974 37),Z6592,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2805,(R (R Z7448 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,⟨(R (R Z1224 u8 8) u56 56),Z5431,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),(R (R Z6846 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4660 u56 56),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1427 91),Z5854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2446 44),(R Z7011 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3239⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1651,Z6210,Z1651,Z1651⟩,⟨Z2647,(R (R Z7248 u34 34) u98 98),Z2647,Z2647⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3811,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u30 Z1106 30),Z5125,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u44 Z2118 44),(R Z6617 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2842,Z7474,Z2842,Z2842⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1254,(R Z5484 u56 56),Z1254,Z1254⟩,⟨Z2368,(R (R Z6891 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7765 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z734,(R Z4716 u56 56),Z734,Z734⟩,⟨(R u30 Z1507 30),(R (R Z5991 u34 34) u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2485 u104 104),(R (R Z7060 u77 77) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3268⟩,⟨⟨Z920,(R (R Z4868 u8 8) u72 72),Z920,Z920⟩,⟨Z1791,Z6338,Z1791,Z1791⟩,⟨Z2686,(R Z7270 u104 104),Z2686,Z2686⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34373 ok34373)
