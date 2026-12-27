import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s44119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 9297933715856727310360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 1112497970349654048) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 8781713105571002810380) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11745353863) (lf 3244331) (lf 11745353863) (lf 11745353863)) (node (lf 7315267629) (lf 9372062967922403770396) (lf 7315267629) (lf 7315267629)) (node (lf 15302557896) (lf 1112511166368432188) (lf 15302557896) (lf 15302557896)) (node (lf 126459139653800) (lf 7305757417884556427296) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10805780617) (lf 3318163) (lf 10805780617) (lf 10805780617)) (node (lf 797232803100295312) (lf 8265006135112823734324) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804051) (lf 5903651732698609958920) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 8117414165925346115632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829787) (lf 756690508969213980) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 1071955126732570632) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 9445795890026731372552) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 1153042459476590672) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483101701) (lf 1157564758855778496) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631073957) (lf 8265105198911463276568) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12819226783) (lf 1112485875990003748) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 8117306067439661121562) (lf 1876069) (lf 1876069))) (node (node (lf 792721505079361672) (lf 3424567) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 59927477723149) (lf 7084387486198430908456) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 1112518863621029958) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 1071944679627030560) (lf 1941613) (lf 1941613))) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716799950966136882) (lf 9371954901322555981888) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108003719927611542) (lf 8117288043145546956808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 8191345257408394657840) (lf 2007157) (lf 2007157))) (node (node (lf 35736342749213) (lf 810742500590780460) (lf 35736342749213) (lf 35736342749213)) (node (lf 1126004372998078618) (lf 891789696731340812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938719) (lf 7305631306099873546252) (lf 52232909938719) (lf 52232909938719)) (lf 139104664527069))) (node (node (node (lf 9740061028098481635332) (lf 3326217) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 6420241642551826022428) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268019740704) (lf 846775148047990832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2007269) (lf 9445579727140221845530) (lf 2007269) (lf 2007269))) (node (node (lf 14295474329) (lf 3522881) (lf 14295474329) (lf 14295474329)) (node (lf 8707709976289488437388) (lf 900818893063749676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810637) (lf 129750358917200) (lf 1810637) (lf 1810637)) (node (lf 1135037413930401964) (lf 8191147092427720228900) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51131384602653) (lf 3219847) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 9298194964217533874272) (lf 1515687) (lf 1515687)) (node (lf 1549304248956256280) (lf 792708306576998408) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 991351) (lf 990895278289190972) (lf 991351) (lf 991351))) (node (node (lf 88521357598865) (lf 963872584503050298) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311901) (lf 1071933685114978316) (lf 68723839311901) (lf 68723839311901)) (node (lf 122610245099679) (lf 6936768482219049484300) (lf 122610245099679) (lf 122610245099679)) (lf 141304358985951))) (node (node (node (lf 147336437276676) (lf 3440927) (lf 147336437276676) (lf 147336437276676)) (node (lf 101716705222793) (lf 8264979100320919928860) (lf 101716705222793) (lf 101716705222793)) (node (lf 7121298999747529801888) (lf 1153019922709741616) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 6936714450018637217824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14429659287) (lf 3244369) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 8265096202707324796972) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 1071986461069115443) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 9445624768634053771300) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 121506840682637) (lf 1008892084880957468) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639541) (lf 846775145363636232) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 8707754990291166740488) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 999907975236288582) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671490523280) (lf 6198808653873847435288) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021021) (lf 84670381948954) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338081) (lf 8117459182130410602508) (lf 6510338081) (lf 6510338081)) (lf 8658083965)))) (node (node (node (node (lf 155655) (lf 141304359002337) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 900818891721572376) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 135800424103968) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564941984) (lf 6493974574551758274586) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 113261375897744) (lf 3359023) (lf 113261375897744) (lf 113261375897744)) (node (lf 4094009357) (lf 9371720695450234617886) (lf 4094009357) (lf 4094009357)) (node (lf 12027664488512300269574) (lf 1112518862949941308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 8707709967489032486944) (lf 1925227) (lf 1925227))) (node (node (lf 828750302635278472) (lf 3391845) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 9298167918430513791028) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 7305604282303086018568) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 9445579739234849751088) (lf 2007251) (lf 2007251))) (node (node (lf 12819112095) (lf 109961632940060) (lf 12819112095) (lf 12819112095)) (node (lf 4094124059) (lf 1112473779751305228) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717661) (lf 6493947545257412608012) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419772) (lf 1071986461069115472) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617319431) (lf 3227907) (lf 2617319431) (lf 2617319431)) (node (lf 6912598055) (lf 9371954879332323426328) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 98417297195044) (lf 1581121) (lf 1581121)) (node (lf 1603340847750594596) (lf 7305703371390492999706) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 1237139) (lf 3473723) (lf 1237139) (lf 1237139)) (node (lf 103915728511117) (lf 9150539916047970631720) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 1112519963132674118) (lf 876623) (lf 876623)) (node (lf 8389501029) (lf 8781641058972081029152) (lf 8389501029) (lf 8389501029))) (node (node (lf 981886983952629915) (lf 3391859) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685090997) (lf 1008923977697722454) (lf 12685090997) (lf 12685090997)) (node (lf 8120885333) (lf 9445453616455050592264) (lf 8120885333) (lf 8120885333)) (node (lf 7852564565) (lf 8707863098672456384560) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 954857688666898476) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 76971183071244) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 8707583855704349605900) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345131228))) (node (node (node (lf 1188972293469052934) (lf 3260685) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318121824421) (lf 900814493943431196) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 891811144321777712) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079461) (lf 8707755000186771390490) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 116558702772370) (lf 3227975) (lf 116558702772370) (lf 116558702772370)) (node (lf 7449485359) (lf 8264979109117012951084) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 140749501890640) (lf 14832738445) (lf 14832738445)) (node (lf 7449960551) (lf 7305757420083579682852) (lf 7449960551) (lf 7449960551))) (node (node (lf 103914654638235) (lf 3441021) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 9372081032898448162936) (lf 1466535) (lf 1466535)) (node (lf 8255152219) (lf 8781442887394336833544) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 1153024867290447932) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454623) (lf 1026926277821235264) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570745373) (lf 720660606197432346) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265145767599913156766) (lf 8191147079233580695564) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358756543))) (node (node (node (lf 95118293082253) (lf 3244321) (lf 95118293082253) (lf 95118293082253)) (node (lf 6789194545579406164104) (lf 8412580074508629049372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933327044768) (lf 891816092325429308) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16711999717) (lf 8191093047033168429088) (lf 16711999717) (lf 16711999717))) (node (node (lf 14429708439) (lf 3227993) (lf 14429708439) (lf 14429708439)) (node (lf 4362477609) (lf 8412724198492798189612) (lf 4362477609) (lf 4362477609)) (node (lf 184724396580942) (lf 5682227753418909384712) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449976913) (lf 1071946878650286116) (lf 7449976913) (lf 7449976913))) (node (node (lf 14832607389) (lf 123158724870211) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 891787500996575240) (lf 3825541145) (lf 3825541145)) (node (lf 53332555816989) (lf 999873890375827464) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8191345269503022563398) (lf 16980599003) (lf 16980599003))) (node (node (lf 811043) (lf 900805697581842456) (lf 811043) (lf 811043)) (node (lf 139101174472877) (lf 1112518860668239898) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 9445624755439914237964) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)))) (node (node (node (node (lf 548883) (lf 141304358772929) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 96114251527134608856825886) (lf 1062947929088426016) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 8117288053041151606810) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456909) (lf 3309873) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 9150593953745941037086) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 108857020432435) (lf 127008023044231) (lf 127008023044231)) (node (lf 876643) (lf 8117459193125526880288) (lf 876643) (lf 876643))) (node (node (lf 32437673615379) (lf 3424615) (lf 32437673615379) (lf 32437673615379)) (node (lf 417811) (lf 9298023806540972556346) (lf 417811) (lf 417811)) (node (lf 6376054855) (lf 8707556831907562078216) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 8707755012281399296048) (lf 2023603) (lf 2023603))) (node (node (lf 12819095707) (lf 774706006990356510) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 1112477078286237708) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344028) (lf 8117261023746805940236) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067180221) (lf 8781650099156684619868) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 7084261378811794538524) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 999897534573559844) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876195) (lf 8707655920994969059354) (lf 1876195) (lf 1876195))) (node (node (lf 14161207443) (lf 3277117) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884133) (lf 9150593959243499175976) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486246157188972610) (lf 120954265763920) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639781) (lf 9445732852826087604256) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143888236557) (lf 3195253) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702859460773) (lf 9150548947436481200212) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885273) (lf 738665111048454152) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 9445795912016963928112) (lf 16712114389) (lf 16712114389))) (node (node (lf 53330676293657) (lf 1135001673762045996) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 990890333708189708) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 6936714439023520940044) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9335178535360133824700))) (node (node (node (lf 92919001391241) (lf 3391763) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653543) (lf 9297933718055750565916) (lf 11879653543) (lf 11879653543)) (node (lf 141300197728441) (lf 135801497845808) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029808365639) (lf 1062934181703188506) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 131403519221927) (lf 8265006130714777223212) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376005711) (lf 1112518865097424988) (lf 6376005711) (lf 6376005711)) (node (lf 7449731119) (lf 8707709969688055742500) (lf 7449731119) (lf 7449731119))) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (node (lf 2023615) (lf 806229004821676040) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 8117414143935113560072) (lf 8255135771) (lf 8255135771)) (node (lf 2039929) (lf 9445723861019995635772) (lf 2039929) (lf 2039929))) (node (node (lf 123705863905425) (lf 123158725263456) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714830349899516968988) (lf 806234503587856410) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 7305757406889440149516) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943))) (node (node (node (lf 112161729937549) (lf 3195173) (lf 112161729937549) (lf 112161729937549)) (node (lf 1342130966160048162) (lf 1117002669220626460) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 811075) (lf 103366106153020) (lf 811075) (lf 811075)) (node (lf 16711999657) (lf 6936768493214165762080) (lf 16711999657) (lf 16711999657))) (node (node (lf 18143619768329) (lf 3244381) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 9371954890327439704108) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 6936606350433440595976) (lf 14698602707) (lf 14698602707)) (node (lf 7449747505) (lf 8781641061171104284708) (lf 7449747505) (lf 7449747505))) (node (node (lf 18144022454295) (lf 810731505474502680) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622761) (lf 74774777298952) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 8191345235418162102280) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816699) (lf 8707863110767084290118) (lf 17114816699) (lf 17114816699))) (node (node (lf 1017911383462019235) (lf 8264852997332330070040) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905906333) (lf 1112479278651703328) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332555735073) (lf 1071933684510752780) (lf 53332555735073) (lf 53332555735073)) (lf 70927023611969)))) (node (node (node (node (lf 1335431) (lf 1157564759124410592) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1117002668952191000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 1112519960582537248) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 6493992588950267789338) (lf 15772475619) (lf 15772475619))) (node (node (lf 88520417976457) (lf 3473717) (lf 88520417976457) (lf 88520417976457)) (node (lf 59926672416781) (lf 900814494748737576) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789254) (lf 990900781685899334) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846266603) (lf 9445624766435030515744) (lf 16846266603) (lf 16846266603))) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466515) (lf 8265105220901695832128) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 6493974564656153624584) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 999895880608383024) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 783718703803252776) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844221082) (lf 806241099718197260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 9445426597056309575692) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 9445804952201567518828) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 9371657643955939688476) (lf 15503581351) (lf 15503581351)) (node (lf 70922862469153) (lf 1112518861339328548) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789605) (lf 846761397710192666) (lf 15369789605) (lf 15369789605))) (node (node (lf 14295441555) (lf 3350935) (lf 14295441555) (lf 14295441555)) (node (lf 1062952877965025444) (lf 9372080988917983051816) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 122053777408080) (lf 1794255) (lf 1794255)) (node (lf 139104127393965) (lf 6936768495413189017636) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129237069837) (lf 3424633) (lf 51129237069837) (lf 51129237069837)) (node (lf 466983) (lf 9150593984532266614870) (lf 466983) (lf 466983)) (node (lf 8120967193) (lf 8781388844198808289288) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 8191246184813662093372) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756967207516225564) (lf 864790094165835828) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221977629) (lf 1062947927746248716) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 8191093036038052151308) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634747998))) (node (node (node (lf 900803498022609030) (lf 3277083) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879653541) (lf 8264952078723155656732) (lf 11879653541) (lf 11879653541)) (node (lf 106115288670369) (lf 1062947930162167856) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 8781641055673546145818) (lf 15504007367) (lf 15504007367))) (node (node (lf 5838725143) (lf 3293515) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 9371810775139363586092) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1112519964609069148) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 8117459195324550135844) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10805813389) (lf 98965710725172) (lf 10805813389) (lf 10805813389)) (node (lf 9076653869361316282518) (lf 806234502379896840) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 9445579717244617195528) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 8781713131959281877052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8264866511433774596240) (lf 1135030261064368224) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399665325) (lf 891811142845382682) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 8707709956493916209164) (lf 70925010329693) (lf 70925010329693)) (lf 9445881518900173848766))) (node (node (node (lf 11745239175) (lf 3375401) (lf 11745239175) (lf 11745239175)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 15369674957) (lf 1112510066856788028) (lf 15369674957) (lf 15369674957)) (node (lf 15369576617) (lf 8191147090228696973344) (lf 15369576617) (lf 15369576617))) (node (node (lf 3825410057) (lf 3162463) (lf 3825410057) (lf 3825410057)) (node (lf 97318390276241) (lf 9298167915131978907694) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 8190984947447971807240) (lf 1744981) (lf 1744981)) (node (lf 8657707057) (lf 8781713118765142343716) (lf 8657707057) (lf 8657707057))) (node (node (lf 10551816850933027127318) (lf 954846693550620696) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12953526425) (lf 999897532694511624) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 8707863076682223829000) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 9445795924111591833670) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 7822194189957278826520) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 1112492472791433248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838113) (lf 8781641047976964751372) (lf 8657838113) (lf 8657838113)) (lf 8658067553))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608580) (lf 8264925054926368129048) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592303) (lf 87966299349024) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474209) (lf 9445795892225754628108) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 95668115996806) (lf 3260715) (lf 95668115996806) (lf 95668115996806)) (node (lf 4094009381) (lf 6862963501421172195358) (lf 4094009381) (lf 4094009381)) (node (lf 15302557900) (lf 1062952873400696883) (lf 15302557900) (lf 15302557900)) (node (lf 1117019166727536808) (lf 846764696245076000) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 12416458905) (lf 3342687) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544912) (lf 8412580087702768582708) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 6051225685288554807304) (lf 1745107) (lf 1745107)) (node (lf 2023669) (lf 8191201142220318539824) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282395) (lf 774704907478728732) (lf 105014166282395) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 1112519958971924488) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 9445804897225986129928) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 1062971565098647632) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 1157563659344150720) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 846775147242684452) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918501) (lf 8707601877799440515098) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1204243) (lf 3473719) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 8265006128515753967656) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646729) (lf 1071965570347876403) (lf 1646729) (lf 1646729)) (node (lf 7315742821) (lf 1153009474127659040) (lf 7315742821) (lf 7315742821))) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363716797751741530148) (lf 9298276011418640646208) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553853078) (lf 8191075019440519381000) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 8707854091473201627184) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528793629) (lf 837764098355052588) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548349) (lf 891811141905858572) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 720652911562194956) (lf 69825364418639) (lf 69825364418639)) (lf 139104664527037))) (node (node (node (lf 1188963496369373188) (lf 3178765) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26940786647049) (lf 6641602571436743295004) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 846773494955343920) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 891797393983979546) (lf 16443547813) (lf 16443547813))) (node (node (lf 14295670937) (lf 3547567) (lf 14295670937) (lf 14295670937)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 1941709) (lf 135805524607056) (lf 1941709) (lf 1941709)) (node (lf 9298226494919463764140) (lf 8707655926492527198244) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51131384569869) (lf 3375485) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 9298276029010826690656) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 8117360100739585015816) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 999902477678149692) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910169) (lf 1008908580776837178) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 1112519959240359948) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612319) (lf 7305703363693911605260) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985919))) (node (node (node (lf 147337511018500) (lf 3490079) (lf 147337511018500) (lf 147337511018500)) (node (lf 12416589993) (lf 9150422815860589019164) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595545776) (lf 1153018270221000752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 7305649331493499338784) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10671546515) (lf 3260753) (lf 10671546515) (lf 10671546515)) (node (lf 3288719401) (lf 9150539918246993887276) (lf 3288719401) (lf 3288719401)) (node (lf 1827023) (lf 1071986465699643500) (lf 1827023) (lf 1827023)) (node (lf 1144045712428351662) (lf 990882084149657636) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121508719763613) (lf 783720897659125804) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543145) (lf 1112492471180820488) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 8781541966586139164680) (lf 16846119067) (lf 16846119067)) (node (lf 8255135803) (lf 1062958370958999622) (lf 8255135803) (lf 8255135803))) (node (node (lf 1335331) (lf 6346382606463792283672) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 135800021450778) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329681) (lf 8191246158425383026700) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841377)))) (node (node (node (node (lf 286727) (lf 141304359002305) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 8264952076524132401176) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228243487) (lf 990890335050367008) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668512) (lf 6936696432321592819738) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 113261375897734) (lf 3440943) (lf 113261375897734) (lf 113261375897734)) (node (lf 7315365933) (lf 8264925058224903012382) (lf 7315365933) (lf 7315365933)) (node (lf 12027736546106338197510) (lf 1071960077420576828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 8781496943784004911136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 3457381) (lf 1269787) (lf 1269787)) (node (lf 434227) (lf 9371954894725486215220) (lf 434227) (lf 434227)) (node (lf 2007253) (lf 693629114774667272) (lf 2007253) (lf 2007253)) (node (lf 2007219) (lf 891809488611885104) (lf 2007219) (lf 2007219))) (node (node (lf 14966595743) (lf 963856091828633628) (lf 14966595743) (lf 14966595743)) (node (lf 4228341787) (lf 720652909616037900) (lf 4228341787) (lf 4228341787)) (node (lf 139103053652125) (lf 6936669403027247153164) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224768237) (lf 1153051255569743952) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 4764803079) (lf 4764803079)) (node (lf 11342766243) (lf 6198817663272125448220) (lf 11342766243) (lf 11342766243)) (node (lf 35738356162593) (lf 135800692539428) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105700) (lf 792718202181648410) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1269907) (lf 3522875) (lf 1269907) (lf 1269907)) (node (lf 130304812916909) (lf 8265105207707556298792) (lf 130304812916909) (lf 130304812916909)) (node (lf 745539) (lf 1153030368271532102) (lf 745539) (lf 745539)) (node (lf 7315693613) (lf 9445723845626832846880) (lf 7315693613) (lf 7315693613))) (node (node (lf 981886983818403986) (lf 3424627) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622757) (lf 1117010368754810966) (lf 12416622757) (lf 12416622757)) (node (lf 5839167513) (lf 6493992579054663139336) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 8781650074967428808752) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342732825) (lf 963864887921655852) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 98415686582284) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 8781370831999322030092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131196))) (node (node (node (lf 1188972293469052932) (lf 3293453) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 92919941079177) (lf 7822194192156302082076) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744801) (lf 891809491229130800) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676901) (lf 8781541976481743814682) (lf 15906676901) (lf 15906676901))) (node (node (lf 116560313385106) (lf 3260743) (lf 116560313385106) (lf 116560313385106)) (node (lf 7449600047) (lf 9297996777246626889772) (lf 7449600047) (lf 7449600047)) (node (lf 15906480269) (lf 140754065293392) (lf 15906480269) (lf 15906480269)) (node (lf 8523735147) (lf 846766895268331556) (lf 8523735147) (lf 8523735147))) (node (node (lf 121506840682651) (lf 3359103) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 108863664611398) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 9445525674049088651272) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 8191345264005464424508) (lf 2089207) (lf 2089207))) (node (node (lf 106113677893777) (lf 1135012668878323776) (lf 106113677893777) (lf 106113677893777)) (node (lf 95507501207548606221221916) (lf 806232304564568090) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194654) (lf 8707655913298387664908) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578824415))) (node (node (node (lf 112711552966797) (lf 3277089) (lf 112711552966797) (lf 112711552966797)) (node (lf 7181017123) (lf 9298023790048298139676) (lf 7181017123) (lf 7181017123)) (node (lf 9445602263833815416992) (lf 891816088298897468) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023753) (lf 8707601881097975398432) (lf 15504023753) (lf 15504023753))) (node (node (lf 14429642887) (lf 3277145) (lf 14429642887) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 8486511174787770613804) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586579) (lf 5903588682303826657288) (lf 6107586579) (lf 6107586579)) (node (lf 7449976881) (lf 1153011673150914596) (lf 7449976881) (lf 7449976881))) (node (node (lf 121508719730829) (lf 1144037459110920259) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639529) (lf 1112497968739041288) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 1062924286098538504) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 8707854103567829532742) (lf 16980598971) (lf 16980598971))) (node (node (lf 11208532131) (lf 8264843990133075312664) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 1071955127940530202) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 990868890010124300) (lf 8657838173) (lf 8657838173)) (lf 70927023808577)))) (node (node (node (node (lf 548899) (lf 141304224751809) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 9298023787849274884120) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 1112518861070893088) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 8707583863400931000346) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715081) (lf 3375413) (lf 10805715081) (lf 10805715081)) (node (lf 59926672416805) (lf 9298167906335885885470) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575865450695) (lf 108863664291910) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1007723) (lf 8191246169420499304480) (lf 1007723) (lf 1007723))) (node (node (lf 50029859659795) (lf 3178861) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482931) (lf 9298167921729048674362) (lf 1482931) (lf 1482931)) (node (lf 6376054807) (lf 8781343808202534502408) (lf 6376054807) (lf 6376054807)) (node (lf 2056419) (lf 8781541988576371720240) (lf 2056419) (lf 2056419))) (node (node (lf 14966579355) (lf 963857191340261406) (lf 14966579355) (lf 14966579355)) (node (lf 138001528627387) (lf 806234502648332300) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811278492) (lf 8191048000041778364428) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067049149) (lf 9445732885811436437596) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 11745419427) (lf 7895918118056491204636) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 1112511164757819428) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 8781442897289941483546) (lf 15369789605) (lf 15369789605))) (node (node (lf 14161240211) (lf 3309885) (lf 14161240211) (lf 14161240211)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695949) (lf 135804450734160) (lf 1695949) (lf 1695949)) (node (lf 130307900350637) (lf 8781713116566119088160) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 33537319477275) (lf 3252619) (lf 33537319477275) (lf 33537319477275)) (node (lf 16443220149) (lf 9150593983432754987092) (lf 16443220149) (lf 16443220149)) (node (lf 8120967253) (lf 8117306057544056471560) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 9445804919216218685488) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625612834976808796184) (lf 1144008873016803372) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064438813) (lf 1112510063635562508) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 7305649320498383061004) (lf 140202833862875) (lf 140202833862875)) (lf 9445872510601273245884))) (node (node (node (lf 110511187435657) (lf 3522835) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766217) (lf 9371720694350722990108) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 990890336124108848) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 1071941381092147226) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 8412580083304722071596) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 1071977664975962163) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 8781496945983028166692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914386186381) (lf 3506559) (lf 103914386186381) (lf 103914386186381)) (node (lf 1368215) (lf 1112473779482869768) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 8191201120230085984264) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070710259515448) (lf 8707863105269526151228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123708011454617) (lf 1008923973939626070) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 806241100657721370) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 846753701128798220) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334))) (node (node (node (lf 918828892453732493) (lf 3227941) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1342130966965370924) (lf 9298113862040845713436) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295867593) (lf 103362079621180) (lf 14295867593) (lf 14295867593)) (node (lf 15503794345) (lf 7305703374689027883040) (lf 15503794345) (lf 15503794345))) (node (node (lf 1677910025) (lf 3277149) (lf 1677910025) (lf 1677910025)) (node (lf 97318524493969) (lf 9372062976718496792620) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134419) (lf 7305541231908302716936) (lf 14430134419) (lf 14430134419)) (node (lf 8657936465) (lf 9445723847825856102436) (lf 8657936465) (lf 8657936465))) (node (node (lf 34636831121435) (lf 837753103238774808) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622745) (lf 135798813491208) (lf 12416622745) (lf 12416622745)) (node (lf 12839366271999406669852) (lf 8707854069482969071624) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 8781650087062056714310) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 6862963498122637312024) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 806241101060374560) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313249) (lf 1152998479011381260) (lf 70925010313249) (lf 70925010313249)) (lf 8658067577)))) (node (node (node (node (lf 1335443) (lf 1157564759124410560) (lf 1335443) (lf 1335443)) (node (lf 1026915284316102818) (lf 7896161310237346398232) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325103) (lf 1153009474127421472) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 6936714446720102334490) (lf 15504007331) (lf 15504007331))) (node (node (lf 97316510998665) (lf 3522869) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538124849165) (lf 8264916056523206393896) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575865442438) (lf 1112510067527876678) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943843) (lf 990879885126402080) (lf 16040943843) (lf 16040943843))) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 8412724209487914467392) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 6936696422425988169736) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 1062946276331094064) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104918) (lf 837761899331797032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004373065261234) (lf 1112485874379390988) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 6051252709085342334988) (lf 53332690034775) (lf 53332690034775)) (lf 141304224653533))) (node (node (node (lf 13355901063) (lf 3227913) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 6346436651858344083484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96716463925156082222497824) (lf 1071955128611618852) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 8117414153830718210074) (lf 16443613413) (lf 16443613413))) (node (node (lf 12147990675) (lf 3375425) (lf 12147990675) (lf 12147990675)) (node (lf 1062946280693858444) (lf 9297942734051098345516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 135804584968272) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 7305703376888051138596) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 51131384569883) (lf 3449251) (lf 51131384569883) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 9371954913417183887446) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549291054145634328) (lf 9445471630853560107016) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 8707755018878469062716) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756967207516225560) (lf 1008905282241953844) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311925) (lf 1112518859728715788) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862863) (lf 8707601870102859120652) (lf 140202833862863) (lf 140202833862863)) (lf 115457138711704186634747966))) (node (node (node (lf 900812294115631238) (lf 3293467) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101716168319113) (lf 9297969746852769595420) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695665) (lf 1112518862144634928) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911047) (lf 8781650062872800903194) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268893331) (lf 3342667) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 1008916279237279788) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1153042462899437660) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 8191246171619522560036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12684894365) (lf 105562780491840) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 1112479277041090568) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 891787498379329544) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 9445795918614033694780) (lf 2056315) (lf 2056315))) (node (node (lf 8265006124671624773784) (lf 1144037460319125600) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021045) (lf 1112497969947000858) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 8781496932788888633356) (lf 53332690051105) (lf 53332690051105)) (lf 9408965512754617893054))) (node (node (node (lf 13892722823) (lf 3408169) (lf 13892722823) (lf 13892722823)) (node (lf 3288703013) (lf 9298167905236374257692) (lf 3288703013) (lf 3288703013)) (node (lf 125358554317000) (lf 999902477677985843) (lf 125358554317000) (lf 125358554317000)) (node (lf 16711753897) (lf 8707655924293503942688) (lf 16711753897) (lf 16711753897))) (node (node (lf 10805780631) (lf 3211615) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766673) (lf 7084387492795500675124) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820755) (lf 8707493781512778776584) (lf 6241820755) (lf 6241820755)) (node (lf 1657395038999380016) (lf 9445804912619148918820) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 10551960982613844549654) (lf 1008889889079164952) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 16711688377) (lf 1112511162878771208) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 8781650052977196253192) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732019293) (lf 999920069864292432) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88253503491431971867082756) (lf 7895981166252251250712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 891800691847618592) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010214945) (lf 9445723834631716569100) (lf 70925010214945) (lf 70925010214945)) (lf 8658067521))))) (node (node (node (node (node (lf 286725) (lf 8657838145) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 6862999526919656341528) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592287) (lf 98417028759584) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 9445804899425009385484) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 113260302041222) (lf 3309867) (lf 113260302041222) (lf 113260302041222)) (node (lf 3020201997) (lf 7084324430306089467934) (lf 3020201997) (lf 3020201997)) (node (lf 1630279) (lf 1062952878165819452) (lf 1630279) (lf 1630279)) (node (lf 136354878521512) (lf 8117414157129253093408) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 12416393353) (lf 3514795) (lf 12416393353) (lf 12416393353)) (node (lf 864788446912512144) (lf 9298023803242437673012) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16443482325) (lf 6493947543058389352456) (lf 16443482325) (lf 16443482325)) (node (lf 2056437) (lf 8707709976285125509168) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326811) (lf 837755302262030364) (lf 122606352326811) (lf 122606352326811)) (node (lf 1531963) (lf 1153019920025387016) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 5903651734897633214476) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366077) (lf 1071978764487606352) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 9150593950447406153752) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 891811143516471332) (lf 17114325151) (lf 17114325151)) (node (lf 1603345246266892386) (lf 8781388854094412939290) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 7896161319033439420456) (lf 97318390243469) (lf 97318390243469)) (node (lf 647235) (lf 1071965574978715718) (lf 647235) (lf 647235)) (node (lf 8389501035) (lf 8191345248612301635616) (lf 8389501035) (lf 8389501035))) (node (node (lf 837756402579759250) (lf 3539313) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716799950764785700) (lf 9372062987713613070400) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798001593970114710) (lf 8707583853505326350344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8781641067768174051376) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342749209) (lf 864785696119324716) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 891789700019830796) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232641437727) (lf 8117288045344570212364) (lf 52232641437727) (lf 52232641437727)) (lf 139104664395965))) (node (node (node (lf 1188972292462395396) (lf 3195149) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31338833158153) (lf 6862963500321660567580) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421857) (lf 1112492473865175088) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876133) (lf 8117459189826991996954) (lf 1876133) (lf 1876133))) (node (node (lf 14295670941) (lf 3162439) (lf 14295670941) (lf 14295670941)) (node (lf 3288719399) (lf 9297969755648862617644) (lf 3288719399) (lf 3288719399)) (node (lf 1679501) (lf 130853897093200) (lf 1679501) (lf 1679501)) (node (lf 1135037413527748780) (lf 8781442902787499622436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (node (lf 2023609) (lf 9372063005305799114848) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 8191147077034557440008) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 1062952873400860732) (lf 974951) (lf 974951))) (node (node (lf 106113677910161) (lf 1135009370343440442) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570810925) (lf 1153019920293822476) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579551) (lf 792710505600253964) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647))) (node (node (node (lf 147337511141389) (lf 3178785) (lf 147337511141389) (lf 147337511141389)) (node (lf 11879653513) (lf 9297996768450533867548) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933595545760) (lf 1153057306105086000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 738678305187987488) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429642899) (lf 3293521) (lf 14429642899) (lf 14429642899)) (node (lf 4362477615) (lf 8265105209906579554348) (lf 4362477615) (lf 4362477615)) (node (lf 1958095) (lf 1153057310131617900) (lf 1958095) (lf 1958095)) (node (lf 9372022478413690945710) (lf 999889283538616356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12684861581) (lf 1008900880973979692) (lf 12684861581) (lf 12684861581)) (node (lf 4362543129) (lf 891787497708085256) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 9445624753240890982408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 1071965570347958342) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 6862891440528599253016) (lf 303139) (lf 303139)) (node (lf 139101174472885) (lf 999897533902471194) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332689952801) (lf 8707754992490189996044) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841345)))) (node (node (node (node (lf 548871) (lf 141304358969569) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 7084387477402337886232) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 1112510064977739808) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652128) (lf 7305631313796454940698) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 9731940489) (lf 3457327) (lf 9731940489) (lf 9731940489)) (node (lf 7315234829) (lf 8265006123018195828766) (lf 7315234829) (lf 7315234829)) (node (lf 12027736550504384708614) (lf 1153024870713393212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893035) (lf 9445579730438756728864) (lf 893035) (lf 893035))) (node (node (lf 32437539397651) (lf 3359079) (lf 32437539397651) (lf 32437539397651)) (node (lf 483379) (lf 8265006138411358617658) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 8117261021547782684680) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 8117459201921619902512) (lf 2056439) (lf 2056439))) (node (node (lf 122608365609119) (lf 1008892088102420508) (lf 122608365609119) (lf 122608365609119)) (node (lf 8254873627) (lf 806232303625043980) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976811344076) (lf 7305604284502109274124) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768221) (lf 1153052355081388112) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 11745435815) (lf 6346391615862070296604) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 990890335318802468) (lf 35738222010401) (lf 35738222010401)) (node (lf 1603345246266892324) (lf 8117360110635189665818) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 1728659) (lf 3178813) (lf 1728659) (lf 1728659)) (node (lf 130304007577741) (lf 9150548923247225389096) (lf 130304007577741) (lf 130304007577741)) (node (lf 876611) (lf 120952453726259) (lf 876611) (lf 876611)) (node (lf 8389500973) (lf 8707863089876363362336) (lf 8389500973) (lf 8389500973))) (node (node (lf 981886983952621714) (lf 3473779) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702591025317) (lf 1117015866312949856) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967255) (lf 6936714436824497684488) (lf 8120967255) (lf 8120967255)) (node (lf 112434676557187076642734132) (lf 9445732861622180626480) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 53328528777241) (lf 1008900884195442732) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 76973800554508) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186910) (lf 9445453618654073847820) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 9445872513900345000124))) (node (node (node (lf 84122371432583) (lf 3326221) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766245) (lf 8264916049926136627228) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171377) (lf 1112497971423395888) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547813) (lf 990876586591518746) (lf 16443547813) (lf 16443547813))) (node (node (lf 116560313417874) (lf 3293511) (lf 116560313417874) (lf 116560313417874)) (node (lf 11142328850567662002214) (lf 900825490133614636) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695823) (lf 999920075568562268) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 8117414159328276348964) (lf 8523735143) (lf 8523735143))) (node (node (lf 10537361549) (lf 3383707) (lf 10537361549) (lf 10537361549)) (node (lf 1564839) (lf 806221308240166920) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 7305757404690416893960) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 8707854098070271393852) (lf 2023655) (lf 2023655))) (node (node (lf 123705863938193) (lf 1144019868133081152) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899919622172) (lf 720660610760835098) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161129118) (lf 8781442889593360089100) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824383))) (node (node (node (lf 94568470151309) (lf 3293473) (lf 94568470151309) (lf 94568470151309)) (node (lf 7181131821) (lf 954873082634993692) (lf 7181131821) (lf 7181131821)) (node (lf 581699) (lf 1112497972228702268) (lf 581699) (lf 581699)) (node (lf 15504023721) (lf 8781388857392947822624) (lf 15504023721) (lf 15504023721))) (node (node (lf 7895918115861830975622) (lf 3178845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 9150593961442522431532) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 6051162634893771505672) (lf 14430150867) (lf 14430150867)) (node (lf 8657952849) (lf 8191345250811324891172) (lf 8657952849) (lf 8657952849))) (node (node (lf 8117414157133615939724) (lf 756688309945958424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120639513) (lf 74772159815688) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 1071931485487497224) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816747) (lf 8781641079862801956934) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235063971) (lf 6346391613663047041048) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 1112519960179884058) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321697) (lf 999876089399083020) (lf 6510321697) (lf 6510321697)) (lf 8658083937)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224555201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 963880281621315608) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1071944679626792992) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 8781370839695903424538) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456905) (lf 3391797) (lf 11879456905) (lf 11879456905)) (node (lf 33538393350157) (lf 9371954882630858309662) (lf 33538393350157) (lf 33538393350157)) (node (lf 963883583378350214) (lf 108859637760070) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040960235) (lf 8707755003485306273824) (lf 16040960235) (lf 16040960235))) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 9371954898024021098554) (lf 1532083) (lf 1532083)) (node (lf 5839052823) (lf 9445426594857286320136) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 9445624775231123537968) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592731) (lf 1008893187614048286) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001394393243) (lf 1112479277309526028) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 8707556834106585333772) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719085) (lf 8781713149551467921500) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 8264852999531353325596) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 1062939679261089828) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676963) (lf 9445525683944693301274) (lf 15906676963) (lf 15906676963))) (node (node (lf 10537345171) (lf 3326269) (lf 10537345171) (lf 10537345171)) (node (lf 130304812884109) (lf 9371954888128416448552) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794253) (lf 122052099571763) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 9445795903220870905888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129505521691) (lf 3375481) (lf 51129505521691) (lf 51129505521691)) (node (lf 16443154597) (lf 9371954912317672259668) (lf 16443154597) (lf 16443154597)) (node (lf 6510256153) (lf 8191093033839028895752) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 891816085681651772) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164884652056) (lf 1008901983707070510) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 999897532962947084) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195679) (lf 738667310071709708) (lf 123710025195679) (lf 123710025195679)) (lf 2089087))) (node (node (node (lf 110512261177481) (lf 3162395) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716705222821) (lf 6862999529118679597084) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 1112510066051481648) (lf 141300197728433) (lf 141300197728433)) (node (lf 13208400242012121219110) (lf 1153006175592775706) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2080563219) (lf 3244363) (lf 2080563219) (lf 2080563219)) (node (lf 131404458762415) (lf 9150449846254446313516) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 1071977669606621276) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 9445579732637779984420) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506572230797) (lf 3539327) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023591) (lf 806232303356608520) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 8707709954294892953608) (lf 14832853203) (lf 14832853203)) (node (lf 17249018101) (lf 8781650081564498575420) (lf 17249018101) (lf 17249018101))) (node (node (lf 123708011454609) (lf 1026943870007279712) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187741) (lf 1112485875318915098) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 8117414146134136815628) (lf 6510338141) (lf 6510338141)) (lf 9445881521099734106302))) (node (node (node (lf 112161730035853) (lf 3309861) (lf 112161730035853) (lf 112161730035853)) (node (lf 1342130966965354530) (lf 8265105201110486532124) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15369609417) (lf 135802303152188) (lf 15369609417) (lf 15369609417)) (node (lf 16711983305) (lf 792721500716531744) (lf 16711983305) (lf 16711983305))) (node (node (lf 31338296188937) (lf 3293533) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783057) (lf 8265006131814288850990) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698569875) (lf 630578719991365640) (lf 14698569875) (lf 14698569875)) (node (lf 8657936433) (lf 8707863092075386617892) (lf 8657936433) (lf 8657936433))) (node (node (lf 52229017165851) (lf 864774701003046936) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622837) (lf 990890333439754248) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726983196) (lf 8781641045777941495816) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846119099) (lf 9445732873716808532038) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894275619) (lf 7084324427007554584600) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401697964) (lf 1112485875721568288) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838161) (lf 8191345237617185357836) (lf 8657838161) (lf 8657838161)) (lf 70926889590881)))) (node (node (node (node (lf 10872832134) (lf 9482770506747171569856) (lf 10872832134) (lf 10872832134)) (node (lf 1026919682362613922) (lf 8265096191712208519192) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12819325087) (lf 1153019921635999776) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 7305649328194964455450) (lf 15772442787) (lf 15772442787))) (node (node (lf 97317584773261) (lf 3359031) (lf 97317584773261) (lf 97317584773261)) (node (lf 59927477723173) (lf 9297933724652820332584) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646791) (lf 999907980940656710) (lf 1646791) (lf 1646791)) (node (lf 16846282987) (lf 999887084515360800) (lf 16846282987) (lf 16846282987))) (node (node (lf 10404369013426501156891) (lf 3375473) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782372) (lf 9150593972437638709312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1108007568553951430) (lf 7305631303900850290696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 1071953475720052784) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 864783497096069160) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 846775145632071692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 6493974566855176880140) (lf 69825498701911) (lf 69825498701911)) (lf 141304224653501))) (node (node (node (lf 13356032135) (lf 3260681) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 1153019921904435236) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941733) (lf 8707709964190497603610) (lf 1941733) (lf 1941733))) (node (node (lf 14295474323) (lf 3408193) (lf 14295474323) (lf 14295474323)) (node (lf 1062952877965025420) (lf 6862999537914772619308) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 129749620490291) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 792723699739787300) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537319477261) (lf 3539321) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 9150612004428334268512) (lf 1515699) (lf 1515699)) (node (lf 12691900407449786155032) (lf 6936768480020026228744) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16443547829) (lf 8781541995173441486908) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516209176) (lf 1135006071808557108) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221912093) (lf 1071933684510515212) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 8781388846397831544844) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711701987074490430))) (node (node (node (lf 900812294652502150) (lf 3326235) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416524453) (lf 7084387479601361141788) (lf 12416524453) (lf 12416524453)) (node (lf 141300197695649) (lf 1071955129416925232) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040911015) (lf 8781713113267584204826) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671562903) (lf 3178833) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176731410598) (lf 1135017068803883052) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 1112518865231642718) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 8707755005684329529380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832378013) (lf 774704902311346204) (lf 14832378013) (lf 14832378013)) (node (lf 4362543157) (lf 806241099449761800) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 8117459179931387346952) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 9445804925813288452156) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624773776) (lf 1144050654458658936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399599773) (lf 84667764465690) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338129) (lf 9445579719443640451084) (lf 6510338129) (lf 6510338129)) (lf 2105473))) (node (node (node (lf 11745353873) (lf 3162411) (lf 11745353873) (lf 11745353873)) (node (lf 4094042157) (lf 9371954881531346681884) (lf 4094042157) (lf 4094042157)) (node (lf 14228750536) (lf 999902483382517820) (lf 14228750536) (lf 14228750536)) (node (lf 136354878750920) (lf 8781442900588476366880) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10268893321) (lf 3244383) (lf 10268893321) (lf 10268893321)) (node (lf 106114751733905) (lf 8264979113515059462196) (lf 106114751733905) (lf 106114751733905)) (node (lf 7852499029) (lf 8781280757807751200776) (lf 7852499029) (lf 7852499029)) (node (lf 1657395038999150640) (lf 7305757426680649449520) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 10551960982613777399830) (lf 1116976280136253464) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416524441) (lf 1062947927477813256) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 9445732839631948070920) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 1062970465587003472) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274414894044227608610) (lf 8264916047727113371672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808193998979228) (lf 891811143248035872) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 8707863078881247084556) (lf 141302345490653) (lf 141302345490653)) (lf 70926889394241))))) (node (node (node (node (node (lf 548869) (lf 141304359002361) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 7084360455804573614104) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 87968916832288) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 6051252716781923729434) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 113261375783046) (lf 3326251) (lf 113261375783046) (lf 113261375783046)) (node (lf 7315234853) (lf 9297933719155262193694) (lf 7315234853) (lf 7315234853)) (node (lf 12027736550504854511682) (lf 1062952874139287612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136354744303784) (lf 8191201133424225517600) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 101715631349897) (lf 3375461) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446778294416) (lf 8412724202890844700724) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1810645) (lf 6936669400828223897608) (lf 1810645) (lf 1810645)) (node (lf 2007267) (lf 8781496952580097933360) (lf 2007267) (lf 2007267))) (node (node (lf 10805829783) (lf 864776900026302492) (lf 10805829783) (lf 10805829783)) (node (lf 4228358203) (lf 806229005090111500) (lf 4228358203) (lf 4228358203)) (node (lf 121510330736797) (lf 6051225687487578062860) (lf 121510330736797) (lf 121510330736797)) (node (lf 68726792364093) (lf 1153043558988234832) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1543577607) (lf 3195139) (lf 1543577607) (lf 1543577607)) (node (lf 6912548903) (lf 9298167903037351002136) (lf 6912548903) (lf 6912548903)) (node (lf 9371810785588751483038) (lf 1112497970618089508) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418382426148) (lf 6936768489915630878746) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10109185075051814371347) (lf 3391803) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 130304007577765) (lf 8265096200508301541416) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 1071965570952183878) (lf 745551) (lf 745551)) (node (lf 68726792478765) (lf 8707854082677108604960) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 9372081002112122585152) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 8781370829800298774536) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 9445723854422925869104) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 109962706681900) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 1112497969007476748) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364353055) (lf 8191075021639542636556) (lf 69825364353055) (lf 69825364353055)) (lf 139104127525053))) (node (node (node (lf 9740061028098481635332) (lf 3244301) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724719606218145828) (lf 7084324429206577840156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691323553) (lf 891809487940640816) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 8191246166121964421146) (lf 16443613413) (lf 16443613413))) (node (node (lf 98966516727954) (lf 3211591) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228259887) (lf 7084387488397454164012) (lf 4228259887) (lf 4228259887)) (node (lf 15906611405) (lf 135805658841168) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 9445525689442251440164) (lf 1957999) (lf 1957999))) (node (node (lf 88521223397517) (lf 3416479) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 9372081019704308629600) (lf 1564851) (lf 1564851)) (node (lf 6241869907) (lf 8707655911099364409352) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 1071960072789819452) (lf 974935) (lf 974935))) (node (node (lf 123705863954577) (lf 1008911879311720512) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570810909) (lf 1153057303689166860) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 8117360102938608271372) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887615))) (node (node (node (lf 1206988891270258692) (lf 3211553) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12416524425) (lf 8265006121918684200988) (lf 12416524425) (lf 12416524425)) (node (lf 9445602264933595480224) (lf 891816085010481203) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 8117306070738196004896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546503) (lf 3342673) (lf 10671546503) (lf 10671546503)) (node (lf 3288703017) (lf 9150548925446248644652) (lf 3288703017) (lf 3288703017)) (node (lf 6510223439) (lf 1153052358504087662) (lf 6510223439) (lf 6510223439)) (node (lf 8657952877) (lf 1062939679261327396) (lf 8657952877) (lf 8657952877))) (node (node (lf 14832345229) (lf 1008911876090257472) (lf 14832345229) (lf 14832345229)) (node (lf 8120705081) (lf 891811141637423112) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 990866690986868744) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1153030364848586822) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 106115557073053) (lf 1062947928685772826) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329633) (lf 8781541968785162420236) (lf 70925010329633) (lf 70925010329633)) (lf 8658083961)))) (node (node (node (node (lf 286739) (lf 141304358969537) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 8412553050711841521688) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 999897534305124384) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 720660608143589402) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715085) (lf 3178801) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350181) (lf 963880282023968798) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768159698950) (lf 1153057306910392380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909419) (lf 891800692518862880) (lf 909419) (lf 909419))) (node (node (lf 50031738724379) (lf 3408231) (lf 50031738724379) (lf 50031738724379)) (node (lf 417827) (lf 8412580091001303466042) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 8191047997842755108872) (lf 5839151175) (lf 5839151175)) (node (lf 2023651) (lf 8191246178216592326704) (lf 2023651) (lf 2023651))) (node (node (lf 10671579287) (lf 1134992877669023772) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 720652914179440652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 693631313797922828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768189) (lf 8707863122861712195676) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 10134560903) (lf 10134560903)) (node (lf 11342766215) (lf 6641539521041959993372) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 1112510065246175268) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676963) (lf 8191147086930162090010) (lf 15906676963) (lf 15906676963))) (node (node (lf 10403111059) (lf 3195197) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 8412724196293774934056) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 120958292295760) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 8781650066171335786528) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (node (lf 12685058213) (lf 8265105231896812109908) (lf 12685058213) (lf 12685058213)) (node (lf 6510272537) (lf 7305649318299359805448) (lf 6510272537) (lf 6510272537)) (node (lf 16980582645) (lf 8781713125362212110384) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293661) (lf 1026915282704957484) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 135799081926668) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 6493992581253686394892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513899808129212))) (node (node (node (lf 110510650499207) (lf 3358995) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824393) (lf 9150359765465805717532) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 98418102501424) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 999883785980477466) (lf 1892455) (lf 1892455))) (node (node (lf 116560313417880) (lf 3342663) (lf 116560313417880) (lf 116560313417880)) (node (lf 11879702695) (lf 7896071249239915102252) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1112511168515915868) (lf 5436465223) (lf 5436465223)) (node (lf 7449927727) (lf 8191201135623248773156) (lf 7449927727) (lf 7449927727))) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (node (lf 1564823) (lf 1112466082901360648) (lf 1564823) (lf 1564823)) (node (lf 6107586587) (lf 846751502105542664) (lf 6107586587) (lf 6107586587)) (node (lf 2023639) (lf 8781641074365243818044) (lf 2023639) (lf 2023639))) (node (node (lf 106113677861009) (lf 117661167124566) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714816837451367415836) (lf 1112477079225761818) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918370892693662) (lf 9445525676248111906828) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140204578693311))) (node (node (node (lf 112160656195725) (lf 3326241) (lf 112160656195725) (lf 112160656195725)) (node (lf 1342104577880981538) (lf 1008916278163537948) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 680003) (lf 103359462211635) (lf 680003) (lf 680003)) (node (lf 16711999689) (lf 9445471644047699640352) (lf 16711999689) (lf 16711999689))) (node (node (lf 1253401) (lf 3195229) (lf 1253401) (lf 1253401)) (node (lf 97318524526737) (lf 9298167914032467279916) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698586323) (lf 6493884492663606050824) (lf 14698586323) (lf 14698586323)) (node (lf 8657952817) (lf 8707854084876131860516) (lf 8657952817) (lf 8657952817))) (node (node (lf 1302559) (lf 774702708455473176) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 98415418146824) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 1152996279988125704) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 9445723866517553774662) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235080355) (lf 7084261376612771282968) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971885) (lf 806234503990509600) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313297) (lf 1062926485121794060) (lf 70925010313297) (lf 70925010313297)) (lf 8658083905)))) (node (node (node (node (lf 1204359) (lf 141303956119745) (lf 1204359) (lf 1204359)) (node (lf 810742502202319010) (lf 1008916277895102488) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12953575583) (lf 1071955128343183392) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 9445453626350655242266) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879587985) (lf 3424565) (lf 11879587985) (lf 11879587985)) (node (lf 59927477755949) (lf 7084324435803647606824) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035941177416278150) (lf 135802974240838) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726115) (lf 8781541979780278698016) (lf 15906726115) (lf 15906726115))) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466531) (lf 9372080998813587701818) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 6051252706886319079432) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 990888681219424304) (lf 2056371) (lf 2056371))) (node (node (lf 14966579351) (lf 774711504548495400) (lf 14966579351) (lf 14966579351)) (node (lf 138001528610971) (lf 792710503654096908) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976408625308) (lf 8781343810401557757964) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719069) (lf 8781713150650979549278) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 11745419399) (lf 8412426952121298173980) (lf 11745419399) (lf 11745419399)) (node (lf 70922862534689) (lf 1062947929356861476) (lf 70922862534689) (lf 70922862534689)) (node (lf 130307497681061) (lf 7305757414586021543962) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 12147957907) (lf 3277119) (lf 12147957907) (lf 12147957907)) (node (lf 846773498580074636) (lf 9298275998224501112872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925325) (lf 122057803939920) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 9445804910420125663264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537051025421) (lf 3408249) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 8412724221582542372950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120868889) (lf 8707601867903835865096) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 8117459208518689669180) (lf 16980549845) (lf 16980549845))) (node (node (lf 87046201075363972919820312) (lf 837768496401563700) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221977645) (lf 1112511163147206668) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 8117306059743079727116) (lf 140202833862871) (lf 140202833862871)) (lf 70927023726687))) (node (node (node (lf 756688309946753158) (lf 3195163) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121808009) (lf 7084360458003596869660) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728417) (lf 999897535378866224) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040911075) (lf 8707854079378573721626) (lf 16040911075) (lf 16040911075))) (node (node (lf 5838659603) (lf 3260747) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 9298023798844391161900) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1071977665580089436) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 891802891542118436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121508719730843) (lf 94567664214060) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023575) (lf 1112477078017802248) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 8781496930589865377800) (lf 16846135515) (lf 16846135515)) (node (lf 17249018041) (lf 9445732868219250393148) (lf 17249018041) (lf 17249018041))) (node (node (lf 7084274890716363292816) (lf 1117015862554853472) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472891) (lf 846761396367941658) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 8191201122429109239820) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099733975230))) (node (node (node (lf 10671497351) (lf 3326245) (lf 10671497351) (lf 10671497351)) (node (lf 1342130966965370914) (lf 8412724189696705167388) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15369674953) (lf 990895284127760444) (lf 15369674953) (lf 15369674953)) (node (lf 16711983273) (lf 8117360113933724549152) (lf 16711983273) (lf 16711983273))) (node (node (lf 2214797321) (lf 3342685) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766697) (lf 9150593962542034059310) (lf 106114751766697) (lf 106114751766697)) (node (lf 981902380739747986) (lf 8117197971152999383048) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7315529777) (lf 8781650068370359042084) (lf 7315529777) (lf 7315529777))) (node (node (lf 52228882915351) (lf 109961364504600) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 1112510063367127048) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 9445723832432693313544) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 8781713137456840015942) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894308389) (lf 900814493674995736) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 846775146974248992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510223393) (lf 8707854071681992327180) (lf 6510223393) (lf 6510223393)) (lf 70926889590849)))) (node (node (node (node (lf 872488965) (lf 1157564759124213952) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 9150539907251877609496) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325179) (lf 806241101328810020) (lf 17114325179) (lf 17114325179)) (node (lf 1053968771944571042) (lf 738675006653104154) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 97317584773257) (lf 3408183) (lf 97317584773257) (lf 97317584773257)) (node (lf 59926403915789) (lf 7084360464600666636328) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1062958375723958342) (lf 13490512009) (lf 13490512009)) (node (lf 1126030764565946594) (lf 1062937480238071840) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10404369013426366930962) (lf 3441009) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93091568025198314593337380) (lf 9298167925027583557696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 720650712538939400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 1153018270220681264) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022470681) (lf 1008898685172187176) (lf 18144022470681) (lf 18144022470681)) (node (lf 1126003273486450842) (lf 1112492471449255948) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332689936415) (lf 6936696424625011425292) (lf 53332689936415) (lf 53332689936415)) (lf 141304224522429))) (node (node (node (lf 1122313) (lf 3293449) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 900812294920142876) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241696) (lf 846773490995847216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676901) (lf 8781496940485470027802) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295670931) (lf 3440961) (lf 14295670931) (lf 14295670931)) (node (lf 1062952877763625100) (lf 7084360466799689891884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128657491869900) (lf 129754385449040) (lf 128657491869900) (lf 128657491869900)) (node (lf 1067481769849749676) (lf 8117360116132747804708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 51129505521677) (lf 3187075) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 9371972933313251541088) (lf 1564857) (lf 1564857)) (node (lf 1549304248956272664) (lf 7305703361494888349704) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443416757) (lf 9445624781828193304636) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357631633) (lf 864793392700719162) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311917) (lf 1071955127001006092) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 9445471633052583362572) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985967))) (node (node (node (lf 1155085) (lf 3359007) (lf 1155085) (lf 1155085)) (node (lf 11342749833) (lf 7822257242551085383708) (lf 11342749833) (lf 11342749833)) (node (lf 141300197630113) (lf 1153018270220443696) (lf 141300197630113) (lf 141300197630113)) (node (lf 15503777959) (lf 6493992592248802672672) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893319) (lf 3211601) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 7896161321232462676012) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 1071978769118249054) (lf 1695943) (lf 1695943)) (node (lf 1076488969238724782) (lf 8781541981979301953572) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 103914654638221) (lf 864776894858919964) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825639449) (lf 1112485874110955528) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 8191246156226359771144) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 990900775847329862) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624741008) (lf 5829873772398985314328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100906021037) (lf 98416626106394) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838175) (lf 891789697402585100) (lf 8657838175) (lf 8657838175)) (lf 70927023841401))) (node (node (node (lf 13892837521) (lf 3195179) (lf 13892837521) (lf 13892837521)) (node (lf 3288702989) (lf 9298275991627431346204) (lf 3288702989) (lf 3288702989)) (node (lf 15302492360) (lf 999902479355985980) (lf 15302492360) (lf 15302492360)) (node (lf 136354878750888) (lf 9445525687243228184608) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 88520954929289) (lf 3277151) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 9297996781644673400884) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804051) (lf 9445363544462503018504) (lf 14832804051) (lf 14832804051)) (node (lf 958563) (lf 846773492338098224) (lf 958563) (lf 958563))) (node (node (lf 88521357615255) (lf 1134990678645768216) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622825) (lf 1112518859460280328) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 8781713103371979554824) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492541) (lf 1071977664975962192) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274378863047984037892) (lf 9150359763266782461976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 891800695136108576) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 8781650055176219508748) (lf 123710025212065) (lf 123710025212065)) (lf 8658034785))))))
set_option maxRecDepth 524288 in
private def p44119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac38f84bf0c3a0072503ca070762283289ac22d05b942fe84985c9010a13b485f5133802e04b4898c315073544be0058042a25b141c2cb512b90aa24fc43250db8216055486d51298bfa13242a99114a24f00b40468086a0a3154c8285125811a3faa891c8e7224322e4437508590ce250442b9084a23f059c2ca911d8a12140488dd119097d40be3a7902ea2331a7434d871ea22f2b1c0348a5ca22b059c2c951138316420a888cf630f0e3d7a887c42f0371443685c83891106216408e510b88960d643ab8822a2130b0c1395107a15e119c882c2bd1349440e10e832b06b1440615e8a46a1ff43f47b284d91ec143f626984d11ee540762a990af203a1732841c601210543ee3e885cca1f31f1437050f7903e1734410876921eb1cbc3d850f38bfe3ff62608ffca1e31cdc38f50ef8ed60e6a876c5ed0aed43ae0a680ab018d43860a390e100dd22be4a088aea0ab415443e50e986f21182873c38921720f3443e893f115943962ec8576a17312a485c50e3811e438c0c08e4302763fac7af50e3825e023c84b80851ebe005c09d806f1c86438625a8126a1bf040402c50dd9d1e04cc72150db9c8642947af50d9870a09ca86bc4f90af143560468d5aa1a70a5c7b150d187120f32867c8b9109943362539084a19704dc03250c38f8a154c26481670bfa163c86185c6a1931efc37050c7923621aa862c94111dd430e2808520a18304ec2f48576a17f00d429050bd8b96156c85dc74f0a4142e61c48272a16f154c2e650b58112022c859c02d014142be2a987c5215d42c62a990af8bfa1732856c27d05023cea855c02d011a0212854c1410aed429e262864508fd429605587b2a14700b40498084a14304f4032509f815642762af8126a137161484ccad700d2272a84bc4c9011e3fe284ac01f00c5424e3a7874b0ba142463a7874b0b8d423e0cc84230115423625b84b32117196c36f5089803e011242cc91b10b1035608e811f01aa21840bd508780ca210c49f8855210b0e2408e50838f8a1732840c78f0f321c7a83fc033093e125a83ec5790c4213e4240445da0c223d2225c44b08ba0d6283dc319062e007283cc5e90bee3a9283bc65b093a125a83ac389134541ce4808890a0e3062c2e4506f91ce23dc27484a70ae541b6836906f0bba17a47c9506fa0da3e042ea8f86a0db177c2fa85eb1ef541ae2658074a0d3099c082805ca0cf1304283847ca0cb061c0c48358a0c7089c7cd50619202245a82fc4c500e9173e1be81088b97173c25c85caa0bb039428f50158e96107c80a47d78e961f5a82dc3df0ed61eaa82cc0ab00390e6618a8398a0af07947da5055927e20da829cd9d027239da828c5ff0b25413e426868d1172236e46d84b0a09b018c825c4e92093213445c88e6873310741cc47598e921d621e9c3d3018d411e0319045908e410e0229041926620ea48ac94112293f363a48fcc917b22f4190503f87023f3281ec13f1c5940ee186838ea07325344a55037869e11a281ac003023540ce7db8842a06303a4817c4ed0a4140b647c893f11b9225e49d8896a05704e468050298c5e1c7a49bc9370641409e32b871ea04b1be437a86ef1f11408e20b84689f871c543d64aad88461b7a44dc24706763f0c43c486186762ab443048339066226a190c30b064140863a587650fa5407e45f8939927624e280ec7650f5524de44a8936a03706d480cc845202f250443349278e721eb2460c833118120d641a89270e0122f645e8895928e225280ac7710fad227641a889d067524364a6890c9243248c49050138e2e0d62808c7650e3d403e32e83589f5f0c547d7433786260cda806c1630f55402e14282871b953ebe3b88faea0133b0c1468daea00f1d943ea500582ba0782550c9ff0a6627e254fc1eb04751ece2ac81268f5f1ecc38287ae947b28f454f83af1541400e3a780e109da147a800c31507313ffe39b87b08883100c220846b86763f0c45d446788d60cfc2334fbd8962019c7de88d09ffb0574283858e9ff702ac0934ff982c201ba7fbc81108321f5a7fac15900dd3fce060806e9fe304240c683589fdf0de40e181088893116c22483589fdb0acc26580709fd713240b3806e91170b3419d888b155b24ec4504aab898a01c2554c37706fa077a553c2a500e12236491888c94470df450fc0e10211287650e8a1f1446149c5124aa5954a2ab4558852715512a965528aab0a522a9a552c52d0a662a9250eca1b144214a450e4a1b8a5a14cc50d4fe981d21714212851f0e2a1f5a7f3c085010e016c02c80e908420df41184fe5927e21f2418c831119d3f8e03285771fc321247efc91b11e520b641688849fbb1a5425f4fdb920221d27ecc55b0e3d3f5e4a0887e9fab157c25f4fb580463ed40314fd384863f4601580449f9f1a3c16482709f9b1cbc3ac4fcb84ca016a7e4c94712513f1e49f88c49f8b21c44a088389f87253444e4fc184ae016a7dfc87d1f7b24fc4214fbb84be016a7dcc4a904e13ede49f88549f6b07fc4238873926621ca7d9c0b500393ec627086e284631d3411883589f5f107c1d04fad883e1dc41ce4fab89ca022a104c20900393ea6262847e9f4f0de40e781089f4b08e433346278c1e189a7d1c35d061607e41db831e9f43038428f4f9f84c609441ac4f9d86ba0e9421e4f9b8c1e1952102c2050039) (q (ReplayFast.packedGroup 6 0x45fe83e87c5073a0b7c266914522fe065c03e86e10dc612f434e874d2362171a8f3d1e70276050470751e79d3604cc726517f899a0e7483e82df228a1f142e685cb097a156c2ae874f238a1ec4397882108c20d0c2904905a2fe241474d45338b9a45f42af855d057a05b43d88fff149a292c3978533149d41f681a84d7099e0e747bf8ea11f121e1c217814120fa02348edcd6d2397129c2f691caa34306f480bd01711dd45be8ad88f2a23f12a42528919119e447a83ec4d7099e3e2414b8ea102821e1c16f84a9094e02848af884b109a240445c84a3122e23dc83e86aea06b0e7426684a723b21f1485690351d1e44447af842f028245bc86a9177234217342e991cb8aee23bc07b894110ce06f28d0c16f032647828bbc4cd097a157c37091cb1c8545be7478141215a129c6ef806521db213445c88f721d940d61ce86f709ce3dac74a842f028240d40468d6101ee06f4437886b1172246c837883d09f2012c12184c50906191476e5035873a1bdc7b58e95028210bc27390ad05be13340508de5005a01944258845120225044488867037a06e4077816f216a128c02e82c3047a0baa1cec4cd0aa60e740c585ff212640d48ef84cf09ae44dc8b88cbf22dd45c68ef84cf09ae44dc266855321261bd4664916f898244f480e873722531cd42415035899a154c1ce8093011e444c8ec84cf09ae35b46f8801f052a018c422894110723f441719034a23f1abc31091a10cfd40d626b84cd0aa6444c2678cc50bfe062c2e687c10f9240d40a5839b025140d626685532226133c26b80931ada023c6f8801f00c6212c48088852172394a4a9c75510450e762a9912923be133c8f4839d025e04cc4a9819322dd254e8b886f51ff639421ced1db22520b7c23391df099e47a41ce85d309ae44dc13e842f011a133425391770dea35bc01580f7037a219c43589411236254c42b883d02de064c02190351ca9254e8f4842f05be119c26485532126059c4a98a470b0245d415c49538dea332488f439d899e135c89b827d085e154c26689530ef20e740b7819315aa04cc8b7ce510dea395256ac27d15aa1bd48f34ad59caa45ec8b3439d8992154c87d85cd203a1f2c38587370e5e163c0aa8069073a2b4456a8ac70ffe45ea4a9c4c9222a254a8b1c7f91f1544de8128f8ca253476c2a984cd0bfa458c8ed91d9099e135c7c48ea1052e44a409781331ca6064c8b75129899e135c750842f099a44a43bc913723db05bc0c991851ca544de3cb90b1101644dc0b38a46a26f154c2fe85c9099201a42c784ed226d47ae6f786f51be547a674f86f51d45479e8c28e50a3cb097c11051e39c920e2456451e19d1e390c2179184a3bf47747b186f91ef1477637a86f71ecd476e16f9165014147668ec8f6309a63dda8ecc6eb0dee3d928e8c55f0326474271dce3b1b3e362c09a8dd49c774764098813f1c75476674281391c15475e41c91d5928221128dcc02b237146f68de8060a3a7154c2c748638a6a15e20bdc7bd10c605ea8e8c127239f005c04251cd830242928e5c2c321cd2ae63b787d6956f2adc55987e9157147262e6842305b9471e0168056a38b1f1c16d86e0a38700ac8dd51c1882643a28dfc02b003e46f64228941237720e48db51b9803e46de07b8042a36b46d409e8133028236428dad1b5028604ec6c251b59b4a04dc70851b1a3621ec28d9c7810bd62c7a8d8c7090a41254e4a98592a35f17cc2bb510182da44028d6c315073946ae2f98b1ea353001413851a7831642f28d2c10103b14686327848ca33f46847be8781233d468e1c48e50a3431dfc3c38f81217b021401a86010f8a42f4889519f810a00d46618f8b0c021f1488985cb0ab61482488c93b1221421e09b84a7210d46768be8f7b028637b28bec12f22fa37ac09d909f1b1d45f60978137028645f28cdc1dd03b20de4231519989da1c7a8cbc12f026a451c71c519584e20014021519395560ae48c8c25b231f041402b518d8eae0d628c5c7571035462613880050081461e0018042925324a438051858712459e2539166a133426453548b1879a22c4456891b127e220c42a916da2da047a8c1c14d015603328c0c3891a1545fe0978133028245f684f8e4ca2f70e2472a51798712393256cc0190435254e0348ad6920b04bc09d909f1c1d1d6e0b6810b0abe02ac84985d1025a0c541cd87150eb61484068834308c22a1456c840f0e861ee40be886392a624144315177899e13248bb91251ad545de01580f7037a21ac48d883d0092090c773850722eb19142415173816602bc2905171a14a39528b7d0a51ca545b60078274a2d7001413a511f8992447a8b4c1331b1d459e1e6811d1f6e22b288ac4c90ef24452868c13321a145962519066a2c71f1485785c7032e1d3c861516189aa133c6f690a11d39457e26b84cf1d4242846f8515d899244528a2c7c52289456e48d883ca2b313e42f68572a2af03dc02551558262454e0ba91518bc2453e07b81b4a29b15cc8a5d0c511bd452609781351c6e451e0c9909ea28b207c40c837b08c2066416d85cd097a1b8289ec4c1227920ee499883b0097012c0008048a28703bc0ef51419f4e0de489fc34f08c144f688e858ca277141427f91189fdf03747f751399092431c0de50318e9e40c289bd0930b92148407290930b92173429087c10696) (ReplayFast.packedGroup 6 0x14cc13e91e9085e0b7c23384cd0b7a064c8e88155220d16f62178553099a09f416f89a5130e0af484d85cd02de2b52273c4cf09ae44dc8f4842f05be119c27385338f5e272a273c27d23d210bc26684e702de064c56a4521881e477c26784d7226e47a416f846702f613344a589050aa614cc2de8193011202142e8909305b600d42908715226516f626684cf09ae44dc4a589050aa609f421782df134a261c4e682bd00d612fc3f0869d199245ec1cf89be8a67133c4a589050aa6135c89b827d23d210bc16f8467099a139c2de91152209139e2a982df01121b5425f84c9220d103e0bd84cd081e139c299812f23a2479a299c4e704fa103c253853302de064c49a85d30eb610bc81a91f1106140d621784a7206a42161c4811d10aa24fc43281b8a06b39343c38e508eb746c43ad4935881e139c81a827d0a6605bc0c984cd05be45143bc875b085e20c40cc817b126a17b44e3846106f20ddc8e3493582f6139c81a827d099a14cc0b7819903260b7c8a28779081e1d6c2178831200224d222ec45d0d5d24d62f691cb2302270a418ce4d22f2459a3adc4a723de383c172910c8a6714cc26690350f8a139c207817b05be1c8c2e984cd215609f43ad842f126a20c48b94935a2223d7c8e58d5a8eb71334855827d1d1e46c449a4723810a005c04482db0f8a45142e6855d20fa3ffc230837906de032a299c27d081e05ec16f82bd0a66064c0b689828a67133481a87c504fa1b1c20787dd02f60b7c299842f0eb514ce266817b206a1f1416f82bd09ce09f420791b113621c8c2e98532a06b139c20791d909ae3dfc7508f89028210bc14b8787206a47b484250ad84ce0d62842cf7f1f121e1c750842f0282133485591daa06b135c7c48f7f0f0e0a5c7508141094e43b48af44e7881e1f740bd82df099a129c26984cf0dee139c85691d91ed63a543e28141085e1d6c81a816f0326443c8428e48a06b13340a08c9f194212a4044808521560b0c16c82db006a35841ac91cb01ee1d5c3bc81bd1036219c1bc836f128225c443f8875876209ca3adc599057a260c0b6819301120b6c3ad440f82f613342078875215e064c81a812f21ea132403750f5a1ea04f48b450f59b4604dc7075035881e21d413e84cd215e0b7c2fe9145032605ec0cc8feb2069434e416885aa06b400416f82bd206a26a64c189a5135a16242308379135214d44b75035885e268c1c48e0e90eb40d426b840f02f613347508f8910ea04bc09991d11ca521d626b82971d4210bc869816f0326394c8c284d721a6064c729816f052e1aa47f584d71d4210bc253915f1096210c4228901127e250443a885510ce047408d81b30762003c00180ef04023ba407b8d6d04be471a452c33b11862292869c5fd0aa60b7c2668089010a00dc8e45035881e17f416f84cd23b242bc13e914502de064c3bc8fd1a1ba4782207c5fd02f6133426786f709ce4764857819903264004724839d8712270a0bdc2df073a103c0c5808f012605ec3d791df099e24148be894b04fa3f4415e8a5103962b5a7e8c4cf1296129c17484311be635bc032801f0056213442288b9128223dc41c85770af221be29a804082f7103c049808f031606741ce859905be13343ee860110de45f481a84d71fa21f14841827d097a157c2ae82bd238a400483e81cb039e28b452989e3148a034c204874302f541f640f90f510413f4626b82df09523dfc7c48df11ada0a5c3c38065003e212c42289011282245c44288b310721abc3108fd1047a0b8c174824307a23ba418d84a9057a09c40f18218a06b062c8be84cd21a647646ef91110f8a420c032855f22ee212c72182e51202221485c486f881e1804047818b05be133426786f709ce42b48ec9083097a157c15e91c52002478a207c39d05be133420791df099e135c8f49137085e09f4482894b0282119c3d78ad710de01a4535494b8f021e1c7c549059efa1bd47c0486f88ce02844378193220121be0168467216a0b6c15e8a4702da157c055801d025a0c5c1cd87cb0c1a1732207c39d206a133c20791e703262412207d07d0f8a45fc2e99035099e09f41ce84a7081e02348d4886f126a05bc0c991ef129647c60dc90170aed47be8c28e0e926b21bc2679173126946a63e284cf04fa129c8d88831085e252c0b781930f0e06e48428e50a32b250442b5173899e129c4a5857711ea240445983cd23960e148c0915b8abe3f8e055812c9297133c6b3894b01ee0b8c0de804b1477456c4354935899a129c6048e9b0aee23d448088b3079a0e141c48e0f0abe04b48b985d090df133c25484a705d20b942178e9b1a3e15dc01588f511e6240448d8885107a46a40224831899e09f48d8842f10620b0c49a4831899e1334252808b0dc21b8c01284bd0c9e1744286886f0f0e20c46b5486f9ace20c607b81bd091a20c44374935899e12a44a58787126a35aa4a5c4cf0952359c49ac02b01ee205e0de886710d6250448d887f107a4652207c27d073a0b7c050840f032601f40b682bd14820b8c51d80551491103e8bf85d3206a133c83e827d0f8a135c3ee839d0b320b7c26690b505b60af42078723085e1d6c5288815148d1c8e2538e9b1fc6368a207c2df057a1f742cc91b1085e1d6c5168a53148e1d0c20787bd102e11844a58a4f06b6253439189350ea546c674f87871d35))) (q (ReplayFast.packedGroup 6 0x4dc52382e514810e6e6f690871c9d06ce0408093099a05ec20784e70a42425c301877904fa06cc26a8c93192e377c6ad801f00c6212c4218901127e221442a893503eb12a42538e43026e0e248b641b38102024c266817b081e139c29090970c061de40ce827d196e32ec7b08ded1ad2007c0318845128220e40d9893501ab007c0318845128220e4421893f10aa212c48088b3110a32e465a84a71c9e04dc85c8389058e0b141e5881106be03520d9c02b05d20112040c17b081e139c13e84cd0736148429984d51d3a3dec2178141036607d4435816f1062020489385a28103063c0c884d5197632dc16c808106b2168c43ac267231d21ae7bd8141085e13348558d6923963dea3adc7350f6107d626a8e9d028209f425390ed22c106ce0bd840f073614cc26a8e9d1ef60504217852103ea05bc3ad81b29063461472741b389aa3a740a0842f04fa129c8b0884b109a210c4228901117224fc4a088b311ee215443383d10af243340d9831b09f2393c07780ab019507d60bd840f073614cc26a8e9d1ef60504217852103ea1d6e04685a3a39635a2299c40f0a4209f42538f611d1e3d7c2ed842f028215dc47a88f311de240448d89411166212443383d100ca0c6c2998dde8b17063c1ac45339d1e10bc0de80ef21d620c2290d11109aa3dec3c38f82873705ec207839b0a42162c2998feb09aa3a74217816f04fa0b7c6f69161027a21144a08867221e174c15e89b1134a105c4d4458b8a420e6c0bd840f09ce14cc7f5877902de252a299c521073605ec207827d1fd6162a290c39b02f6103c13e84cd010a005c290886b09aa3a74217889103ea05543d94521899a0e6c042803502f6103c273808905b60b64161827d0a42135465b8cbb1d3a0d642178feb05be12a48b082bd10962694480836f110a21d44d0452182f6103c7b08e8f0a42132403781551c8605d42d1439b82f6103c273827d099a14cc3ad816f00fa22c426a8cb719763a7448284c9073610bc26a8e4f026646124e6c5550e3d241626a8e9d085e32ec65b807d02de09f416f84cd014237b48b0813d108624fc42a90cd1c9e0af40c889cd02a2241452384b710161b824e6c2df15762b5c171846104ce2a72458c75b00fa14cc0bd840f09ce09f42668c93192e162c26488b1073715640c88155120a165405585010a1204ac88c90c9073524162ac87970f1a24141cd812a920b02cc88d48b182de3f423adc53302f6103c273827d099a21ac26a8cb71d3a10bc0fa84c90eb6224625484a71c9e04cc1c488b08433003c08f41f589aa3a742178f8304fa0b7c26684a91bda458485a813d10960b0c48082bd122e224444288b304e21abc17583d103c607d4310823d06360864772486b82f6103c273827d099a3d84649852109921d6c418ce8f1c8605d47e8453382f6103c27387790a6605bc03e890509aa3a744a5808d099235a443588311c9d21ae015842f094e04cc4e685d310af06e4433886b01ee250448d8857107a461c08d49cd82ce132426a8cbb196e13348ae8597097a155c2aa8509204e1b7a4a5c4d51d3a32ec65b827d099a37b48b0813d1086211449f894110aa219c88785d3219a393c49ac559227924160b78779081e09f42c584c90b4620c62ac81550a0e1652408c4a904e609d41718005001601022d1c4c91d1e10bc3bc84a721ba390c0b3912d0ba642122c5ce8f1ec205bc6ef90a1027a21144a088670bc2443a299c77902f6103c273827d099a14cc26a8cb70b1613242d1875b8ab205543d98129002e022c25f82db0d3a0e6a2d1c4d5011a35a40158e9d085e32dc27382df099a129c72781330b460e242de91170eb6174c07b81bd10ce21ac4a0891b10ae20f48c3811e8eb713348ae8819097a0dec8e284608b7b40041cf869d2389168e26a8e9d1c9e04cc0468d69085e32ec65b84e705be1f1c7d68389222e2044407846106860de48ae85550a4a03dc50e857f13c9162e26a827d05be13342549161216a212c1618901110a09cc85c83851c9e15640a881288a671de42b3817b081e3d84290808d21aa436c2648e8f085e4374721817502ce44b45188811147203dc2d189df146603847d3452182f6103c747842f192e324c7b084e704fa0b7c26684a91bbe42d485082c305b20b6c42582bd1202224444282eb04e642e4138823d070a390c0f181e50ab204b476b80b3015e085c292835906de2b3c2d28a8489cf43fc26a84d71f09103e26784d10dee3dc20bdc4cd02f6103c0c584e723be133c26b91370a421ebc8cf808905b609f4042801705be26c415e90e1200227148bd86f523451486266840f0316139c8ef84cf02f6022426b913705b609f416f8553212e17fc2e682bd23361b5425f858b136205ec207818b09ce477c26782df212e0af42ff827d22e2458c4d644e7899a05ec207818b010a00d401b808909ce148485e8601099a476426b8cc5198e112c87b86010896077c3e487c106b2442c55483810f621c1c39a8fa50cfd148630084cd0316021401a8037004a428c2a990af212e42c42e4909323b21f2428684d71ada33147c48df1003e0d64225829700c62aa40ef884d0702442c45c8779223d139e207817b099a133c8d391d8881f05ec20791df099e47a4273813d028247ac7f5890489cf103c8ef84cf09ae44dc8f4842f05be119c0bd852109ce) (q (ReplayFast.packedGroup 6 0xb3c54f4447812e06043d981dd002e02bc22384590106205e1678358902318c4320871e8f7b138c2a985ff20e11c8e27282d70dbd16f68328097088e0bc41ac80350105103e080840e8b4f1164290c02f0a41167e1468062863f111c16a83048133026418f452180620d62207c40f01911236844804306d2226a21ac28d00cd10ae1468064881f005c02b439b8a56010a1c7c8b910810c7e2608ff884231d9c107c7350f5507d625381cf8f0e15da06ac02b2111034607b85ed0379020601591b68093133404080d51e6a3d1426a84d70dea3d0c7a38f4901a2469c068808101aa3d1437a8f491e6a135c7a384d51e8631d42668e83039e01240c981971c720e6c04080d51e8a1bd47a48c71099a3cd426b8f4701a2168c63a84d51e8601240cc819706b2064c71c816f039e084410781f51a9d083e016887483eb3d047a286f51e921d5c74182df041e1de418f404989aa135c0e78e83099a3d1c2d18f450dea3d247a187c518de31cc63a8c7105be022404290af21560b6c01280351e821c8c6a78359232e174c3ab831f05021de43bd87830091073e74184cd1e8e168c7a286f51e923d0c3e2828118ea31c416f8dd3057a073c0cc8193032e38e41ac81310eae260c0b685fd228a26a42148820839f374c74184cd0952022404290af0586005c7a0919700ca260c425816d1202157c096888521b1034604080d51e8a133479a84d71e8e1bd47a484d51e861f141408c7518e20b7c068818b0c02420c04790af097a157c2ad855d1ba60af47a086db1c7241f409c86570396073c38f8a4d13c61d5429c8a4e81a3020406a8f45099a3cd426b8f470dea3d2426a8f430f8a31d463882df1d0603440b781990326065c03b807d1c721b8c32e835903ea02346a7838f073704d48618f40871f020406a8f351e8a1bd47a48c7118ea135c7a3865d06b21d5c74182df041e1de41088f41063f472c26a8f4309ae3d1c3e284a708520ba441085d30aee23cc07b891b107a012a108cf3509aa3d0c26b8f4718ea1334861420f80563a0c26a8f4309ae3d1c3e284cd094e45148c585d30852215a0fac0a10367128c83440d19d063d1426684d71e8e1bd47a484d51e861f1414082df094e12948578f41232e03440d9808d1a9e00ac0fa86e10dc612f432785cd0ba2174c286857711e6246c465848c83eb0b7c7a284cd09ae3d1c37a8f4909aa3d0c1408e83215e3d048cb80d1036602346a782c300f20b6c8e5802b099a135c7a38f450dea3d2426a8f43215e3d0474182810f8a31bc6398c7105be0ba421a842b03ea083c5448a870f7a253c4a889471276229c450821121de042c5418761071d08465168e83085610d40158f4118de31cc25484a71c720844138887d110a24fc480883711da216c2bb811b0362461a108c1e303ce3ecc19d80f113d9083e03482b9145628e40f9820f04221ef45178a3712aa1cac419831e83eb12a425381a5035215dc47a88f31202246c442883d231106ce7a284cd0952374c15e80a1216a0194161884b1202245c44286af04e218840f181e51d96097c10d40d189aa3d0c74184cd09ae3d1c7a286f51e9242bc7a091970f8a0a046378c7318ea31c416f84a50ef21dec3c191450ba606cc0468d4f005603dc02486e10dc612f432785d10a1a1234462893f106e219402582e90379012607b84a905860b6416d881701ee12a4253842905d210d4215918b00920d6441c80d1128221fc47782710ae6079c0f484fb038b0cec3808fc9113d06ce26684a91ba60af405090b500ca0b0c4258901110a09c40f181e51d96097c0bdc6450435035626786f71e7502060bd840f0102477c26a8f830dea3e1a040c17b081e139c13e84cd010206cc06a81c509aa07d40b781811c860e6c871838907960b948b3439b82f6103c2738081036603540e284d503ea060472184cd192616f413e82df057a41d20fac17b081e139c04081b301aa071426a8c97192613342d1827d05be022404282c305b6005c01a835903ea438c87085bd0736390a0fac2df057a26444d8859f0b4e26b440489b2838b13342d1827d196e32ec0fa816f0302419472781c5212e3dec09d883105ca0f2e253910c838b133465b85bd1c9e09f416f8ded057a04dc0e2883083eb32ec65b84cd0b4609f416f8089010a0b0c16d8017006a112c1ac81f5212e43847bd8e4f0b7a04ec1cdd0e707120ba44cd89a304ba0ae20faccb705be0af44d889a521de071617489a3132e0e941b889a081ab06cc040817b081e09f416f808f01aa13546ef81f500fa06fc0c081c51c860af41e541f589aa023c6ef80931ab6007c031884b1202210c49f8855109a22e447b8885094e07d42908f5f028615dc2cf82bd073514ce12e83588737051451640d58102024c04781b302f6103c13e8f611ad200ac06a816f03020e6a06ac4a91f0609f40478ded012635a400f80631096240448b86af0c4221144a08839109a22e447b88b3110a067416f84a701aa14848ce8f7b0aee15e4437823d05d2090c1e88ee506360af41104521899a12a40a585590f6604a400b83852212022a06ac01f00c6212c48088851c9e035417290b8836702040bd840f09ce13343bc85210c0606cc2d1881109aa324c64b85329023168c65b8cbb0a6714cc0c481872215168e01b82d9010d14ce044808505b20b6c01a910a8797) (ReplayFast.packedGroup 6 0x79413850638cb6124a82ec4c5207f023c7fa50358baa15ca7eac4e11fa9407627c8482a00f12f448d4ff988fa01647fbd003092920be34681e5105e236a7e8c0c90e7a08541b98336957720dc7e38488950f14ec46a88f09467152c2a28e3911f23d0a4a6c2711297221c46d493584b20c1a435c4c500dd03fe01881591ba500c601880ff10d63d1c0c5894a90d713640c58f4281ff3d1401880ff1e8e24845198efe82ff12f436d40ff8dd624d477f40319e8a03fc7a0828d150e25346388c75212a01946a7812f0272040471c818302fe02ac03180231d96128c12f886b00620172543c94d02de210c0c08fd11c71253607f8f411e8a0a3454384e51242428c77f8d4f0dea42547a4884315762532319c1ed0c653eb60a28ffa950f3d1407f8f41051a31c463a8f470dce1a2c3758f491dfe117c04b8fad150e019c097813903ae38e47fd84b9010a022401b82d3145d3eb64258843219e20b44a28fad010a0b0c00b80391e6a09cc236838510a6150c2a5812d1c713fc624e84808a7b1d44077853c9fd31b3c1924fe783c6086a7e8c0ff1e8204e47a2868d1511251627184df1e863cd42a289449f930b4c8984a87812e007c0118d4f1d9600b45434fad8106022401c84e31e6a3d0c236854511b53e960f5801c9f47152c08e4fa18a061c7a7cec45f06093e6e25785768c9b18e4326871e95ab128c2404acf8f8a207a55dc5430a8a246c7a14a899f6e152c544811a955313e42b94a9d9f6e152c08f8a898022214a543c10104af095c02b4a85870a09d2541c139213e38e2520c5430a963fec71c4a2b803e018207fcf4501fe28ac77f86eb1e8e28ce1308048945728ac07f84cd03163d0c26c84d51e8e3cd401c81c8945703fc7a28a2b1dfe1bd43758f491e8e230c4a5cf4309aa252a515c93501fd0c7e26085070905072604b82d7010d03fe7a28c7118ea03fc18f81c70c0607247a486e70dea3d1c77f8189030e0b5c49dcf9f06090c7e7a2831f146603fc0ae8f4518e231d40c4809712763d1c2d1906508b228bc0f0493b812e061c0c48c7118ea1b9c7a4845f1f3e078418282cf145d0c7e07f8f451086062c0c08f431c72153418f85a78d1a214a18fc46d1e6a0b4624e906684cb137484540ff82ba3d146388c75127628ac3018f490dce1bd47a38eff051a42546a7809f04ca0c7c2d3810703a603fc16845a7813e075c2d3805694730a6484a4a3785ae0222515ca2b14673bfc14c909522ca353a515c28d212a28ac6a74a2f81f6040c1ac493b9e8a24ec3018f490dce1bd47a389211dfd0b461ac82d10609264626e84949277210c425882d219e05747a28c7118ea0a344c886f50dd63d247a3893b0f6615640948017015e3eac16d82d911e6442a319c633145b195c30f499182ba3d1477f89911243025c16b84e501110cee490833a9457027c8d249919dfe3d1c3738f4908be025c0ee493b9f8e0b7c7a28e3912760b0c16d900113221a341398271021e004c46d493b9c7213947a28fab004a00e479a846d12763d0c2a6868d11b524ee2a9893a9437137c01c808a93db02ac06449e58aaa155c31c871e939b17344d4c771083e44c24cdc01b018d26467a2805f057a1a344ae8a45145a045442949558bfe154c27085cc92a3196c24b494d8d1a214c236894b9e6a098601c88d0849f093c1308358928f137c01c8084928b11b44294941801609c249fc4c108fd24ee2e4850d091124d626680970112021416b80391e8e135c79a448d803e1232499c4e3217d24c6270901c925f03747f8492d805a3f9a495c141229124a627291c492471a74864491b89c2420a48bc4e52225242e27090fa92131d14831490584f6402a3ddc53914351ee63a28f9a8cab1d1432a47538e821d4a3a1c7430f71123e3a187ba891711b4247448788da121a192c46d09150c2e1858324863b0c2c18e432386160c8a244c46d091124062008f9c91ff05148e648f3862a43ba273c8f309cd23e627191d091e7133c87e48d189ba41da461c4e1215d214646188509157230c45548b992762342417c8b9105d22d645c88b4910f22e44434877917221da42ec8b910b91cb64a0872c91472504451401592820052438c94110e123be491890a91d7251c4944827928e209a474c947128923664a38908814f25340534889929a222242fc94d10bd22ce48088b28823246c20848d7923623aa414c9331051235649988e8919324cc4644853927e214a412c93f1049234e49f88f88e5b24c43964701925e1c02468c92b0e01231649687008963235c25848b791aa12c2451c8d30961227e46c84b090a723442584411916e104219dc8a30675213e44f833a814f213c053485190a6029a413c851014d00564138014905f20bc00a482b90560052414c82900292096412801491631d2481f48a789e64172450c74b200d22463a58ff6910b1d2c7f447d38e961f4a1d0c31507410e7e18a839e8fb71d2c3ed47d58e961f523ecc74b0fb121fe3a68fa48ccf1d34333487d8e563e8a0f8c31703e121d63a78fa08a3b1d3c28e45258e9e149228fc74f0a3d148e3a785228b4713942d1486f923623fa435c3590206219619580c690af130428288558c9a120a426c4dd097d21162ab89cc8b7b025c08091c704c2093c83285bd03ad210628884b10912234c4a088c6906712cc25c858e9063)))) (q (q (ReplayFast.packedGroup 6 0x3fec283818f24570324914d1db0199489e28c84f6a44b127479a5223815a145c27b52218c8a0c7a90fc28503ca485a90ec0a3001e033418d82009287250c3c4420d841a0072455c8ab0e01486e19f819aa43305d42a6811aa42f0b0c16b8f47242b1a3c1385213806a00dc1ac51638986458a908c4b50ac61584907c64d0905162e0c8858aa41b02ac8f68ffaa4170a9c1105209a3a212fa903c03300623a0c2f68c7118ea130c23f847d0c8e13e481a85731e86150c26d84950a2e47448d1520593521742901c429047a0b0c17083051dfd480600c821ca3ff44647ea51fd870a47ee346828d04ea3efc03251f98ba217248fbc7c50c1947d68eb8080a3e713e406649ed82a227b28f8c0fd06b1142626387a10a1216528f7c6951fa947b62ca812b23d7107447951638c96458a8f4c49f0a0e032406680dd23b70dcc08449518c4241d20ecc4dd12a100c60ec919700610e2e1c5838d0389465e265903e9467132c1598074909b1a5442641d9946604040ec49458522018a0ecca3303b200b404980588b7b1ccc8cb41d9946604045198093005a25140188c7118ea16f48f4826704a619e483290a30106075c0ec84b323b547a65198093238d478e063873f019147860c584e32145477e04984e50b46419485151db8976105423188150d754766301859286e30dc419b45bd946625146388c750b79072627281c8a3a31a6434b871ea39b031c06491cb8e7e0cda8e4c7790ae123c646488f0a26714442444a33806228cc89951c584fe1a3c84a90cf11b546c6423904101a946a6422871f0d32468a8c2c6950c7e46128d3c63d063d469645188faa347130c25f519f8d1e228a8cec23d008944ce2619132a337130c88b519786ea1d628c7c0ad09ed462600d821aa2c30a44121916101a928ce24e8a32a30f07ec18d80cea30b18cc7ce517f8522090c8bed09523ae42228bdc27f00c545e61428062a2ef060404546b1898618d43238477108a165435884bea2e704e427c9034a2e3158438f4a339466374a866d1d700c53eb604b892105ae168c0c4818720ca3e7c22c83049f3b131c35d87a1108a12fa520c1811f5928ce6a78f350056007c0188c7118ea130c8668ecb0c7a28cc7a3869509ca1aec25f82850ed2290477f8243208d2906272809712420b5c0c4818b030e1b847cf8f9d0fad28ce018863d098611b400f84d7063e3d045198eff05222902519c9450062025c1428a331086019c09c8e39030202ac7d68125097212f404486bb22d3106c4794a33928a025c519868f10a5290601884c3003e018c80e8a40a2cf407429d50cd8062130c6388c750c96120c8668f470d2a139431984bf0d76426e277909aa19b353c79a84d722ce3d04018864b0986120c27c90cd1dfe2904541c27f21292906015801f128a210c42388491f8e41047ef8489008614442978f4303162a0c5208572a19b00c415390cca2cf457c01851638d2a0a9c35f5161a3ae42528afc64b063d457627290aaa29311fc23e84bf0c6a191c27791458aba1c7a4a2c945006244de26184a3226718f423f512d898e1e6c35d511f8986127c88bc64b08fd445601181e500ce444e7df8fcea1f72094884494582b2251287bc09d21e30ab455550eb8986127431e84bf092e125423d86bb0cb213b484dc76921e1251687d8d4f128a137c01c8dd3003e426c0978031098643dc7a38695039212fc15b85430c96019c241884909f215fc7ef90eaa22315e4886c7790d7543de01884c31ba6007c34790f7056e192c87fc49d08fd43de26f803921fe0b0c84d812f00620a9c76581e521ed44264218066928b25147a38f3521f644246a7510b8c96120a884c0310d2a139426184bf0a86374c00f909b025e019c4248fdf22120adc325848309f215fc875c6bb21d63d02884c8431f8e00c427286950056248416b818b0dbe3d0c32784d50649441e36f864f064925163478f3521f6353c6e9801f213604bc01884c3128a3bfc15b82c90c96019c241884b108e20b482080d504e208f40f180c504392516097909b1a9e374c79a84d70d1e00ac23690fb003e00c415380971d960794033884b10862514416882510a609d41388117058638e40c08088928b426c4258843105a209413a894510a63d0408b814b1c714416411882122031d943ed50ff810e06fc0454771883e1dc43ed50298c7640a2462c8ef118943f625984bb0d7d43ee6e980310986353c00f909b025e05740a28f411c72152c03388491fbe18f424184f90af21de436250f780ce3efc13850efa0ca0214044803505a60d62876c085006a0d62875c7790af1439e276851ea1c708f486ec0c50441436e42c84b0a137056484d50d98d2a1afa86ac4e30b9942c612a8306a137374c85880311ba6426c13c827f1dfe433604b80310986192c866869904b21b1418382210e72117c3d650cd89861afa864c5450ae540d62a29034a15f433c030509b84f242bc84d50c38b5642fe43788caa17b1cdc3d650b9898642d632586bea1630a1476550af898631c463a86990d2e0a1476588570c961c7c27f8482a1433f1c41b509f898618f435f509b8986192c36185890905422e152806ca10f127c019805882ff246c3e2817ea10b20b413840ff8f8a171a018c0311ba6023c07f886aa1070d64071c0e301ce007283bc4c51fe941d63bc86aea0e3) (q (ReplayFast.packedGroup 6 0x222a8cfc4d7233d49860cb8084a40704440da5149a4063d14930817b098a138c6388c7524e6142c28191d1093a452293ac49d233549869018f451e6a05ec0b38f4100623a0c2f684c51a9e053471c854b18e231d493a806924c249ee325848324f3142c2819277a3a21afa93ac17b02ce3d040188e830bda13140a68e390a963fb4930cecb0042020441c90c50c7a40742b952039a9e05ec901809100d23bfc93080311d0603dc1409275018212744fb527582f61314939c49d08f94986350817b02ce3d040a68e390a9600c47418f350092498245bc0f7096222dc863904101a20ba4025526188da03dc3468281096222dc44f90c7208220b40688081009600141708270a40705ec0b38f4100623a0c2f68d4f01ee138c9018039010e0b0c4a3816f02f62aac13c81671e82053471c854b00623a0c346926110ce06d2930d1951fae498408d52038d42138c3468f3508da05ec0b38f4100623a0c2f68d4f01ee053471c854b240613e42b988ed11ee214c89084d7009206d47a38eff02de294a901cd4f1e6a00ac0bd8aab04f213140b38f4100623a0c24186210c8a3b2c01081e5236e20e441e88711fae431c0ff82712406034249ec55d0ab640a2452c8a5127949c611981f0a4df232445b4943906a250a7e8c0ab23063f4482f526d8d1a228a11ac613046a082c0f8526b8f8a1b6a108d0670a0e0c7c2a981670b1e165435884bf0bfa0842934d0ab0842449a933c4e3033242aa88dc4dd22354996346828104e1498e3468270a3d704ac8f58126925b137c0198497125a1252930c00f04e1497e264815500dd49761b08752a4b30d4c16e5231897e0644918523b8b26163c39b87670e3d48e60048042a42f02445535207883a04aa7fcc02d093e137c7fc51fd81360ab4038446b88d610f2856ca3b03693ef62b185612051374e26280910326157c0428089097e005c169923102592186430817c94a7024451b46919fbe12c212bc645043905ee0188e831ba605ec3488257027e253c7a0425784ae1a4426f817b03e600b424f849714a631ce055801d18df08d430d81f094a705ec34884df093e374c91d8f4104ae008c01890ad1dfe01844248fdf052207cc0b69207058229224a7c49f20cd1a466e9825703e605ec0188e830d2204bc098813f1c723d0405588e8849f00b404a8817049e4962474c507063e0324066873d020a0cda3aec54310a51a460bd8dd31f7a42b477f869104ae008c0308849218e00b414880ab003a078c91c8f41109620b44218f3508da07cc15b8fcf1e8e1d747a2804923f91d760188e831e8217b479a84c30d2a12fc7ea85611e86181c3a1c51d0a222b92348ce391e6a3ef491d8f410a9600c40b68dd304ae008c74190ad1dfe01844248fdf109620b4421829108da07cc6378c73056e07947e78f47242e17b42cc85730aee293427d84fd0c1a1f743e28a530eba1d0c4a788e911d61e2434886a10092214a7dec4e51e8e138c7a184cd1e6a11b46e9825724ba3d042a28fbca4bb138c7a184b91e6a497471c81511ff6063c03f85230a22262a92ec4e51e8e138c7a184cd08da374c12b854d1f7b008c142868f1f79496e1ac9259820a471a90bc0310c0e3cd47a185111d06178471c816d02ea29d451a915981d2148a856c25703ca374c12b802302f600b404a8087050a019c7df92169f83094c856425782f600b46e980311d0631c463a8ecb24b202ac00e81eb04ae04bc09f8f410f66063c0c8835910cb04144324257a2b23f040bd802d18ea31c476584df04ae3bfc6e99259015609fc00e81e300ca212c4168fcf03b23d1a92ccfc109be3b2c0bd8dd300623a0c6388c751c7204c412b8eff24b221240328299223e3d1292cd2591e8200c474185ed1c72152c6e991591d9604c47ef857309f2491292cd15920cd495e2a6925589b2214a8acc17b093e3f0212bc02d012a456412b5253826215340ba92518b5623ec47e91951192046c0048488902f021440b80869f833f04765524f8ac6493620d9130a4970b6416d8358a49314048e84257805a025412b52478a5606d291fc08b245b065c0cc8358a2b30214043810501fa205e21088169f833cd4236817b005a374c0188e8324763d0409f922d23363d148ac8fc11dfe0a6402480650156210c00e81e323fb47f434688530a86151409681931e853f0601680951f81456691d8f41245a466c7a28dd300623a0c09f8e39247e152c03288491fbe4564922c6450901490e27990baa48313e4864c5db219148fe1468dd2a47b150c25f523ba45a419a91cc5590a0e05440558ffb019203bc91c522d894605ea912c151243f02ac095417b9ba600c47418d4f003e03dc9168f41027e17b4030884b108e21244169041218e02040da8f3502de137c01c8947011602840bd921f1d9505ee0188e831ba6353c00f922d1e8204fc03088472082020479a80f70bda212486381b502de251c05084df0072022c17782f3109620b4912919b1e8a0a3490b81e302f548960188e831ba6353c00f922d1e8204fc030884720820204912523980623a0c0b78193036a17847a15237a45e020291ac08100562aee26a85111575476e066818f23b548b69169066a46712fc09592318ee644c2916c49d245948be41c91d5145548b66e98d4f003e00c47418f35010220e48ea8a2b025e04c471c85590156) (ReplayFast.packedGroup 6 0x239c8628fc7208223548908489064a46dc02585150a2200841138f031d72191418f84831e0213e42a0836b048e21e443d889d112a0ffc18e92c514663c148a3868d1e86389a962c4f9025e053406280c1036a15cc7139001022a2812947d2b70042024494752bd829a3fea824c5f7256646da6d8d2c118cf4124944436980622f5c1b48dd10bee319c18f84831e6e13e409f92c118d7433c8374c67803e319c63586210c8a18f47648f3b050a079434680631f6a212c42386e9047e0914416904104e209d48db8407004e222a1b4c4cf00564af41b485f12512237c46e88e123aa3f1c82088d5064a193c96080f7236e012c010823d1b62191424184f90a824b0e3a8867ea583007c95fc13f00c10da626783691ba94af6267831f0c8a17dc1b484e91b62238401092bba082020295cc01f25354ade26792b58bee0204959c84f09d1474e03a84830b121b12742c55902552f5e5eb80311e823a1477e928b1d013a1681f8e710062474c23684e911ba4ac4742809110d62aac0a682ad1c163a242a585a6a56302447f551d38ba617a42ee8e851d0e059c28391d2a3c713942d182d714a6021c01a8449060a3e7c33984250dc503fe27080fe97af00c47a08bd719e2353469e8d1b08da478c5b08b6309d2237c8ea92a91a0e05140558a851aaa18f4241850b0a0649dc13c82a700c6008c6964a859fae4754346828d1146018c2a18005150a04aa954d0c522d6355431e831f0906354427c8139250b152c2b9516b9fae4754346828d11460194031810f22d5478e2e985e90bba35448f18d5297af00c47a08bd71ba231b46348efd1d02007c94284e911be47540318279051a0a1479d8ec9066b18f484f86c504b2088424187670d2e0cd47d052858ba617a42ee8f3723c63ce25ebc02b00623d045eb8d9f250a4aa427452ad89623f7c2b852a988da23747e384890a22375c9548853255a1a3427c8dd9255f18f424152a98a864aa46c58185828a06147fd52ad91be431446e846d10a61a243468dd90c7a1aec18f87790ae23752954c5430a9643cc6ea52858ba617a42ee8dd51bae478e2a98ffc97af00c47a08369803e00ac236929500c2018c0978279051a0a1495485e9027213a446f88dd11c23f1c8208489064a035402185150a22143c327823d044e03bc1b4824710f22f5c05580c923c6031c23b850306264a14955d2771c371d2433f4bd79c7a386c5eb863d0436029c0f18014a5534aa431e831f090631e463b9278a5533b449108f4ca1f70a140f290faa54f18f486c52a589c6062c0424691a06a151434852a383160772950c79b0c06164c25e86baa53f1c6434f529d8586022294dc063252b475494a88df09d14a6634c86970a0a4a5e27f871ea52b00ac42188471f8e4104021852f09114a4e22f8306a52321ac5558feb029a0ab46a88d0725223552947c4cf08da21ac5538feb251e05347668e1b25231a34944854b25194a3e5558aa7055a3b42946c85311b94a2e04e8ff4a51317c4274487790ee2462427c38f11cd209e413884ea50f1f142e55057850a415a942ce3d228e3d4a941c79b0b19482e325920aa46323cc096519383ca07fa8b3c8c911c144368248060a1b7452c2bd50d589c617227fcd18f22313d1682480629e87152c4514f41899e13442698e811e7a3bf479c8f3583162482765c18b21a93a0e30b8613003a126424b84db114d353e2fe8592849f197c1ac417b89b6125a018c0311a9e05ec127812f049538e600b805c842b0854067403182f613140184c758d2a1b82638c5950ece1a7a018cc710062093c09784df1e8a3a0c07b803918ea3d0409a8e39228e181c24e847d1fee285a63ac2d118e300c4127812f1d063cd401580f718e23d0409a85ed1c72451c7a184d5246a144401084891d96232c32288d722cd01fe25c807f1ff531c679a803102f63a0c6388c75063e19147658021246a3fe245bc09110d5093e45b8d4f02f6093c125c08d10d5081612d824b040a3bfe0548358947f00248db4a23a1b6047a45bc17b049e21ac0488eff221a3b2c12188b709be00c474180f7007200fc24e8495147e288c4f4510d916e05ec7a3c49d214d3d160bd84c500623a0c6388c750bda17847a082111e8522de0bd824f10d6024477f905f04f213140188e8318e231d479a802b116e3d145198ecb232600840f28243008a20e491a8fd7218a3d0c31e8fcf09c608442418f471e8213e434a85ed221a15d245bd1930d1a05ec127886b0122417c35082b91dfe012479a846d00623a0c322831f116e3d028c9c17b049e21ac2628543232638e40558ffb025601fc9185239a2621dcc25f519382f613146388c750a9615347a08ff99e86138c108424fa326093c0bd84c52472353c0468ff8a47305ec0a68e3900623a0c1278f4302ea059c7a085db0a9603dc0da886710d24654820811b000648e2940c7790d8549fe3b591aca4a303bc0655193849e3d0c79a84d502f6053471c80311d0605d40b38f410bb6152c2889250a293008491a50ab8a2216aa496c49f1259093e63a8c71229205ec93384e32156065c1279127011a00b4262927f23263d1416e8695234615742ad893d0b86120c28580bd0e3e007430d86daa32731d40bd914924ce31c427190ab032e0234893927f06b2093c01686a1232549fe0168233045a3ecc8e3527d880e))) (q (ReplayFast.packedGroup 6 0x3f32a02c2871b51500e3af903aa803106c1d053a188361b8210ccfe51f6e09cc13784af043140ce2a593a1206601929ffc79f0b254ff616182fea7f7105c232473386ea1ccc19b53f987de16529fbc79b05794fd63ce86c0a7e7008c9f8c28520994fbe8208040a1c306040a390e100de005c2598084a5f7108402c805b25f604141168358a7db152c1c493af21a64b4a9f5c37d06b142ae2a290aaa7d304fc03253e782d64f5a9f2c15500e94f8e0f28fce928b008c4a247a58f4a1c7a44ec02711394f8601c801ca7bf053403753dd855e01c29edc54b07124ebc007929ca7b310bc0a080d0a7af0abc03a53d5885e06f21e6c43107994b4e34792d2a7a70df413453d18f1a1c7a9e7c8e12082455a9e6c02101014f2e26f8039128e12540b7850d0b554f268ea919500c2000c90c53c783e200729e2c2d701224b2a9e1c3890d1e2a729e0c0ef03794efe0978064a77b14444e953bb85ae4b2a9dcc8d511c14b7616b92dca76f05bc21481b8a76b135c9c553b38066125a806c58d0b1e1c2438a900ca2f3237c8ea9178895b100c44543cd8f020f32255c4ab002212b49d783892763216c4168274a75f0e2409d811ea75b050488753ab865e085a9d4c03903b14e9e0a79146a74b056c22b83fca74702a407e80caa74304e408d539f9fc20192324c6490c6e1c7a9cec4e301092f5e25a8bd6a7370fa43d7539989ca00e43308496a72f18fc26582b321b10cc610d822103da0cc438f44b18d1a0a2c1c484b1113e2164416811f001e4b82039c4cb056a01ca861c02b0a22430c24453958a9604d408d53938282176c2a281cea72304f4033529d9f6e3f9408e826f02de4a729c7c5f509d14e36251847ea71700ac1925389848601129c3c01f270b04fc91b5383810a077c01a803708954e06074851ea6ff18fc35e537d8302251a9bdc13f26f315dc9bbd0af11ed4c1e9838066a6eb023c9b9c18b128d4dc607b896ea6df40cc030536d870a0b0c13b536b889a0bfa9b4c79d0d794d9e22690b0a507154c2fe9282a6cb251c2dc89d0a6c704fc9b0d30700c949f693e8274a6bf131423e535d832604b244ec02911394d6e00d80ca95c32bb429b8ae09e8b13a413c8f44a6b3238c274535789d2213c02553558072137c24a506389ba418a9a9c37908c94d4607090baa69f0d3c19f8108a5674acc021534d82de3eaa9a5c2fb08cd4d2626793478bee13a29a2c01b04394d0e2f284e8a6830e9c4dc533f8982120a99ec6f11f3120ee41d8846a6770a6c033533982d2033a0bdd0bb02f6147a99bc0b900394cd637b86f31e114cce1de83c307662bea55ecabd2662290c1d28a46a6632af41d483af157d4cbe26885dd09d14cb632d80390a3e126a55eca45157a0ee45635321862a0c4c990532b942a372a989d3131b85254e3cb895295974cac56b8ac5074a2b2a995d32b158e0ec455f532b87560eec55e40db81be036c00e532982ba141c066532786260c64066532582c64c8e3cf8590a643058c22b879f07ed4c7e42c88e2a63b18bc422531b81ca007298cc4bd09722cb632b86de9657198424d4a1985420a7c75c4a15942a3c1414d8ec2942b0a541488ed08a5b0a3c6dd44418882285450b852d14312856298852f165911065948a150a722caa170c2e1044a110298bc4bd096a1aea92ec72524b92cce49c891e966312f425c8b2f8e9a1d2c36d403b8076125a50ec0a9018d1eee50e87bb165e14bc2958b32965f2cc429a8b388f7714dc3dd8531165d3bfe06780c906263bfa98ac52100b94c4e2888dc8a6231a2c2698852a61f237c944530d82b6115c0ed530b9086167a984c1390a96046a983cfe10ae54c163c3854b0aed4c0e46f92fe8b2f151426888a28b23164425a8596a603108416e52ff8bd213a297ec1310532019297dc0e701ba016297cc85b105a09ca97bc45306054bd60a587b2916b22d447b52f38d521a8c95652f18712236c4438272a5df13542889252a5db040c22c81e0a5d71edc53e52e9899601ba973c8dd09d14b9608292e38652031a970c68d04e94b7e0158488a5bb139404351fd899647f2362c4e5224d1af635e84b70d8922462db8890a5b7007483d823306b14b663b38769097d123e1c08108881b103424752d78032087a96ac2db03120222969c2c904e54b462a2889ea59f128401981d8a59b130425f51ad882646b2965c03909be021a816d02d0b514b263b287d6a1cb151487252c78aa6138425f52c580460a7c03152a989ca1b7a7d8c7c51f61443609f910d25114a4621287daa40f481c7fd528f812e062c0ef44478296111a80fc55321a92f5e25e86be866b12f42c7421180622f5c1088d4d1a7a11b426785f7066a407c67851d3806a112280fc4cf08da02449484e378ea6407c21e4c3f8bfa03fa19acb6116c613a446f91d52552341c61f8d51027e0184032802304f20a3469683351aa9310e28191d0987f02ac18f81510c7a2a146aa4a3b82ce01d2495c6990d2e0dae2858fa086d30ab431e91d284230da40188bd706d63bf42fb92171d92008410884e911be238482091b7001a02444358aab1fd605341568f371c6e3cec1ffc54b24d9084607b85f718d231b426684d109a63ce479e821114a60b5c0488f3702de021c4958025036a28ec8db436b806211b4267802b251e30fc62185f701ee13a446f88dd11c2) (q (ReplayFast.packedGroup 6 0x50423cbc7971089534609e81b8a8cf1a54a3352258ab24892a67c02d20f553361698089082e0c0aa65c25506560882a64c025233a2b62a63c12d063202cc8e854c5827a050c74d4fe39fc605b2930c03524c1530e2a581390aed53060c994bf9f5652f600b812ca9771d2c3a7818b0ba152de19794b6a9730a246ab54b782b60ff622983fca1df025c877822125ae087c124825529520c5c11850ef812e0c4c19590ef06a6205e01b8816a1df025c87754b585a60222a59c0970072251c0c38816a9631d343a78039093552be0c08128a95b52b409b81431cb152b671f81391e9d5286153863f04b2386c1108313294152ae74581431d513b4e14282891da552a604b82d30312020aa53c54b0a8a343aa52c4d3099e358aa50c09721fa528416782d30462528e22c8263060d528604b808701120c0401a81891f3d527e08091c6a93b133c2688d5e81cf025c16b946f25aa1a5427286e101ce0c0c38b845f0fad526e26984cf1d2d3ac62eb85ef1d6148560f29214a93304fc8645497898e1aec25e858ca8af12cca2b549589ae4b7aa49c4e305ae1a5487c549189a2523e2a68852a4ab15143479254a91b0954193548b89a6133c7b654898a96151472754878a9a05d408e548586260c541fd548386320c5409554819cce04e47034f938bca17ec7c9547f810a063c40b547d8302021425c8a40a8f7138c0c9808505de022aa3cc14b0302473c3d9425b84b6015aa3bc0ab029e0cbc06651718ac645c2a3ac02d0126437aa39c193214951c625a84bd0d8551be271818b011143b6271808a864f0c9c110473d8e7a0cda118d06521d9039e16b84e50d2a1c8c96e86e106020c0c04480e7084a0ddc118546d8e9e03a41ac4e1b8e9a386aa35c15b145e075aa34c679060d519e32d8722a0a3131c3d3816320a151962268306a8c703f48e3540da22e23729e1c13b2785502e1d6940a85c30d8c1704e838e1e3a0a87dc02321f5494e26a9252a3d347a48334933928e24ca3ecd0210fb14fb6174940ca66709f49f65033827240ca861c4d521854cc69999330a8c3133c94452a1898e4a827e8cfd128b54b4626892d0a22b09fc88a417f89c205fa6e9c4e31ba54ebe2a593ae8957004c2555391803e4e42865c2a12195286614c8a1886d3132c1b4545f898a485a85ac2a72169029e18880a690a30c4442854458c3a5112a09c4cb2825438604790e09657137459553258c064c92a2ec0e1091d4b5627292d494a71394529508f89c6423a51dc4c914754f9e26493e6a8130f94a04545b898a120aa2cc0e1205d18ce34d8632914f1d3c453545789761b02a2ac7a7098e0aac3605453865e0882a28c68f04e9513e3d386bca89b053ca08544b861a0c3c1448274a8931e9ca0b54478a8a16aaa22c7730d3d510e142894ca8832f5c1ef86ba955b2ab436d543f8aa650f62ff858ea8770cbc7d28a2f018d50e62628aa6a14b05448525437893e11faa17c4cf2715505e2ac81570b29060e0a4839103060492a09c2b500e14d0e0b2806ea66b1a5436f52818bc2144426a85aa9e9314342e44d599ab23d227e5c3810eb13d762518fca9eb747449404d59a6863d6c1528d590dd23d74a0b9334a6870a9489b8d58a3db0ae4555503b89b612fa21fc89d117610fa79fc39b09113c26263858e816f02dc00e4ed589a2175c2744e8d89a24d0a720c025236d37762a28576991f13240b380ab0ab247b495e4c8d85661b0a454c09125b9223637b80308ec705348a342a5854a39047ad80311bba024499a42a5806237742628f09191a3cfc26782a511ba13a4a0985f1207e3a32152ce411eb600c46ee8aab04f2323479f8c8f0d1a1ba41528ed503ca0b7c01084cf005611b47f28fc710a62094138827527161d8c08b8229080e40ec454888d05990a966ee8aab054a323e0188e41285d32366ee8f091f524d7c39d8031098a39047ad8c8f191a18c43748f5d09ba418c32d84ed22321c7c88d929b8ede1b6a784c49d1bba39047ad8031098a00fc94d86f71e1150be99a8f5aa5370b7c1084ddd806239047ad8ddd1e7e127437493a91eb937766ee801f0062133c94d8e41051a3d6aa12c28d2573133c95c511788da151426a88529f93158c0448fc928213d5e24e82109c8318f47204f518422445a720c031234e3d44a1794251e7e133c01584c3286a17a427488df11ba47547e391331eae390474692c1236e03dc6ee802100963b5411e90dd856643745194e41a07e377451581391c8206162af8184a86b130c241542fa84a3cfc01884cf005620dc7e392df0a1a50bc74694351ea244cc3de8f56a86b509479f8031099e50ce82088e125fd50c63da86daa85f133c82088e1268d50b60159132a857467c46354298056210c7e39132a84b137ca1254278ae613449accfdf26b15096a1292af89864abaa12cc8f191a140c28591d1284700e48755273898649caa10c09726e5507e09c8a2b26074754981510b8986442aa0ec49f08f9506e276851ca833151492a5417805a025496e54158c420c7aa09d0671ea11b8e1ef91688dbb1b8c25d86dc94470e243478a22a82302ac0924fa5807a3e92899c4d522651f663ec901508320fe236cc6d50db212fa71dd1b51c75503e197821ea81b0d8c39288011c6d502e45f8897050a0c72190c727064150261b794078e720cda409c81306f6) (ReplayFast.packedGroup 6 0xd62b20c2ab0d7a1e8c93b543d8aa60574a1e563f82b6114c0f0563d8f024392b1dc79b0c06207a94ac4cf252953861559368a7fb12f42ca440f813e103a1ebc13d02623554688922529c20e141ef83d727fa09bab1cc8df268d58de09891bcac6b02ac0a280c6ac670a1468b5631850a5202b17c28517e10f6e1ed80ccac5b0a14710562b850a3bbab14c2851db9589eb1385ef050a39bab13c2851ccd58961428e6aac4718fcae85621850a3b9ab0fc2851a6515a62b48852ac3b1e2c38f4e61850a3982b0dc2851a5958661428ed0ac2f0a1469b502ba0563482b0acab50fde2a8ab09c02506491e363c6881ea48f05a49235611829e3fea342c74d0e921a12b07c455060d58361898317042d582e27181930109568e01a84172b45582609e813f1aa1581e7cf8300ac0b20b4a8855a39c36568ab01cfcd0eb21cc42ca5103aa4e006401a9102ac03113418255ff88920c12ad1c21d10630c4cad14665807209243328830abfb3f1c4215019826206d480c8060abf70a8c11082ff08aa16f2afcc75724592a7e01b8a9eabef0e24970800f023157d622a82feaa6b1c0c386874b2a6957ce0c0812cabd305240eb4efbabd23beaaf8d25711b957be0a181371c9957b62b284beabd749540a19108abd31ba4775548d85465232af3d51128dd579632d906300761b6c556851f0e2a1f5a5f6cbeb17da0d62af1c2a305fd578638a87a8abbf1d2c36e55dd8a8a15c2aedc32906b1576600d80ccabaf0c4c18a83f2881f057420755d580621bcc6ac55d38e921d2c41055d18546514aa5bc2a3296d573e00591fa807b137432d803d00760b547cf4739a2e204b2321c8f31352207a0ecc6430e72088201ec4dd0cb60764342803b007a1d5c1ac82d585aa1f1c36e55cd871204dc10c9108ab9700e424a55ab827e46be3be91aeaa6f56ac0ba9536ab9315640ab8592a9af0cbca6b520d82a215649064f3f80563cfaa70c15129c1571ea588c9aab8b0b0c83853a38b020fda8c3c00b230d0cde28e870909da545c9d1815b066d20ee121883b12890e6ea4a802b0735570e26c94dcab731784a855247896612e427188332b721652293c527248d57060b78175214a390a6eec5db1bb905fe0c5817e92830b0c4a04fbb805a024c7dd55bfaaf636028efc3890431041e0168093020e477aa60c55f298156f60a88590ab770aec4d655b98f3e182aadbc13702623a22a8ac1692a294c8e0b49322aaab02a4aaa55b588260f5c47954af82961564a57548f89aa523aad9c58b14354dbe098936f2b5556c621c81bcab5f07b400e55ad8ab204b2ad5c131243156a636585a8ab4f24a41ac55a585223b72ad1c36f06b1568615d89a696632cc4849559f8072137c24b959da59608e4980559b8a660872accc38925a5565e1c2877907ed5656007894cab27138c0c5808aab2305bc4a3558f8a1a2324a4a558d810a005c063836f03ad562e19580ceab1342ec2e855878a1a1742ac2c6f11a8d560e3788f96ab03459c899557f8e9e1d2c2e5557d85921a3c0f2894caaf7062c46155798f0e04ec2bb55778c9e05faabac6f719f54bd60c092f4aae7229c24d4107820e096a258c54b096155c620a82dc9e933d2496f556f82e2222aab6cfc7285955662188ea2aa0b439c50f487589da21d4063512b826655648959504a343176c9c98141234155ae8ca9218aad31a2c26b8852916b1bac6b643d1916a0f42ab3c6e91e5555963748f12aac71ba46a455618a8a49b29edc13b27b5557e3cf82b8aabb1dcc1cf555b826655661c49486aaaf17a475355558156066aaa9c1670b1d287e45380cd01920dcc50f5551857228eaaa7c1ed0c3d553611e821c8c4f0e240998a5c84830904313554b826606f29a6c025269955263788d26aa8f129c2b855458bae348aaa1c6f71a49353e2a98d4eaa8301f436e553f8cb6126aa9ec3ef019954ee319871eaa731f2c3bb521f8992059c2ca490f8de235fa486c14d243d24263788dbc91d723ac48789088f734aec47046278c4e1ee44868906aa6f06d40519250aa6b1ec440d55338dee2e6aa98c545250154be3758df0a34b15348d294dca623152c988552d8dd239f292cc34f24b154ae3e285fd104154a60f19262aa4f0c4c18b821caa4b133c2688f0eaa470abc036552186320c4c065551f8de23acaa8ec16b057101b60b2806caa3746549ca5519865e032aa8bc0fd01520322a8ac79f0bfa1642a89d4f71b9554461619500aa1f0e1413b550d829e04aaa85c51129b9542606e8358aa0f03f405480ecaa0b05d4a795503905a5406346828720e153fe2a5813b096153f62a594daa9f7179483c424f894241a41278496a9f31ba46e654f78de23802a7ac41b05b94646016819700fa46441ac54f38266443aa58c4df296153c6149868d29dd473e2718193239e04b2a77c82d1fb6464c1719070a9d3152ca7454ed85864b2a43bc68d232621dc35753f9837a405c2bd4c8fa3060534264855914764fe464754eb865e0fd2a74c1350ae5539e00b84c902aa1ecc03b806ea7cb13249f254e585b606647d54533849a14ca057c0af0259538e264815529c315642ca4a9f8cba2a7aa6fc27d02660e2496990d3290d53760ba854d0b55536e09984b0a9b302ac0a680c8a9af02ac0a780c6a9ab05542ac8128a47748ec25f5301928e4c0496554d3829a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4cb20551589ae4aec6db8b95172617c4944814123a2237c35d90c52da148fe1538259216a48fca42ce1b23a14c461659515290a194c26b958f11c2410446e8fc7005611b48998081004236ec6db8db926224e9c6c35621815605b2a42c4d72b1e23747e394950a1a239c89088df005611b434785f701ee44cc3748dd91bee37f40a093c309c6228c0da8d950a8605bca42558fa5121ba46fb55158596419c18f84c10c8a563c18f86450a0e1b1ca8a8021172a2e4c5d45515a46a1bb43748e032a2a37f2ac7c09505be00ac242821101ee563c02180212c91563e3478839106e3f5c7e3942f0dd21b3c6dd94bd850641c2a42d20522b54aee0108283010220e441b8fd71f8e588c90a499b82d2419c283831f098218c43208679108a0bfc2ca83e50f4a123605680cc8597123416592bb1335512e0b487a7290a470a95dd2bb0056135ca258285297a3f947f4cfc71fd24852a5ec01f106e0202a25cc2b1852491a95dc01f0062591ca5e499b891a2ebc5d5899b248f130c31e84830a0659028e1c4c302d21e9c8338507063e1ac4638c4b90b29266e24682cb1b6a2eac5d784c3006218f418f84831bd613e4281850b028247442f686bb0ef237acb3a88ed0af50b2e16f81f313360b2c5d6d2db0061266e1538baf1756192c88584c324f11236347802b09ae11b4363848d0ca62eb4b10899b1dce32fc6618ba91efa4b0409f884b108643ec4168853014659fc2a1854b070a54347284bad891a194c01586c7175e2eac6f78db500420a1c5d48deb238607942368fd7233e0054b3f85430a96028c1c2950d1b1d2ea60b48507063e13043188641248e211463892cc9337007c8fa859e8e53007c197802b01aa010c11e80ef13364eaa329c2590c8a5742246c031091a007c14494bc891b12346f78db500620a2c26b846d0ca637ac0a087872d3e53f46f68d8f09c6064c2af915b2d8626a4440958f0ba1194e01080310a0e13049068d8f071259fc95d88808c570de4084448d80620b7c0f99221059607cc01884d708da2ea45d68def1bd60a2ca7e87870282363cb4f8ded09c6064c2af915b070a26a42e685d10ba614341c388c729290e1e347846d218a24547eb919f0af61abc97085470a921ca40f4862a85971a3c01584d7003e0a249c8884b1086211c4168fc72082512c9c580430e8a194c078848d05960e1c13956238d9e50ba96dc2592c4548fe12c960ca313138ca65821b15b246240f592db247d5b7612c863f06015b6e8788eeead7f5afc09556d98bf617c46bb56d7832648148e756d58326022ab69c7b5103143562af819321a9241e153937e8c5720d4483862aada31de42bd56cf803e4ad2b2fc4c72cbd5b3694a8062ad971e6c35e56c98c7a5382b63c6cf24290bce04582f3010952f68fa93908d971794365475d8eba52f2a27c2ab0c7a513aa5ec4e32cfe48541c283890586342c0c994bcad8b152c6b48d0b09c6064cb61c1e52a024b841618385297b52f404556c189ae1444a1687b7119621bc2d456bf870a59fab5ec2832d515aee2a5838911b6221cb3f56758d1e59d40188deb09ae11b47f2925510a64f0cb3f8ded0a86363c1c281931fc6451ab5cc55f0326049ab5bc09121e15ad61c296b38326456ab58c28524295abea7e8e1ead5b02aca8656ab83ca1a2c8308fdb105a1abc10083b12cfd5aa61c4967ead4f152c09a91aead4b1b3c9c556a388da1514937d26f285950ae236942d0a8a50aa866c02121995a863c3857aad3f49544768ddca19b020414f90ccad3b04c4032569b81562a12b4cc0c304411b4e3698270ad2f02f400e5695829a21aa8bcc02322f24d22481d0cf12055a4e8ea88df1d195a4625c812cad1f152c25594daad1b21ac02c80c126bd5a2e09b933a8d9715340ba813109b24dbc03080111086234ca4886cb0b5d4cee011933aa77b181c9de52478a0e491a04ac095005a3d72a21c68f03ca510ab44c79d0c095a1e3648486ad0b134cb1cd63900c55a0e0708522ad030b0c90a567f83ca5142b1cd1d52c715196155946480db0aa4036567d850e464a96dc2d325b559263748dba91fb14440ba94dd0a9a04cc47d88fd232a2324b24811aacf70a2cafb526189c64982b3ccb89170e0d62b3bc2831ba159d61418030ace70a0c5ce56718e1e07c2b37c5f10bae369aa40c13f290159b6817858eacd7160c06555e9830257a27e1c7091f85518e22f860303c1496ea31925aacd30a1461b56679822304c1ac562d826204fcb165665826204fc72656638d321f52b07c2ab2c1d59860968127029244c2b2fc7a72b911e963c987a4ac530a34b145621851a58827c9c5f11f2559762f98f7aa0271c34809565b87762942b0cc28d2c3159660ad832f07e558ce28080ad0191587eb19813f2c3d40ae815813f02623432616cbef027e30b208cc119023a003c2578274acaf595c09b81431cad595e71e81391e9956deadb8e3d027a384ab2ac3ed019558661449618849309541248358aca70a247445651aca204f40a18ea6aca33a2409f8f4cac9f349409f8d72ac9b0f54096564b91922202730c2891cc12b060fb8ac0ac9300248994237a5b608dc1ac54978f36180ca4b561b8512586ab23c289006159161448d5490ff0e24b2143018d7a1afc86c830706021a5c409887f0cfd590e25384a922d9545ea8b80cd0632) (q (ReplayFast.packedGroup 6 0x1a8436386e70eba18342dc85b70892286c17982d306b21d5c343881b0c4219143bc90812c321aba3aec01f10a2599403088491fbe431c425882d20c200e426f849d092e196432f95cb0a2e146c83d94b10eba194c5b6882b1df603dc0da816f2a22286a5b6c455140b42043e4475dacca00c4150875d10563e049828e548ebb00e426f849d092e197cae5851b20f652c435084490f921de43578621090211fc7ff84b50f821d742e648518072137c24e84970cb2197cae5851b20f652c4055819328f6007417981f10c8a46223c2c01f05a22144303803909be1274ae58497114e197c32c801d140a599444d8784940b00e400e84df093a125c32c865f113600c409e80610072137c24e84970cbe196400e889b00621b1c4248fdf0dce0f5c502489b8ca607c23c2c607012a00c40b682a1143e2634526850305de226a1ebc039003a137c24e84970cb2197cae5907b29620f5c1a1834f01d251fc50d82f503e21e1432987550c861ce2511c5b90b6e286c40d82d32319254e3cf80308f93208c40f87570f920d623c6c4490bfa254c38f87c10f19283e15194ea940b3e049c98f86925700342cb48cd893a1ee244dd381143521462f085ed1ef520ae2f68f8090533e042ed8f868f73191449f43d78072137ca58844907ae1d5c3c2d10510420b4c2128a1a8ebb57e441046cd837a06d41b18405113512c60b7915087af162c1ac82d30115035e139809121e201b47f580a509ae11b4a1c8aab2d2a09e41eb8e891d4e39ac06b8e1287af09cc048886b025e5a540368feb014a135c23686e91d3600c42588e0e84e7025405282731a3e0f5c04a8b5716aa491c3748d248ca3491c5d443d7812a02941398ceb1a3e2d545ab8d1b07ae3494261863d063e120c69084f90a06142c2f4814323a242d435d8d170ef24cec7f0857a87af025405282730dd2347a1c3c507070d09ce05284d707ae09cc95c86510d9a50943298279003e00acb1284c30c7a120ca708bd70a06142cb1384e911be237447091d51f8e4104515942f008a04bcb18864f047a520c95546cd851a09e4730965303b3192c12c937f213e442c0ec85030f71194618f863d0c8a1ba4b124387815642940a891db13d909ce0528c09180a0f5c00f846d0d8e09cc9238ba91d3e3a6c1c3956926150e1e2a2854b1d3a4e9c70742738d1e3024602801f09ae11b4018828904e63a7c261863d09060c7c281850b1d3653148e895eb00ce3a7442184e3070e214a139c03105121a3c00f84d708da194474d94c52bd610d474e884b108620b47e393c32ad2383c2a180ab032604b41c296a504e5194601882890a0e0c7c260920d0c42191487a86511cc90f5e0528da309ae1a3c1eb86e91b510f5e5c88b8d08da130c31e8483063e13e4281850b1b4a17a48e886bb2d461de46d3855125590e1e2a191a2814b135c2368095014a0e1c0488feb00da43c44358aab2d2a04bc13c86cd0dd20f5a366cd67006235aca7e8d0a87af024487880950d1e3fac6b9806d1aaa0f5c688854b0712236c5118887001e51421ebc09121e202543478feb1ae61d8c055814d1af2422c03792d11a6e12d441696be870f02941c384d7012a0f5c36686e90f0a130c31e8483268e13e4281850b11be4754862875d04f2427c35e87790f72586cb0f94e100c25b64011857b1a651ee612c960d29091e166b9964f2512237c8ea875d00c2008c69b86532c891d7603193e900ca008cb0486531a651b3626b83d708da02545a78b4d19ee17c43748cfb098618f4923848319e213e4281850b0d1e05048e886bb0ef25a7c9568cf90aa3150c208c4e323450f5e04a90670a0e0c7c260863d0c8a19e4208934711be47547eb83d7051a585a1ebc06300ca1ba400283d6870f02540528cf516de2dcc26b846d0d9a359c09f83871a62008c2a88d6b248e586c018868f00ce57ac42588431ad220b43ae455180460254236868b053e019c4258843105a55a488b85432d890e1e04a8b6f16e607cc32985510bda0e1c6b584c30e03442c49590b4870f00c409f8b6d16e2135c236878729fa5a7c6858d690156157c0c984e3025a0e144d483870ba2231c28695cf09111b3604a80a5063e18f46b58cf50c8a34c414f80230c4213042838b6f16e61b1c5d4920d006243d4328d33b2d56212a2a8c28d05122eb46b5454f80464432208c6e919f50b2e3768cfe822718ec98e40a585960244878806d1fd650e4555969504f2029437484d7268e237c46e88e11fae410408993cd1da24f0c7114113adb63d34b548e56814b00c455582792d2a3fac26b846d0f7202947288f7d01af1a3cb5d40a580622aac13c886b025e5a540528787004200ac26b846d03ca53f45ee8be10bda044c2bd857709f213ec27e854928b61884b5588cd1056525419280d710a21944380411389ae23d4476882d1fd10296345802100622aac13c9695098a3fac01584d708da39346568cb129b6153c2a8854d0712079407b85431ef659fc271888111063f9425f904110e6232441489132aba011c19280a5022608fc1228651140a188435786cf04021b343c283bb08220712502c86b098a516c7f980c5141e07dc50247b99dce5abc77142cb89ae0b2cb6782cb012a4c4426184d7090a0b7c31e831f090611fc27c85030a1648fca8a821129c2563c01087b925121bb46fd558f972a) (ReplayFast.packedGroup 6 0xc549124585a09628aa0ddc30b03762ec4048814d00de12d4a41439d8c0e25ea0ddc09516ea1794268831506260c6400f84e911be239c8ea912100c2018c097813d04f2504463b816f2bae10a40dd80ef018d05560aa8b12861741ec01c8c490b0a0c2c1ce8b5d0c0e1c741a585251892315c5f98347062a48945e9819b02ea1444547804f13250e762c28c570616174c5f98315073a314c9128bd302ea28262a690c2940f059c993439d807e161462b84d1073a2fcc1898ed51b62237c5cc90c5232a3bec62081411bba43241d884f9290e460c5e94585873a0c2c2e98bf30b0a314ca678b5d129231242678db125122e6446f88e7218a448477d876318822f4c0a0854b0ae615dc27c83bb278254824a4c03920f52406019907a917b023403748978abe473a388c35d074a22f4480458586160d1c19e8313063217f42348c61112e1614077966b018d16161ce830b0ba62fcc18a922517a61c446208433026616144a481670b062e640de886723aa432cb458c592216307a4a4ca6b07622972388c349068e0cf43888315062605a49d195168b0b0d241a3833d0e220c4c2c285812a2d225e19e830b0bfa1c2c3ac8c61068e11a41ce8bf306962d7408480f71292310444b8975100225f24a4c315062610cc5038a0d14260ebc2c289e6912f3bec050478982ae2c4a393c33d069604221ced4cf0616174c5f9833d062e0d2c189831916ba042407b801d1412009401c8c49099e13a44709041236e012ca908021047a11dc10e8c1e809f013c83d430b97e62c341ce8b090bee0d1c19e84690fba11841d18b9917e60c5418989c313762f844ec875f0e4e3fa41f389ad195a1a843c48949112e0a141854fe9931a04fc0988c5316262f4a656cc59051a26b25f0c79f07d6314c09f898c96132fcc1ce8b99161a0c541898b0918822f846568c530be204fc4e189bb131a0d747f489d907e226b483590752816240283ac9ad0e2e1c2c3ee87a9050a18fc60f506b97e632b462985f1161a0e745cc813f131a2c246208be11fd227641f889ad062626ec18b89d503f2087c60f4fe9862626ec1ae831513863fa43fd89009fd31c9c45e4cad97e62c345848c41062a0c4c2fb8cad0ef205a41fb4cad93b21e7c3d38c610de631625f0c5f7138d2c265f9839d161a0c5418983a3161226fc4dc89c7075a0ec42fd85f1134a272c63093f718a52c265f98b0d0bee0c5418989c3074a26ea1cecb0d17e61c5c3858347067a0c545f0846118823fac62985f116121ec4974814d073a2f4a5f0cb0d02ca21aa586cb0d17c232b477dc33d06960c4c18c81651cc304240634cb1856a41aa656c31306320594063804d20f52c4e2ac9482961b2fcc2fb8cac96130c541898b0d19622c4c1d28b0899630c5418983ab07762bf2586c31506262c0458683b1163d32b66208347067a118418a831319622c0458683af075a299c6568ad099630c5c18a8313063232c457e83b9076e29845648069014200b400e4cb186260e941d483a715862964656c06917c3533c0504bdd96ba1bc45c04bad81920dcc0664ba9851257aa3d0c4c724ee1e8435e489b8072137cae58497114e197c9e348518c7646a2008c6e900211e360988e448d9b488470e4651851651421ebc44910410f3e28d85170cb2197c3c640118022138c06b83d71bbe02546ad801f1926324464b8c950d8e0b7c1e78031274e390c09880611096211c424882d2082431c32986511dae3d7c37380f701a217b40da816f02e605c4a88808b004a01041b1823f08d50f3e6ef80951ab6007c6488c950d160b7c09e82a100c2212c423884920c222cc82090c71fbe1b9c7b388511ebe1e1c35780f70bda06d4a61816f1c86456c1c291b722ae0f3c014802703ee1b32428c507063e13042a985fd0ebb188483a858c8023035c1eb8ddf01ae3d8436384e7012a356c00f8c93192e1a2c3ae80310ca6194476b8f5f053e4b0409f85450bb64d8442588431092214c27c8fdb00223f7c0098e430aee02ac0a780cd06361aa4100475d9ec202546ad801f027a2eb40308f5f10925704863915087af0254a5884df07ae33d45b7885111364e9c68581310eba359c2f68095274e342ca5884df16de1d746b3854b0072127432995cb092e34c428d865f00460a7c03388491fbe1b9ca6185731ade1de427c84550f9212042db86691035226e428868b0d8e02546b484d9012a2dbc01c84df2962127432895cb092e359c28686590cbe2ea468580ab113521460188bdd012a127442890671a16359c3c385ed298623dc86790ca97bb02546b48bad05a2359a5d6c2a1027a1a2c9c988ed11ee5064867800700cd288e856804a8ebb141c18f84c102d2154c91192cd0b2a18543d243d7975a1d7401c84df093a572c24b86590cbe288c1eb4b6d81460072511c5170a362eaca5886e71be611545b690811445226e44d801c975b2eb401840119f6e495c0089218975b1d7424e90671bd617b40a0878707ae21446c7854b0aee23d4476882d10ff3edc145887f27850f5e3ae849d20ce37ac26f95cb0a1a1a2c3638ded0c0e229c26c86e7175237cc1eb8d8e9753176c0ba91a529ba0044a8d88fa872b02ac1ca950c8f0b0504b50475d8eba1e12415c2ef14351d7600f82d110a25994030884b20c200e426f849d092e196432f95cb0a2e146c83d94b10d16))) (q (ReplayFast.packedGroup 6 0x13e026804f173a06ec0268b0f158e013c16f8347067a11841a4871d0696533c0508b61134a425421c8847054a41045668c6909be4c0434a865b24d64cb2566c2e901a9013e0dd804d158e2c3c16f8347067a118421789a50142013c5664b5584fe09f45ce4b0f84f201340dd8b0f04f609cc5c94b0f84fe06ea563c1bb158e1bc460b869509861be460e863d0f3a1aea586c2b104e52c0e158863f23c92b1e5fb81bb158e10c460e804d171a0a54581806523aa237c86782df161a302c2f484e920de133c27c927317f92c361a3833d08c20c54189879b063e2b2c32582b6958f0c5c18c801d009a2e345fb8ac716070c540a18137181648945e54ac7809a2e340dd8bf7052a01944239041004a0b7c1a3833d08c20c5c189802d01422d5456989a5003e011435b954d056d2a3e19e834b06260c647304a3d862a0c6409289e780ee41ea313c64f266905561a3833d062a0c4c1f983fb0f3a11a2026c155098a41ec3138313063205949a1804d018d189e77d8154834f059482f4155837628f40aa86f71909055651e81bb151e0b7c1a3833d08c21c5c385842f02aa189c5694155a99e06ec5478a3d05be0d1c19e846120f60d2c189831900ee055414b8ac700d239820d1c1a3034e067c53341a39422068c4f34ac78e2e1c2c18a83131596189e4c987b082ab10bc38b870b062a0c4c13e862700d22b2c56387b1071205545f34627862a0c64092862717cd2b4e18a8313139726e44df83b113952a5e5c08243187529a65b38243184928f60dd8a8f05be0d1c19e8461147a44dc5b08bed18460084121907b004a131401c8c69099e011437890411916238434a84e50c7a4a248d1945b0d7615f463b4a3d837610bc13e8a3d226e06ec2178bed067a0d2c189831916b2042407b89f512ea01a40634a3d837609f45f6907b05be0d2419e83150626533c1348a3d0c7a27245818ad3161e0ebc0348a68947b09f418a8313161a01dc5e98a9700d228f25e9c27d062a0c4c18c824303ee2afc57d8069071204945a84b0d933a07dc4dc4a8f83762fdc5868c0f17de0a3c3468c11151e2f4c83d8025037632b61218021008a32967e29192981f2fb43468c10961b06ec5868bef17da1bdc6084bed856609ca586cbf703760a3c4e08c11161a2f4e89b8b54961b2a3c83d80250376090c010804529de20fa547d07b004a13140dd86211f522a3c5aa82430042011437c86f12082307460b88e10d2a127435d8bfd0f36133c97f8c0a951f1884262938c93831bdc0dd49938a0e281a4bfc3b125c125ce18a83192b5923961548a3a86170c2c04d8fea86170cf41a583130632059c7304273862e0c4c325821e84af0c5c189825683770c2c0dd809516aa0c5c18c8273181e13442ee84e911ba3f1ca1693e117f91c9e2749167285909ce04a833d0696042438e831504e60244a1c8aab112e43c483d8bef04f20aa45e58c11007207945fb8bfd21760e24267897313824b84297882d11ca13a2139c09516aa2e3400f907b00722ff41399295182e018c142859f17de458c60841bb86160c5c18c81bb0e4e4f8404a831512fe2de45a68b672d66133c5a88131067a0d2c2fb810909d2548446f84f90a0e43149428b7492ff02541a48347067a0d2c18a8313063225fc2678971176a5accb3c81092a42031c2fb84f90a0e04bc5d892890a9645324bfd07b004a0c545d18c9d003e5accb1b8bd892e3133cb6745858bee1612393c30b012206ec4c990f105ae4b2c04a8aab05525a543938b5116ce2df45b0846d099e3faca7e8b748e4f0c2c55582a9098a43c438b870b1fd61ec4393897101ee2a3a4b8c315062603dc4b88973076225fa547c21112ed264e0488317062a0c644c9889719be02949f08c9c93270c5c18c93e10122264c05290f10dd2327a4c9cca5099e02448788347067a0d241a58bed1fd601b466a854b161906ee1858347069616640dd819b151e264c0488a53128e3fac66a80a51931264e5478347069616640cd84d1012a0c5c18c8bd3195a2d347f493e113253fa6098854d02ea1794268809505ae139450d8b6708da3fa437087b50b5e23ec8ea91951146019413694869fd311b43448695291e2df4421842a995b15340ba85e517e62ec465690c31745338e93688c6995b166438b83470e3a0d2c4a38a1b05ae0bbc17a87db177e00445dc86ed178a1e6c28f86bd103619d49aa4bf3803e4dbc098800923792f4e04a8b51170e007c1a48347067a0d2c5e98bed05ae286c95a8bd897a70c5c18c80a527c22f62547c347069616640cd84d1012a15145e98a8f12922fca5f0c4d11b612a3e2688347069616640cd854517a602542368cad02ea2a3c5a68be111f64a025f0d1d5218a45ac5f08b7c951f11b4242854509a23b546d888df11ba228c7e3868d151d32b65c38db116a12fce2688b671b622e8a5e9c09114a6251c878806d161a2f6464f8c6905165a3a586c349068e0cf41a5846d014a338c64594db17d9264e04a8b81014a2d9a0ddc30b132606ec76a88df218a47542688095161a2f4c5be8be12d6e2d325f0d3e929320a1427c910b16b12f4e8ea8545012a49b40038b090b3e2d32586c30b132606ec76a88dd1f8e237c2a284d11b6225245868b09174611b49364b0d951e2c260489694951f2e8c5dc80a5285e2efc535c64f14270b5c27293349327) (q (ReplayFast.packedGroup 6 0x29761db83ad14b92e365c68bb9163a1fbc5a24bb98fda20145924b8d90021ffc3f38b2081bf037406f8084970b1a5c30f4b81a05250da07fc55301fe40c446148c589824b1a349c08708420212312c4cf005600840f2827b008a20e441b88711fae3f1c8c981fb20e25404a1792df0c1e1cac34986250a1e23122ddd20100b916ce2dd85b3097d2df626f94b296eb04e40304b67899e36c22f9c5f32b612d563988758961f09fc9f4485d90ba221c8b64ad3a32a3f5cb2188a2958f096412b4a97a3aa167c003916a94d300e426f84969297252c13a49c9862a0c640c081450249270627090f8935f0a9c12c899d8c7e08824ccc45707e922ee01282c32b2501ce0af8072913b052c58947898d2a131c9634627913a22ea1d7cc6b14550c964e189bb07622762139c04d04cb0c4c18c932880f71314945404f809e01ea0aac4c3075d01ee03d8154842f133c883407b80f6017c26183170632007401c8025299e085c5ae862717ba1be431e86950f12436210bc26522fa08f410b92b90649099613c827304c91e265c282a5854a0902313c04d06320c4c9948b7500be2c348858b6116aa13e40a180650bd231aa192ca691891085e18b83130c96087203dc4c3009a0c947fa807b062e0c6400e8039004a0c4c10b432580f60c5c18c801d007200940268313011e085e5d18b93161a192c5ce821d047a133ca678b4d009a0c54189831926522ec42f484e911be237447091951f8e41048998045176a000cb5993af170d01ee18b8319003a00e401294cf009a085c03c808f00f62d345d18b990042090c0f2827b008a20e441b8fd71f8e3f3ca178627177d085ea6784c3062e0c6400e8039004a01341898217169a2e8c5cc80210486133c022883720823f1c47084890a1a4ca45d88ed509d21bc45da86f90ba62efc0c585cb0f8a2f1210bcff50099055618b8319003a0094a67804d16fa31640aa8c370042090c022883923aa251410b4155862e0c6400e8039193e533c5be804d02aa09e495c8217a0ba2ee20aac31706260552027c04d062e0c4c18c8095012e007401c832516fa327c0278c3728722ee400f96cd04f2096410b404f862e0c6400e8039064a327c04a8b7d009a025c010804f04f25b3483b8bb8809f02541928b7d004207cc18b8319003a00e464f804d012e2aac0278bb8864b2664189804d012e025418b8319003a00e43c4899d050a268401180250c7a26bc0fb8325208e2d9a4cec04d1332039c3c490f7062e0c6400e8039004a0c54189863d133a59cc229815b07e526663c484c3009a43dc18b8319003a00e401280970e2e1c7413c89990c7a120c4ce869509ca0b5c4908241234651bc0c0857d0ac926765d184cf012a2d34010804d012e1c6c3858349067a0c4c18c8bbf0cce1a3c4ce8045008608f4077867f26521d645d8845f2d462ed4300928e933b20e441b8fd71f8e485489982c328de2ed24ccc2790f12008c03188472082433c15581f309860c5c18c801d0072009404a804d067a0c4c31e848309f20c945b3804301de4ca48e68c99025e17a483743258046018c4218fc7109620b404a84cf064a193c50992952d8e2e023c4c04d21ee0c5c18c801d007202543c48279054e2e4c5ac92b918491e26261804d21ee0c5c18c801d0072009404b809504e6039c5c98b591876007c31e86bd060208f43769047187a0a243ce8c22875f18f487f4347862a0c640c0814902490a963ce82b684cb09fc1428c1e8377090c06a404facd25b32026d07b009e2704a678b7d1822013401c8971193d0556322821e809b013402789c11771013e152804f158e06ec37c86f1068e339c34a82651956133c1d78cdb18ce05521d7c567075d0d1e0dd82a5009e013416f89990f12267434a8347069613944dc86e10f8a066a4cec04f13321e240dd86f113922c3c5638beb0262019442390410de20b7c5869137152e455c5ee4999809e1e740dd86f113920a94563804d05be0d2419e8ad319aa04fc58691370c7a028454b82690d7a26644c082e507ce2672569c2a50d2a2b4c26684d1099e1b843e2826519392b4e0aa91d511be2b1c9448ad2937313944dc8faa95a71a540aa91d511be0a9456384e90bca139487c8ccc82ab27240278b0f02aa06ea4e4c04f009a06ec37c86f1178a2efc3ce86b8937342cc044415585be01944a2812f185a0ac40aa42a5809e0d240dd82df068e0b7434a86f9054a26e41d7ccdb0f4e0902152c1bb0df20d2402782df068e0b7434a8b0f158e01341d782a511be47549f48bc513731e7412043af958e17c42b381bb0df20b7c1a4804f068e0b7402684cf075e1e741a4834705ba1ae634a8240875f0cf41a58cab259e042430680a1170a03dc4bd42a5a5122b1a120c4c30c7a1aea027c1bb05be0d1c19e8461054a013c4a481bb158e10bc587804d05be0c545d1813d00ca475446f94cf014226fc7468389193a225c5ec404fa99e06ec56382a5085e013416f804f056e07cc1a3833d08c20c5418980a115a626e44df86b70d6a1ae44e4872b075e0e240dd86f10df21de42678ac7009a09045c38bc5177e3f543cd8bb517623774566d14b2511090658780651086211c8ea8fc72082237c0dd86f1158e1a8416f8e8d159a0354120942e959b2d445ee8fd516f10a96a678b61054a252463442a5809a2e7400f92b7158d) (ReplayFast.packedGroup 6 0x475407b88e12082012c1098f050bee4b046ec945f0a4f12749aa8a6901223ea430993651135084e1218ed1093a23348538f4d2582376204fc09f20ba376204fc09f1aaa084c7a68527042e1344308941f1c7918460e286111e0a1d7e0c08097128d184616f809f1aaa084c7a68527042e134497f88df23aa3b3c84a409f813e0712293c1c50a4e355404fc033093e437c04f8f05259e3fda293c1c50a4e4dd46ec452784263d340e28f391456475446f92ff0a43134c1308f588813027c7ae421385a207161098dd9038a3d3420490971d11102679d84cf0bee13a429084091aa914864709041038a3d3479d802b236e00849108ed0881307147a68213224a37620e2c2131bb213140e2903f1d11071679d84cf0bd213a4473912111c2410446e88d31f8e237c8ca90c5042637642368c87190614846aa802b01ee46dca1792df285a012c00185150a1e085c11387631c7a047e2a58135023e046c2b988a30aee0344204875f09fa18441b181c48a434314262846d011a00b4435812f0a4238f42a5857311461a24a858217273a138c0b784bf0a4e17042da89d28a430234b4a42139e76133c29082131d1223a4b678d5491d33a2426785f709d2237c8ea90ed00c9084e2908f3b099e11b41098f4d081e35542f484e911be43ac8ea91951c7a09b603080650a96000c451826d023d084e2908f3b04263554207c01f252a28aa109c15d0a4223a48ea806100ca008c768831f0202141c0678213081e3b3a474cf3b099e237c27485dd23c2085a290cc89190a43246aa90ef041b04bc85a95b72ca223a43d9831f0a0e489443280cd083a148410650efa192355487791652cad43be86490eb1aa943b604a8ecea1d700b4049947ca1933cec26789711d12432447f8f4d25fe061446e956d042d43264b88e892cae1304283943d1eaa085a85ac0ab2b6d3fde3788f589eab13540158ce78bba339a7a9c5a325aa08c2127c033049d3d2e23695689e7359440c296569e07140c88c4ecf851a09fc7824e8783262ee26ebd6b523f5354e27c914c9903193c36e4217842e0254781821700621bdc89b8f528c4b127c019825f0c8a0174a1b848109663fda1cec4a3214d085e0188d53042e0e747a986251bae023c0488e871e06320479c802b099e42d47a5928911c241048648f55272e3b3c865c0212711432610b86251bae00c404886f11e0542d61ce91a71ea52146317885099030e740aa8f528c4b354c00f82170c4a42d47a592bf1d0e025c64050b5a16a0e7431e8f52a16b0e747a984c70062354c00f862500c609e485a8f550dda5b2c6ac50b59aa6007c0318279073a43647a94c81a2f63c0a63dc01f252918960188d53003e189463d8ecf073a49d47a94c7d83da19845c24c7b908e41041ce8f531aa6320463e90b5004a00ac79c84df18f63a1c864823d093a49cc31e8687092a43ac39884ed23a143268ab8d5298f7354c10b809718f63c0a85ac8472082354c00f82172112090c7818097236e3a1a446c15914650e761ce8dd7042e00c4048888c9fcf3f3c0028080873b0a346a9801f0062320463e80630dee1bcc3748f031ab23d54312803d893a00f210bcd53042e0e72446c6f71e05085e2618fe71eaa12dc25980311ea613146eb801f111a3c0c96e82d7216a009401c80631e72210c7e38216a17f4b7401a82d7299a581a7f3c03109861ba47a9439d9fce09e485f839d15563d5c8cd8ecf050a375a7f3d0bf073a354c8648dd71e06007c03188431f8e212c41690cb1eaa43b490a868f1d9e09c4153863f04b23f9a876c03105861b3c965942f1e71432e018806310863f1c34a92dd05ae13940128039042e3ce2864c39d1e0643c485fc39d1e0600c46408c7d1ea61bcc3748d5921663d5285ac27915560a346eb50b3a5ba0b5c9658c7f006a0c0c182821104b23e7c15f8fa90f8e19b436e4c7fa5ba168c8e9439d9aa60e746eb8c7b8062007c37b8f5304fe018c0aa8625a52a3ce21cec0311aa63fd4743862504863b3c322945b0bee03dc7f58ff3073918967fa8e8710d604bc0188d5318f631fc2fb80f7009620f486381bd05ca1bdc7a98fed02aa3ce43128ecea15b133c959508b85661afa83ac6db155a2ae221cc4391ab112ee25d86baa0d7192c877403b8076439a825c5b921cd411e14c95a4a07704040ad81d699c715146715031aa06212a7f4c143267528667eb9500942b286450a4f9b90023e6a7e2c7e70fde1f845914f9b8ff62d2277dc7df0fd22c7a38ec34b0e3a147a647c507191d39860a09034872b158c1ca4ce7ab0213a266fd133217e4a0266dc0ab23d10f6e1ed941699ab1e6c8ec4ccd811a497a655c62128b5327ea2d905f0d6e165264cd45b0d76322e27c91c898ef138436f4b818d3212ec019941d170213b424a4c6b812e035a61ec55f207530de94c92cc985b1c7c28184f69847217446d4c1dac16064c44b803729ea022260bc55321e530468ea8b74981f064c2e64c0b8abe468a5fec8491fbe4442567c601159d255e4ab885297ef56440da4befa27623125f6d0c701a12fae09c8a2a97cf0b0c8ef4bdd803e019a5e9c15327ad2f162639282977300b48764abd80ca212c42490611fbe29767cd86ae87b705a405583db2449103e283840e91d709ecabe4337866e148a307c7450c1e23aa52bcabd2662297452a83a714ad)))) (q (q (ReplayFast.packedGroup 6 0x58720fec203000a07f2532d1951fae57da52ec3892ab6079486992e091fb135447e49cd9fe64d7a004c5e10a9a05d426a950b19be23ec004956a9273142ca2d491f8c2e07c2488c7190e261592486d0c5122a29723a9c68d0d671354b51461d83e21c64389861d2bd9195653287528923229c00e849101d6148a30ac6fd123e244449c86550dfe1d4a246c16519610f4e80091310156158c919434d869a0cfc13443c7927a48220acc1591e3d0f0e42e88f6832b157c95e890d032a2f4c91c415987860f4c79684c5091a056479381670a0e154c64f4159891a0f0c0ac82b31d8e18544e688e120821acc6a5802102aa3c5404083c71cfd1ace1e1808d0d65273624692ff0c2b133c0aa8f1482b312341e183d31e5a3184632905f02b239fc30a928909a63ccc8648735927a2f5a30ac3c3029a38d40ac8e7f0be2152c097848d11be43142b984f90a4318f4a2d448d9e620f0c26283d31e5a318463284e30a423c9c51d81670a0e0c7c2a992cd0b2a185496c87350f561c7c1f7848c8a430f0c359808d1a96417473f83d31e5a1d8c71a84c518c6317c09a854b0be2273446f90c5232a21c47eb85730aee13e43c3945b1ab218840b293d720be3b1c13c80210dd214848c9939503ca498c122822502e655ba4e6c3c320ba39fc37492891e66133c1308f148d670f0c26283d31e5a3fac7fa93df10d62aac9a18f271cfe38d409782791ab2152c2f886b31e621e1c2bb88ed1f6e1ba479984e127b51ace1e184c51fea39fc7f58f270be24d0c6ac93df1c6a0f4c7968c6118ca3fb476381e50712152c555827910d604bc271929d11da15cc27c945b127a1acc8d147278abe456cb0889cc878743bc6e787271e4e3c5478f84cf0bd243cc73f813f16ce4a246a588df094647549f4903f078543ce26783d31e5a47841e38d4aa1df12740aa93a91e623ccc3748f1ea1db0a7c82650c98d2a13848d150af89f25b4281fc4c3233611f476384f9004642bc83747279b9e469c79883d31e5a305c73f831f20ce0b4432284a31e2a3b1c8668d4a87a73c7c268903f1e4e1c9c78a83d31b9e417473f8ac51a964bfc4739121219238d4875c13522a5432681f8f271e3e13443938f1507a6373c5628d4b098a4bfc46f90c520ba39fc2a290c91ab238f40a09240a19305346588bd31e623b1c85ad26d004242b60069048958b023449643d3958a0f4c6a5903f1e4e1c9c78a90b51cfe42b44248fdf293213e4261941ca16b0f4c6a587271e2a421e0808093210d42b695f8023223e3b1a562c3d31a9640fc7938f1f0bae13443938f151e62127c9aa94750a1a39fc56288df11ba475486288d3258a4e4ca4c94dd1d8e356427c94771c692b1681f8ac51e4d0f4e78f87271e2a137c01c84d1207e3c9c2cc8c6118ca181497f8db111be39fc8ea8beb145638d40978143015645dc0c08d59003a060c1e98233145d412e814847ea07f1c9c1688f14a01705448f44afb89721ac2393c72711be3c7c57d8dcf1d1a417473f472795f6373c26a905d1cfe402c0468f1f1a961794393500b95f6373c82e8e7f232a21ac0b2814d1ab2556c71a4afb95f63c7a599c01f24690f4e05581db07a6504257dcafb1eaa352c57fc4a328e92bee2ee851109aa11b42cc8e7f0c16494c2748e3511be237405591d51f8e122400092bf00c23c9c097813d1ab2597c5428f3095af00ac85648c5a2322312562ced51e3d2afe16d8faa8793434c13743c7a5fe237c46e91d51f8e50b479681851c6a2fac82e8dce87870a3479843c187820f1c1e483c316090f1e1e08ad7078e2afa1e0c3bd07820ee45624a6596661bf252dc423220129563f78b46878b29541d683c50786299252aca5b14aa0f2457f4a5b876a0ecc52d4937878a0ed457d47258e4a24dc92e5009a01640227fbc3a7077e0edc57f4fd38dee3f463748f069ebb0d041a981088c6b18d48d44f598422419a7a8c4c31ea13d3601c92cb2b26028279dc0211fa53ce624f803300b93b3e1448ece9df71fac77d4cd5898e3352052c19d01492a7e1268a9e9e0b11b4a474ed1833a53ea758c5f11d613a26151936696fb52c45be4e3d829a3f426ecc46d233d355613d93e298fb18dc63e4cbf8156481a644c55b244524b6a67892c96631384598402f805e541a643c093293d321627194ba990703a482540e581ca490a602c04d180923a60278cbe8a4f1374996438b82b650ea186c30d07150cc6a9383308a43000c90e42138eda12fa106c243003e25147da884700164fba0e2c5ed26c1027e2818810813700c40e282131aaa127c83381c50426355424f8033013e3a247a685f1041a37647d485270136148446f90c511d204d471e80ab003a082c15c409b8066026c7ae48e9893e3ea49af873b09f200cc74184c51e9a322464290350ae6085c2a1854b09b612fc71e849509da1c7c3b9890c8a4f084c6aa820d1bb20234555420d842635546428c89013e08342938065042643b46aa46118c8a097c240822101860172293cf4d23aa237c290c2131aaa071429084d3259e3d62290c09f25123a22109c213013e3a242fb81c50a4213a21c3d01b1455084e04f803f11be47543088f4d0426376451583872b6d084e0e2809f1d12237c8ea80f711c2410402582131e0a17dca2f88df23aa03dc47090410096084c2938f048c23071404f8e8911be) (q (ReplayFast.packedGroup 6 0x9e48be4a9982be307c12f825682bf313c026815f133341745cc415f989e013c350815f03e6017c15d41619f8a3e6c593415fa1661c5c385831506263164627804d13322e64555905f02c2072c0af8c410f620a74565499998b2313c189829f004643d4031884b20c23f6c416899915823164627829f0046018c42590611fb620b44cc8621108643d40f98349067a1ba462e868d2a020b0c379815918a609a454c4c53a71a24fc96784b3096e314c62486e1222e1f1462b4999809a0794346820125c21abc4cc90f98de605624ccc31506261de41d889990c6943d6627849d09463124b668b5ca1671a8485950f3851a2e4a877c04f192543969948caea16f138c2ff818b216d437e04880970022301286ec0911555436e16e80868e4b0d8439250b3809e313a21fc3a5087d42960af886a938b0c5418c85430a964d745ef49bd937a0e944e25079893a418c25b869d08fa11fc2768810a0ef005408b92e0878f191c1e3503f882a0bd4234422b845609a27adcf5b04fe0a1475f5039850a52023c6ce910f1a378280cc4190fad402e2718a7e9b9f373c3be8dcaa01304d46ca4ff58dee3afa7f9c28120113f76146962494c7105c20a8a629fa750146cd4fd184fe40221a6c34d08d1205e1aa88169eb7371c13d8db694ff00dc0424a63805a020a527c81508cd0ed65318a7f076a293a7acc60714dd3d5e2ac858c9e67132c35d4c71896631c2796cf2d0136050409d8e129e63177483c4f2d81363a9c0998e569e0307b438f4efd9a1a33dc09b8d509d7312cc25a85cc9ce30a24ae641c38386389e20b819a9b83035c68e4a739b56035c6d04a5f896e4ff2525ca4b14be0ed45394d3da1ea00c2622cf9f0d0d3036aea809a973f2e7c3fc87e114f92e7e53f87ff14f5074e0e98108957b1f7c55a49cf85421e1c55e492d925a2e445d98141173d24b64968c79027a3032496c13f02862fe23b0c01f20991ac601b82cf010508ae117822a881b1d8481c82c9081918d631a892d1ce241dc0188eb9042e24b47388e271e02419c18f815d139e34f46e0801f188a31042688f550d61389e75c82170baa37044e78d3d003e24b47388635006213447aa84e91dfa237c8ea8b7526fa389a75cc031125a39c431a8eb926e63d0275cc9cf1a7a24b473881851c4e305c780863520ee507c6e049cf894600b44968e710c6a437a4bbc2c1135524b675c8f0112ee370401885f7139e085c4968efd099e13a446f91d50a0e51cc71381311e5924b64e7821712ee370401885f70c6a251c496816f032634f471380f7003e40624e7c9771b8200c475c8f010c6a16647988efd129e34f45f989ce9e6325dc6e080311d1a237446984d10b3217dc75c8f010c6a542c4e7c9cf1c4d3ae675c80309e071a7425f4eb99d723c0c69e4eb992ee37045b38efd02aa12749d48eb89e0718d46228c41094644dc02d8eb99fa2026a4bbc635139a34f407b8977098a3d5a4e6c4a3005a5a324bbc977098a273271ac023209918d678186351e02024c73880310be238d477e84cf1d7213a2783d1170d4a377275ccf03006238d477e84cf0c6a3c040468dc1012639c409f8c451882237c8ea92bf27d2008c13c8eb91d9e130c885864b09f2142c2818f5b0c7538d67818031259e44dc71a4f039e06370469e80310c6a3c042f4801f1e6228ac8ea929511be3bf4274803909a623447834f319e06370469e80310c6a3c04050812f0272389c0c08a41030a504403f84b5042e3d5477e8a1b08360f4a1d7c5e9075d218e2a5886329853c7e2f5877d29853c563be90e49e073c547d480311e3e3bf4781863d01353c0e7e884cf0c6a3c0497f8fa926be13146228c411e62085c2708f03097e156c2ae88109e071cec6228c411e053cc626788df08da18d4ab08f009e3f00c478a8fa926be1cec2628c451882055404d850310221ba478384dd2236446432d929a9e2b34f40478e71006203dc24e8efd256e133c31a8f011e2a008475c80070062023c738928911be2384820804b047a49b404d910b0c96437278ac5450a96085c3b18e2698bf142c90746359e3e18d478a8dc109923d6231ac6351e0e00c40aa8c5e8c6b3c546e084c9188a31047988efd09ba3ccc9af8fa90a0a13fc88d86350aae15fc32682b920bd3cce798849d1df93cc678a8dc10992121483382111e3f3c540468dc0841f154c2648167063e141c64f858f243e17f496c820e9e2b00c483385071e3e127c0298efd13da133c7138f151ce217dc09884e911be4754796c06100ca008c75c910b1d9d3c7e18f906700be31146208d3d0142007c0ae8c17042e134478f86b19dfa137c35885dd01363c9e146904c9e3f419c260848504213c5660b82171eaa024c69e49cf842e177426889cf094634f47aa84e91dfa237c26f8039128e4754a3c8693145604bc763d55523d1273e4e784df26aa251ca3c88a72015273e77e82170a22273c8ac90a49cff141caa94e359fa6026a6accaad2591352e960813f2271337e009926498cb0234038405b89ca00b42d1805900b61a4c06f93ea98c71274534422b845600723e9c76d0fa531862728fdc96c7183486a4b61ad6e026c018809105be2d8c5b084c50dd2355c37990b31ab1317e374809a8c7717c486d9288866b12dc19a462f86f6580a101c20323a21e5431d86bc84071afc360863b0c5e) (ReplayFast.packedGroup 6 0x383a4ced04f0b3d1da697d80848d4f152c09c85e908da13a446f91d5218a228c03286a729850ebe5a58769099e13445ae8769174626745a6805f007e02845a5910b09f20ebc09c8b7897472d2c3b484d309a21334026949b1d5e30645d183af09f22f962618bd9a86a32241e34ba3825e04e48a38e14933b2d2c8b1899c969726745a5876909a6129c00f85e90ace2e8c759865329563a2c5e8c78726f12e8e5a582df0ed2133c00f85e904c23a542cf88491fbe194c7a08b99828607d25a5c5e9169526762f4801f0ed2133426884d3099e2d344ce8063109620b425484a717322e8ca4d8e931d2a398c16b86f303ca3a6413a89c10f8a0e1425b86dd2982383409c9361176b13e423e8bb18cd6120a5d1c76909a2134c2678b4d003e13344ce80631732212c41682611d6639b4757950100720b0c045849d02de064c5348e1518de2db48194b998ed22e6434a815529352e662f48769003e2d3426784d1099a129c02691a317463a4c6008b98974701343b484cd2962508a5ccc55f0ab6130c2b3805f127a590435d8e3b063126767ee82851cd239b4731869505ae1b8450d85c323451da600f85e9209a2e643b4962f04f218f4026892da86a142c28191d1213d1da6026801f0bd2413427488df23aa28ac5f58b99174604bc470904104f2159c02f899d125a130c885864b0a16140c05594c923a256bc361871f0ed247aa4cec04d003e17a482684e911be47545158beb17322e8c470904104f2535c19780ef009608f44ce4ba384f2159c02f9039179e38ec261910b0c96142c2818b9da81e47440f686c30f221c7a5ccc5e9003e41347ee804d0bd2007c82684e911c2410446f91d514562fac5cc80ab025e09e42b3828d182659441ca872928ee3a542858503007256bc38f4b99851a384a5bcc12f2216130c02684d3099e23e45e78e0d1c2a142c2818c7d228a31825acc27f20992d362f48b59169a397a5acc5e916962d6400f85e9050a018c826929509a22d760aa8e9296b3007c5ac84e9209a237c148829b23aa18d45f593a71c112d6614284cf0952138c02f803f0142007c031884b105a2d64121917d004a57140434b5982aa39ca5a6cb4b003e09fc031929502aa398a5a5c01f169639ec5a680630dd24a5473e82611ce52d361468e7a969709fc00f8063209a4a5426986f71d2a09847594b13854e5b72563c2d7153e139412c92dd01120c1400c95a29303260417489869583106455c412988ca4fec209812893cf10848414973884254224adc7311f95034e0d280d302f103ae075931a92b30f8493f46c18fa6408436048bf800a019a45cc27d25a520be27c8caa8e372aaca8e886a8bbf144425784a90bba177c43795a88bbf144425488cb2d0d166e2ef96c088771a2c35943198ef24de218bc68f09ae236a18ac25904410c4e25b806e8613057c04a815f0e36013c139805f158e0c2414f90f28613057c1398ac7105e1c6c027804d06120c5461283130dd22f4461d818112410c56563804d012e013c01c92dd0dd230ea189c04f009a018c421868d1e0a30c43748f3518750c260af82730e362b1c417804d009e0c542cd8063062625241844313809e013404b8273109620b4af3884b105a210c267846d009e079434692e12922214c5bc8117021e00ac87d430982be013404b819d009e0c241898b4b03ca167c346884b108620b4a8092e10586101c1c4838d28de31a464e845329220c144ad847108de256411e835d08763ed445f862311710c5604b831506320c5c0c084b9024a022409782c32062019a2cdc04d012e013c5a880631096210c4168fc70d1a5404161946f25962f945ec84d108da214c96f859b20991c6e5638c2904e62dbc00f828500c62b1c61481e504e60a145b7801f0e361c5c4258843108e21244169041218e3f7c5ae8ac1012e30144b98bdf22aa32dc27189e7195e154c966868904ea0e24018944f0d3e02041308c9293cf025c602827302622b1c614828516ba007c18589e711d22d6427c81c493cf0c2c04b8c05003e437cad58cc519921f1436e865b169925ce04b8c0504e6007c5c38cb716262d64474868d13ce2e1c65b8a1b12e6324c88b8cae970f0c5418c855f26b92c4e27c9499195e25cc589816f025e45425acd27316992b065638c2904e60a14425882d16ba2dbc5608b5896bb0b0c16b921519892d666028847208209cc00f92cb169b02046494ac1958e30a41398b6f003e0c4c18c90e513922f7c09c828500ce212c421882d158200c42298b4d198a0b5c79a92cb060632dc64982ab1e0a1a344744b4da42a1a3c16192cb28de324c7828cb695833edc9ed838909ca59fc6624a998a8a175c9bc49c58bd24de24ccc28517b920be00f802316b10c5e18a83192be50c2e4e28545196d09ce1398bab098a4a2c4a48c93098a024486e80d7287243c403782790552331461488e9025e00c452981e502de5a545ef838925c2220c42c8fa3061632ba139c04d00f609cc027804d174600e40e486e9177d09ce0268ac720f6009418b8b9304e62ec441789c9170d20be04a8b4d0042013404b84cf08da013c18983190a960a1c34681e5105e236c429894d110e23b416192e128de0e240868bb5173a175c0ad91f30ae50c5e82e804c82bf313c026899902be307c54c8b5d1292312401583170626095c322823d043e))) (q (ReplayFast.packedGroup 6 0xb947e4516d868a0d44230516b9da60a0c6de5167851218d2296c09b142a14b499545cda17603a42e647698ed2021a43fc13b10fd42ce37c90b28dff1a6437f515b84fa5662707c1631c1d323615593f481a71014069431788da0c5a5b0c4cb191924de04a8b6083a70de40e943bf877e24da7cdc7ef1f35374e26a95b898a7314c6e950ff8c8a43fa8aac4c3254d2a7e16c8a9e8b8313c42e05151826254da64cc4cb19311f26ae987c8a29b06648c8513b850e5b0a89cc4dd2bc9447e081958ca2233edc9ed4b81896e2e0243fcfe510fd440e01b9102a21b4d949aa46118946184264fc4c1193d03fe2fe80fe8023067400851078e9254d244ec4bd298d111e44e8446a20b0f744d4441d883a022a880d1f500c53c1e09f8f06a1f746547eb967aa1eb0e2408c50f3a3624e421a6c377069943b63d28594a1cb09e4a5150df84f22532781c4e30aba3c0a1e3c4c3078d40de1a19036a17f1bdc6e350b38de61bb47974a439486596c52348fd8bc223f2841c9a9082d418e2a59378a09f138436d4af395e62bc43f38aec95e71fb43ff8af2a097032c6348732a073133c29d93b909d140c624e90628b13162485e4fd39b5a0a3475a4aa1855e417a29cc76b0f6114d655085350a722b8a7e8ce770bd239d2607c28d1d3d25ce1468d9e882f157c2718c0e81c3038406e85d0882b0de420a897306b203842e842f1882e1054044422d85e208b24acc7fb05d210f23adc6b70eb50486090841d12b13f2e1bb82f708c13f26201843c86bf484c045432186be0c827d1c74d04720d627a0cd9d0dee36a2782c6db04721b8266fc68d1096210c4168cdf10a53c06011829b00c53a16261904a9d071a5436d41c381ba070a70bc29501353856262808d26851bfe3c586ba8c5318a437f862c920b3fcc7e889051b75384e1d88a429c23044c63040e781ce342a499c18b1265343e6aa8d1296a31e7419782b12749279618f8ffd10ae279235cc50914bd14062ab92d90b29039e09780e7075e40ac09e8d07075e2d4c5a8831f0a0e419c26091c31a221ae468185010c9a18e43d285570b291ae6011849d1a1217dc26790ec81cf343c68681431a0e384407382ab056234146818945109620b46aa8d130d721e7437c8d1481cf38446878d0d0286341c31e80e70d79076e0c581da81cf1e7468a8e150f3a039c68986ed1a2931663c887a32216192c2818f0118b138465a98b511a22384468286e91f5a344a687cb5316a204bc6878e0b1a2a384c70ac6f91a09384e687812f16a22d4c7058d151f5a1bb46894d0f9a220c7c1688c17051a1914a4e8d0f1a06177471a4e118dee3442707c60327fd382e7058cd49c1b1304a0e84ff0a0a50dc019849f0972155c24989011d061c7a567c457159d164e26084a3271a11f4318864109fe21143d285929c17044c9504e098dda0562703d1d511be4cba6c2c8452475124e3a7874d0925340627c854099571bdc027447b898215542ab881108f61414655420d85220832655c4b9097a211432c861f0032125a3fbcb45168e1fdc5904c9da67e31f64228c7b89fe44649664c69acaa03221edc4c10a0e0f6a49ec93d219131762a985fd01fe163262cc2b1281d315e0b293d680e7023c0394c5382a60aa482f45c18b824e02627c09725ea060400b808298930e841fb4c418a8615c261dc021256d30c62eb8545284d30964718ed4983f0a4c31a4bcf83020514520924f28212f365208181028a025c25c8fc8979713c42df8564845b0ddc116826897933f747e94b4d969a09f404d4b4d84fe36a413c81a69313055c7424501815a1402413d4b1180114060b4832f0a0203323f5c7eb15021fc453c47eb8fd6200c53e4509897a142492443af904e0ebc704827f050209f46c28b4d1c2523c6349819a90ef50b447890348aff13942bf4827979a381c70788271b0a0ebc4c48e08904f209c7068e0f10ee4ae468049898de21bdc70a93971c2521de43b91371c25209e41392cf1791209e4c483af1c12209c7094989875e383c60f80a1093a2f3470383af1c122f3c5e589a7056226243788e1509ba46124c4c16d1c76262260fcbcd1c0e4e5c5e4cbc91c292f3670788771c262f340aa8e0c979b0ebc7048bcd1b0a251401188771c264a5489b8d008b57133c28885dd0b552f365e68e0d10ee05547094bcd90ee384c2658bc91c2a1a541d78e09099e44dc31e82411a02516c01082430056011482088e125fe31842be8e1097930ebc70486f11c1d2e8e46f8fd71aa92de604689cc9227212c4168d5490ef0ebc70488278dee383a2c1c5e920990ebe1d780951a0113ae25187b8875f0ebc6c2945f09d60ebc6c284c51c1e2f3c5e586e90dda384c70b82ad040618f4281945a89d7381c70a83af1b0a13147078bcf1796024486e84e505ae43c443582a92596384c3468e0b1c1a11b426784eb0c42516c27c857f1c221e1c2f489390a064ab488c923c8aff160c2bf8589227913ae70783af1b0a02448788e131c2a0b5c9658e0d099e437415488a9004a09e443584eb02ce3842275c46d1c160794346802117922f343c386af10ee244c11f82451fca3f1c41288532a0209d496f84eb080e14544134b5d89ca42fa5a6c48d1c150ebe5a68e130c7a0c7c1d74b4d803e167c1d78b4d05a238325a6cc7b1c1d0ebe1d78e1096970a7c84a43af875e) (q (ReplayFast.packedGroup 6 0x59c18f8afb193d1b2621f84cf0d92209c3948021169a367473d829f1fa241325a6d1611e811ca65a68d9d1cbe1ca473b4b4d8dee133c6d48b4d1d4e304e00f8582904f1b2421f84cf104e304c73b8e7b0dd239f437981591fa213a4346846d11be23747eb85971f8e540473c942f05861f146404c2583ca0a1c346927d2a01304e2678f3b2082238437b955709d1209e21f86c9098a133c236804d104e397c5fa8e771cf6315c31a87870dd239f434686451fa2516c49c96a309f2140c73c92ad2232138491e4827887e1b2426284cf009a1b3c37b8c131cd63a9c322863328b64bfc46e8fc7285a24e42818ead1e061c7a367c6f72a3d1b2621f86c90d9e30944138d9d0042133c7e893f08d9f10fc3648c250d9e367472f8729803e133c7e892ff252a41344708a2b04f2410409781430e5218d2367c43f0d92309436786950986013431e86bb1c5e007c2418b911b361cdc31985030e3e1bfc37c8dac9c5f455413c84cf0b061a54261863d0d761de48aa84cf009a2e446cd910b056213e439b8d9f0bd24bfc46f88dd218a3f1c2bd942d0a0646d48ff8da68d9f38bc00f86ce9c5f133c3678da184fe160a612cda51cee224600f827f2d991b3e3788daa8d9310fc36486cf112130063e2904e8d9f1a5426584cf22aa18f412082b528b61b3c4138fd125fe237c46e90c51f8e3264a168543219239e2367ce771e7620dc7e384e5285e50b496c864f1d4a1b3c85e48918d9210fc34a84cf272e18f473385e925fe237c46e90c51f8e3264a168543219239a2413c4cf17691b3e3e28e828d9310fc44884cf104e300437892ff11be23747eb8fc7285e123436786c9297a18d2600c4cf1cfa2ed6a198f3a912318f4a2d804d11220acc85c86bd0d321a5c39b8bb50de22fd47d04bb5809a30647d04a65870a5acc1d748919cda1bc472f48279d521bc473b457d909e3b520e7c143039d10fe5da88270afa29946d08c251d2a398c96291d511be1bcc74c84c1265e3a4c62e879f057e15f4272843f176a309474a86f31d320b5c4918c01009a419c283831f0c8218c433588110cf2211436e80ad09ee0bfc448880b227930968d38bb594ca36842be843f104e398c0108e910bd2309474a829f258a413442590cf09a220b474986f305ae3a643e289c10dba12dc0f292e1070a53041d78139176a41ba708c66b08f930965328da11d2210fc2be85e90986455431e848304f20aac27c90951d02433c0a1906e97ff1a5427284c71c223e725fdcc7f060a098c7cf922d0f8e181c83e497f8d1a079448a88711fae0806357897f040129965fd8e950afa10fc4138e630042300402690dd05ae024452988a904f20aa443585a302de0094740812f0de63a6463f8305047a098c022858b107229941d74bfb8afa10fc600804d055a47622bece971b8210fe4138e631ce6090c0108bff17f600fc2be8da10142251413f883b22fa212c07c800b004a41cc7ed882d03f61bc474b84e5010e0b0c13782eb0df2100421f457d9ce63c8471786950996300402691550c7a090415a945b0e6e139463092d90a8613bc2be87ad0e3e3a4432b85e90db632643e28fdf184a3a4a717ce2f1d2d47660488b5ca3333a5437b8e729c5f1bc47394827904e39cc7908e2f1b42209c739827f212a475446f88491fbe442c27c86f11d2e1a549108e91048217a497f87792a8d38be4138e731c5e3c8637b8e949c5f209c73993970de23a5a10fc1ed043d209ea2f88271b412e6615384c32db9209e00f8dc11d2e458c74a859f109247547ef88df0c8a209c02686f30dee1ba474c8e731d2e096416b84e50c66248c5cc8e9110ae4a5c99f4b99a5fe17a4ae88b991d0137067178dc101223c82717c6c71c5e46645394e2f81ae0244717519980be37043638a7301ae0a3474a9199050a398a8ccd2db05123a026e0c6c714e6035c269909523aa237c6e092ff1d21370606b91a71b813c8606b86e921e23a52717ce2f1cc60a1c1418e9528263a02717cfed1d2a0a2ca918e809b831ba474a49eb812a3704693473f89ca1a544d782d7054e096437082ff0eca4b6c40589268437086c11081ed0e7e1c7a188c14528210c3e1878311104906a634b91a28347068c0d481a5034227aa39dc73b23310abe15786350f0e05042f88e2f04f247643748f2b121a237ca3082611e1d0abe2629343214a39e40468d451e320abc79093e71d82008495b8f0f093a476e534865911350abe78c90a51cf212347948e2f23b60abc76051db811a35140108f19214a39e43748f2b04c2476a852c08f214938be8f391e51c5d479e82f878702ca18d2717d05f025e3c642f885770a9638ba8f2cfdf11c651843748f0f04c23caa717c14d1c5d47663108fa923b2128c6a251d99e321884a2d84f91f52476431a82af1d82008424e91dba56e3c3a8ecc787028218ec24e9524a3a710cc0998a66a39f3d7c2ea8f60a0a705442ac80ab197e3fac264807f24653c26263944924192ae62ac8f0892b30d8c4ac47d79572084c3eb484188da1514420503da0a604c481e5053a0a60eba8e6c49f26a94726a1795fd2129411600f904517b946f68208f3a983f0a7460f51b1827a0a8403251a982ca02828d2c7c11035467e8f89314901f58ac6fb446588320dec4078464a27f0d0c89f51918c7e1bfa8c4d1e7006146160a98cb09f93) (ReplayFast.packedGroup 6 0x1742408e7701de13e43539039075e14440559069018239e4916909c958f3f442fa85dd098205645638e7896af17a471a44ef89de00b4311913709462d5c12f8645153e1ee402e848109f21bdc077802d1d4e17a481c906901fa1444b3394e51d592d5e27784a3226e1bdc606827f0c46133c7358023209a1be42f485dd1d6a3a9c75684c1158f03fc23e44ef981a188c04f954316ae139402684c318c21a5431e824125b22b1c01184831a2e142c277953a958f1a5413f84cf209a1be4563912d1a51316648f80ea8ccf128c12f805d0c8a120499b81eb03da199c3404c1b89f250d260cc139075d244e4898944982b1f143034c0d8626367437b8313181a36a2361c2b118b21b0a606c313013e44dc6754bff809a48b44dc4bfb8abe593484e4bf99d623aaa5f8c0b10c912c0e1978b0293d7027c4f54bc9856e1afa413c4c718c2044c4134b8f8626027c04a8cea969b0b0c4e049cd8d9e39ea364c5050c82516a2d7c2c9000a49922bfc68f059209f4999854b09565652189c09f0afe025404886c9013e15fc04a809113d643c46928a5305ae3474189806d1a350c4e346816f099e11b427294ff0f0e0ebc0c98d230a8a175c2cb911711f623b42d785770f6a04bc18986e0840b00b4102925a8aff2d344e68b4d10d6188c04f804d16ae2e3c21f857f0e361914a2d4b8f969a13149a1809f1a422d343118d19171e550c2628b5710d604bc0268c6123de15842b18d232052120c5c8c4f918612e3e04f8d1b1a423474267846d169a188c555827909ca0ebc2a5911129fe23b469286951a4218f45638c98969b188c04f804d011a34645ab8b4d087e550a5c5c55f032644ea5a6c09f011a3464aa1809f0c46023468e84cf098a31842a186951a4218f4563935919312cb692f84e524d245743c4819b06ae10fa091d15d09963184091806e93cf1b14272926922ba168c63282b90d2a2cbc92d8267245a18744f34ac78bd234821cfc775073d20362a285d70aed188e406862292e712aca7f480d8dee54b2364cfeb1a41188e31186c90de244dc73d46c9a26e3aca311c09f2a9234622f7c2632c01151e3228ac6887f1a542658c6109ca1e245ff81130cae3ccc8968d591d05086e347854b0712217418b409f887e086c2f78021193e10fc04f802b099e25cc04f843f0d92086c2f786230a8e20346d284c10de636b43cf8c5c901b2e2c5c786c700420b7c01584cf0bd24bfc56b88df11c203cc07c8fd72082011411f8c248a8f00ac2678d9f0a8e20344b9cce71b4d20365c882d7009a1bcc6d687c511861b740cb865d089238ba2a3c4cf1b4a4bfc5c586c70a8d188e04f897286d33fac18f8a3b20ce19ac17795df06d1027e5a6809e834f0aa40d3409f8d9220342f786a1043610fc16b809f0c4625fc504c74d2bbd25fe16b84e51246013403882a9115200d404885a317f6294a311c6c70de6133c7558c1b0c45027e36485ef101a013403882a9098a139416b86a105be00fc5fc82111f524d7c6068923013d01c6272809116ba01c425b8b2e901b2d344064841899239fa406c5ef04361b2421f84cf1b823aa460a90dd05523a2c311d2ff0a8f0a1c010802b099e11b446f88dd11c249b44bf8fc72082151c2a48623285e183c02245ef901a086c010843f0bde28246d445ef8bde1b24026884114e71a542728a13165e195c5ff480980422022420c6c9101a086c01088408bdf203410d843f0bde36a40108a09ad9a07cc5e445ef901a1b2421f89730bde45524b9c21b00421b24420c43f14e6202614296cc8bdf09e42678a130c9e50bc46388c923aa238484a84e91b4a59bc2f794931b590da615483690992059c7f5831f20ce141c17786410c6219ac36e8841108a16543b288090f5520365a6880c9083163c19a8833165a2112406c6c9087e133c420880d1d4e203404890dd09ca09e415492ff013623748889695075d210621f86c92d6e035c759480d855a4552405d1f70ba1201e20c880b2591086e5048bf104361b248b18259087e2a7c16b84e51832201c379880d0c9e472413c82a11fa657d44b9480d803e1b2416b864504b20b7c21f803f0e4619fc34084b72bf6084415096cc900f10fc3649163153e0b5c2728c190c8a096401584cf009a1a343798dad100e193ca1788c911c2488497f8da4900f139416b8e1b0e4619fc36e84bd101a1f144038da7227a21046d24c198c8a096470d804d1b52007c7aa92951d5a425413c831515b20bfc045836f2459086e5f88a090d9210fc6e08a73003e086c7318eb2843730643228259009a0a9c85c910b0d32140c10d4bf19412366c00f86c9087e37047368bf1252a2f2484a4bf194264554327827923912826364843f1cce517c73586e90de639b47378bf1009a024416b8a530b4631fc0b7830504c648b42c58e69075e17745044e67ad6e1b22731d2950b3d38be46195f92a553206916835e8e7f1cfc4834b4da5621b2257dc16f0a864af2364c43f15f62d3473d86c91b3a007c6408c9fa52a4b12364cafb169a39ec5fa86c9009a32040f986f302b20c7c3208631108a28ec283955f243d32065a686c92442397a5a6c6f715f61be475a86cf0d9210fc2678b4d1cd63cec41b8fc725be50b42868ead187f154c61f4b4da4421b2210aca3b0a0e059c10a831e95f7469c3644827856e2f5a394d0670a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228a566c0dd023e027c6878e01159a027c6fb8dbb187633ec25180950be20aec48281e51a2a139404a809f1bee17c4267855f032626e4161928915b6237c3068fd70f8a09bc2e8838501ca04b2566c09f1bee36ec61d8cfb012a241425185f105762b3468ac60715b52b3604f8df71b7630ec67d8d95159a12dc25a8095120a128c2f88095057613940168bbb009a2b6c30689290f8a41a436d8f05245a0d6463780eb0ba12b3625185f1099e11f427c8acd29d1343e6dd8c3b19f6025465fc6f11b9530e6346828b08b929ae055909d1e51047e08f897f898a02546328e150571243e61c84a3012a327c76186f11df11da60168768895f30ec04f445d8f0e13149af847f09f2188422e8784823f027c257811f121e1ba404f84cf14d61bdc4bf930e95f70b5c504497f92fe2bea62ec787215125fe7eb84cf08da0794143868d2a024b843798f430b2e0b0c1c28c5d29822dec6a2897f1af931766828b5312fe345257dcfd7099e11b46a4809121ba09e40f2868d25c23d0c2cb83851a26225c6bd4a6b96b634e437b8d2b12fe1bcc69d490f813e12bc08f85f116fe243c6a380d7012243746bf82a912fe026c6c0860d0f5e1e044ec490f813e013448785f1099e13a446f88dd1f8e234c7eb846d14d635e42a291331ba64a0400580251a2205bc0a694d31f56417c1c282c304f209ba535d0c509ca13145bf8f030ec634447a194e90d1213e425f945b0ab6204208fcc3b023e29ac3748afa986b13e43c24afba8c2238482088e72242237c2f884cf08da2bec07b804b047a27aa5d1ccbf246527ae04882d714a627ac4354afb81225a543468f431c4929aea3088dd1f8e50b446f84cf08da1bdc760876307fe386208fcc3b023d27ae09793b70609047ea3088dd1f8e50bc3a288e12082133c96f88e72242237c8ca90c50be211b461a92b701ee50b428a850f0006012c77a82270ec6047c71149c39022279a257c09f138612bc61d8b771ae6035c6ba897f0de635da257c09f187612bc6a149e7a8b624e47d049c3985e3bbc7fa80d71de225fc3798ef2937710bcaa5499585924992459c0d71afd21b606b8f94895f1bdc6b940dd81ba025425743dd87ba0bfa257c0dd095e5adc267809f10da1a5445984c30c7a455480e82ab15f633c2459d46111ba3f1c535942e90db21b406b8cfc90db30ec06b8dbc8df713e469044af81ba025406e809f2d6e36dc67b8021010220dc7e3942f0c9e035c5098df886770cec37d42b589c24b646914153855a01c206ec09f02a621b415a913701b910062a285110b52121c3da864f1d050686257827081bb02842f8869522aa090445783a30f3a0fbc1ef83e907e218344dd89c7138626340d58401034225ec4ca80dd1162173c4eb93ed133d22be15b9154856b027c2f88695099e4a2446f90c50c7a45541208c99286a0ad43bc85430a8a13e4864863b0282085a436c1530d2a027c4368db71b8e44dc67b80211e7648d441b8df51f8e1be4270942f18ba37ea436c86d009a12344f3486d89961a5404f82410c7a45543bc945b04f20ad443688af1876350a457c09f009a1a54120863d28b6455413c82b5116610bc2fb87370ef2132c26784e91876237c46e8b77115e234c8688d0d23de139463085031ae24b642a1871f0a2216a432b9430916730ec6a8486d813e34cc75f8ecd01ee17dc217886d1c4247bc3038eed283614444e98b1922822882436c13321a206f4459886c82a7027c4f58153226e27ac2678d2918764a246778ba319f932c6306897a95f7050431d884f8ef209020a9d137013e133c94488dd11be43142f8846d15f6054c61d8d490c7a50d427c94e924aa34143b18d4482a7027c267928911be3f5c86285f1109e18f4a1a84f929d2366c65881531a1d366e6cd87631aaa355c7308d7a9b3717c4a748d0e95f7027c267928911ba3f1c46f90c50be22bec695863d285a50d476084f929d21d8c70c4afb813e133c94488e72242237c86285f10c7a50d427c94e91b36340c57d91851a592beea748d0302824eb457d85729b37133c94485f111c2235482088dd1f8e03dc6acd42f00961504327823d258527ae5ab9137091a27ac6ac8f251a864aec31a4d598bee133c27488e120823cec5c74b858cae2e124f3c4cb011a048c4f34d299b7a1bc46d74439885e10e2691c4e1165e3f6425f43d182820f446ee4d218ef218ea68ec795204d213ea30884f1e7534663788cee9a2f0e247e589be993f023402d4c5d8c9e49aa606d4d923060dcca034bf59b12152c6ec4b8f9aea1bc46a14b579b8e1bc46fc49eb9de21bc475f40ff8bd24fc204fc0ff013e347404a80ff13d64662563c7a70d7527ae07f809f226e3472311c28900c917d615195f489df0a14267858281ff13bc04a80fe8243177482640ff813e13bc4f580ff22c634945ab864502420c7c6904121851a133c23686a70bd20ebc27480ab11be475431140ff813e2d5c68b802313d613bc267828500c62b1c826884b108613042e985f50bba20b47db8d291a4603fc4618c5d0aa62f142c7816f0f3e0484692812f1a360b5ca60967b075d2d5e5c784ee93d727ac27746838e9a1d243414ac7899e345c5ab8d20950b4b642b24623a77e2a12277c4ef013e34640168bf50c463034267804d226e128c73d8ac709d2237c8ea92c51cbe097c3228a9f0f72) (q (ReplayFast.packedGroup 6 0x2ef42f884cf08da518446f88dd11c243147e3904125be50bc07b850f009603c43298ddb24da1e1c0a087850516152448684fd0c1d16be48780dd02d6027c6fc85af132a33da2d7c0110b5e371a487c0dd02d6209c487809f12a233ec4cac02d0ccd25462f884e3099e44dc8858cfd09f2035c94480a111be4314a748c1d19d1243e04f80dd02d6209c2f884e3009a518446f90c5132a035c267946111ba3f1c96f850d11ce448446f90c508da25446e5890f27b2026a487d3a7121e36524a8c03f014217c4271910b09f253a44dd83a3028215cc2a196d712a126ee322804d137527ae07b8cb09377138c4dd81930abe225c9d392049377442c28585030986362c5c482b1173926565e18e01221613e4281850b29d247446058d9692a31bc46c4490f8d1e3d0a413cdf901ae2d5a08ac64f0a06142c8e881148ca3078ca87416b898a05aa2d8c0951ae905ae0b5809f099e19141ce848309f217dc27488df218a3f5c32885b129d21e1462b87631a0d16c66ba92170b62350a328c4cf0bee13a4473912111be3f5c86284f901ee4adc002865129d21e1490b8c570ec618d44ca8e3e8ca3485c62b8763104e243c4ca8e2d07121942487cf2513763962413cf4f132a18d20b5c09f02d613142fb84e3099e1914a2f839d090613e44138d732512237c86294e9032a3442413c4f9056628cc0978b8f0c761de49bf45b198ae1d8c6a8915b1a1905ae262809f01ee17dc322945f090613e40b5848728c2237c47390c5224253a462b87631e5a026c9ea8e30890f3e543788f2282d7191424184f928be0acc0b586bf0d321a5c2d89461090d16c6322804d13cd121e62a86f119b105ae07b85f711ba23847e3904111aa356208ad54f228a12fa087c77916c1037604f85f7099e03740b5890f104e13a446e88d31f8e0134272810f0982045424384a3271a025423e86310c8254cc63e4487987613942fb84cf09d223744698fc711be3f5c67c85111ba6121c674864f0ab2540489d82c302de16c43da86dc822b13045ca8db9285a374c6768d8709464e342ac847d0c8231ea087c09f009a13047818951021e128c04a847d2a662fba087cc3b09823c0c2fb84cf09d2239c89088df1fae11b45a781e5050e49b4a8092e105860e14a608ce9022a043c1c481b519e203bc0b4831f2c6620424a8c4c10aa62e545f78951041e33b24a8cb950bee133c27488dd1f8e4b7c286933f122b463c4084827809a044c6dd891509822eec5f78951041e209a4a8cbbb17de13040f28f03099e11b40158021010220e441b80151f8e4b7c28680a30aa62eec27b8811063d044e27284c70d2a29cc6308b2f0225209e3c48cfa8227209c0898ac6921f027c06e816b121e1ba44a845af899e17dc27488df1fae16bc95b49519b7a30ec8b28cfc921f05ac48780dc922b37f48a4916519f5243e8d38e0101ae32fa107c4a308f905ae06e816b121e1a84566890f013e245410784e50bee133c27488e72242237446988df187601344f58dd3191e2d4c4a849eb8d92139426484cf08da2dec9368543097e446427f933f26be19e437b89eb1a892456107809f22ca17dc26784e911ba3f1c52f804d16b6245252fc04d007e50b4619891589ca2542487c09f041e01344878c3b06d224542728bc1122a01345bf89518d9213240b38507063e287c2808631102221148c74915809a22ca487c5f7122a25445c59137121d254628880f7285a232c46b886f0a76374c27c933f0c7a323c711491591663bd2107c20f013e132496384cf0bee13a446f89150d12059c51d8507063e297c13c8950841f013410748c38f8a5504461420f9fd6339437c809109c21e2462d820e99cb34a42fe84e10f123394107c6c9118a13fc2a981671476083c056953d243d04668ca8fd7023134a62708553212213249638167223a0cd2690c671155a3f0268ad4e711512cb60468b2c971734dc5ad843e91671a5421f84e5165d05ae06e816b0dd2027c35088b3187644947f5809116c71bdc6a448b3899e027c2fb84e911ba3f1c4598d39159b02545e048b3a85a3bdc56684e302ce2d8a0b5c16b01b912be89b8d3882d7469c5c584af02d60254459416b9476345426482b902d622f4ac24d159afe2f06046871a96c7132418f85070c622d8a5c5d1a71df2035c3788ec296c7140434f4a1781ee285a21cc43902b210cc31a40f58c7a03d2566c4c90d73154c27184be823f1ad435c40f5a5320d141aa82691c3503c637b94f881bb03c4251809f1a2a17c456680dd023e133c236809501ea4a2446f88dd1fae2d8c5c58dcd1b5e3fcc15d81e50d1a540456d82750586181c1c294c0971702546d78ff324aa48546e482c31d0d2d8e267928911be025423683ff87fe362207ac6f7159903c604f8d15159a037408f84cf08da03c437b8d2105ae03d4676928911be23747eb88d317162d8c6744b8ba18a11b409a854b1e86374c8d7868919f2270467f4b6396c6558467c4b6389ca2e2a07ac2d7099e11b4a3088df11ba3f1ca1792df0c9e143439186dd0d123d0c61d8d870b2e36e43e28b6281e317c469482df01ae33f45de8dbd178200aca30802111be23744708ad71fae3f1c82080f501e250bc0228227184934a637b8d2199de30ec6d74d15959a037408f809f1a2a33dc04a90be9a2b30ec6db4d0f83ca0a1c3468fd720ee) (ReplayFast.packedGroup 6 0x4e2c79f81850c9e36240bf854b1e8615c434487790482373a152c48501ba15ac57f82a5098216ac5c9857d176a1ef485b85532af617fc36c9593006a40bc80690ba976b15ac37b8dfc97271a8402781128afb15ac2be95748b572e4c08986f71b750a9624280dd15fe15ac2d582a5176a31ec37c8cfe98f715ac2678f3b2082238437c92ff1bf52ed65da818b02fe245c37b8b310cae12d425e855d0ab6013c63d8d23102233463ca86ba976b15ac2678df5176a33e2152c56b054a1be467f857d8a223342152c56b0dee0a942be45ab89ca121406e856b099e11b46db85e909d2237c46e90c51f8e234c2d58db9030a361c2a58f430d121bdc6dd84c30c7a1aec645cc8b286916ae2a2942d0b5633b40b790a299a3133c79d90a125bd2d6600f8b58996308f417493c100b931ee2b584cf19f637f479d818b106e1be47e38e032aee4e2a2bec56b1bee33ec2be8f3a98f3305c04f4c41828658f261dd14b298530d680389c0986712d42ad88112719307646f88e123aa410484a82e721110a9634a82a522a9302e2728bc095772aec79d47d18fa21b825f4c5610255051e3e08810813b051c04e886a9783215c319864518fa120a5dec42f04fa43425d1c5f1013d2e762f48d5325fd2e5e04790a523d92e565bb8fad1ae92e2e472905296c7133c673456b8ad648845b142159fd6419c029821497131bdc69b4b63890a017c06e90970ad513d627a801c96c3131424189e709f21a6c91e857294d729ac7184b53ab163bfa581c24114bf24e415ac4e11e060ad43d6865724d5063625a84b30fa206342e84a21965e3eb24a8d40d1da921862a5878721811d462ae84be8e8f3cac0c28e32843704ec10d456b80be121482e816a855f138cb6a416b81ba027c0b582af144215ac04a874728c1184689b82bd0c211d1e322825f09461204016805d09f24e3425a84b3226e18cc834850b0a06030c99b80fd0442078c13c82bd0be2013446f90c51fae53a43a396ad072a0e1438f92e117751d1e0268d951712362437a871f2496248c6cc473fa74e5acc2af8193240917ce15894528b2f18342338439138d15ae04f8a21099e4a2406e809f02d60abc51085f30c8a23747e388df218a17c4267846d09ca15ac12c82d70e7e193ca17868d24da165c7a1854319f233a40c994c11f56005c0128ad9024e122c88295868e7f0b5c12c82df0c8a1c8c33f8681096e57ec2418c35042115ae06e816b055e17cc4a8809f01ba05ac1578a210be223747e3942f11c2410426792df0c9e1d1c32288e72242235446f846d0dee2e5c989859901ee1454025823d044e19fc3a885410d1a49b42b58f4301a206d4202836310c117ce47088d511ba3f1c04f8a210be203740b582af0be6096439f8cfb285e193c3918645096e19fc241875114bd17ce473912111c2410446e8fc711be431404f8a210be203740b582af099e01340508645158e33ec5dd8dcb25be50bc286864f01ee50b40258dfd047a49842f987c50cfe1b743ab924a8be7380c30685f321aa4022563c4e50d2a442c12091a309f21de46204a2181ba05ac157809f144202546e38ac70dee37da563c4cf0c9617dc27480951b8e2c0c6ea827d085e2a7c3198ac711ce448446f8fd7012a371c0168bb3009a02ac00e81e316a626e416186f904de37ec1c28739025a1e5498b4b53815605bc2c581b9025e2192563c8e7224223746e38dd504fa364471d838929e608640b782c31371288606e816b055e133c04f804d19ee288485f93470c8a096446e88e11f8e2354a17864f0e4619fc25b8751090617dc52fc0f71a0128862728633176637dc34a89bba216183e8d1909b04810abe04f89bb0c1e133c94488df218a17c4322945b09f21e1437b82ae941b03ac01749bb8c1e027ca2f839d0c8a18cc262804d18ae26ec085868d14420d5c1a2835118aa2ddc63c916d0212400407b842f07122832510d45b0a0624e427284c5099e11b44f391191e0612fc7688543251a13a24ddc4e5098a133c23689bb0ec605340558ed109d2237c9368543174526ee37b8e2c8c1f027c026860f09ca1914267928911be431431993971376516c27c85f129d213140a085731862150c25f869d098a279c66e819517d1183e9cb86330c8a183c4ddc6bf0135183ea2d8cd1098a139449c850313ce446478184bf1f1e158c47e8e568b5f1ba46fc4589905e1e12157c4c528be315c31a416b81ba027c0b582af0b12183c04f85890be203740b582af0b5e209c48780d7197e44dc88580a128364ef2487cdfd226e33e2413ce01226e33f22d7c09f0b1203740b582af0056518446e8fc7104e035c89985ae904f44cc6ff45af8de237222c4c0dd02d6209c157c5890dd2027c2d78589055e517c5bc8b628d7f059455042afa8c223747e3942d28be1bdc1574589a8be1afc487839d2b0a181c2c4490f8d7e517c1ce86070b1235fa35fd45f013e16bc35f946111ba3f1ca2f86070b1250b43788f288d7f027ca3088dd1f8e181c2c4942d1f2d162602685888b5f16bca2f86e90dee3c922d7c5af01ae013430384870b1328cc1598645098a120c49c8c570a061afc35e92770d3216248b695d28b5f027c7ca8f911fda28cc2f2808d1aea442c303941b01ee14440608a2082d7027c2d7890f01ba05ac307c6e90c1d254637b8cee8c1f183c4ca8cfc8c1f))) (q (ReplayFast.packedGroup 6 0xc242b584af177637f47d68e0104d6029c2b5848501ba03d416f830917763eb4700850f0dda380a287c0f5014e121406e856b1bfa025c30185110bba274c283815d01ca5a0c064440985be0c2420444af8dd2048401580f505be121405380dd061215ac5b18409976e3eb46ff42cb85be0c247028bc71f59048605380f50ad6048404a8cec824303d416f8485014e0374184856b099e048404a809719f62d3c31e8fad19fa0b2c67b85e9121213a448788df031651bc271900b1fae0b0c169823121ca4852165c4c3090a0b2c3de9261205e4cfa165c56b19fa121467c85110bba1e6c165426b921237da090c0f505be121405380dd061215ac04a8b4f1f5a1ba467e40a7814e25c407a8121014e133c2fb84e911be475420480951a6e02948d3863d098612bc13590d904f24fa2204c0a701ea04842fb84cf09d2237c8ea91b1033a01342878d2d014a34e416b840916b6266c1ed82792d3a340a287c5f7099e13a446f91d50946419c204cb8904d50c7688b830f90864fa2135c0951a65089e6178eef0c7a24b2053c0f505be0c24242809f0242133c236857d08122024015801f25724a5413c8a2b051a025c5bd92ff0bd22fac0a188df11ba238456b8fc7061e410407c80f327164b7c8448f3f0e8a089c2878531048e21e443d80a7112a236400a831d0c5207a413588a30a9215b4396883496f730bc7778eed0c7a130c2719261299a3e7c1804809812a34d46998f350bd234e427488df030a1a3c7a18d028813121404f82df061215f45b18f55004a10245ad8d331f5a242469c457d890a13042be91651012007c95c9295145604bc146809716f6469c77a4b7b8aa617fc3de92612cd9202660b8d348afb133c4048b631eaa1774005802509d2072446f8d391fae177c2be8d03189e4db4a574809881200945b144ef82de2a22200c2ab25ed048620080f51012048401184ee8243025416f83090046133c242828500c60484610884b108635c404f882d1f8e062c2718b95012e0214b63961296cf4c0c962474789c609441318c8088030a1420084851956027a2d5c507264910068d38400888f18f416f830908be525c89695d32531100607a8809012a0b7c18484011e6a07247d6802516c62dea200c09508022dfc6bf86ed1b02180c2238d110afa305c6bc457d899e11b42ee85df2be213a2200c0950046133c14f86e9209a177460b8d7a854b0b5c5048fac853705640ae8e0a81eb15ac2678485054a100407a80dd1b9a0a6c6e3890925fe372446f818517e90a6e2b5829b19de00ac2b585aa853715ac89b80f11b9503d620082a5090a03d4762802305363c942be8d4916ce027c94a8f5516ea1d1a2becf251d8a008c26791371e5e0a7c2c1429b88020a9407a8ec5090a45946a4897125723d5404f829f05363cac63d90510c6903d620080f518f22e4c6958ebf003e4a542be4b9398f203d42008485004630445c9809e9823133c2fb84e911be475495f89711a852e4e3748023172618f466a8c11257209e414d863526d23822608c4cf121217a46a284e9030a237c6088d0499ab15ac6a18f5b257131e62008c79226e1ba47614c79880203d43748023226e2e4e2b584cf1e4617a4482904c81eb10042429165172603d47608d2b12e231e207ac48501ea45e404f4cab8046308207ac40122ca1ba463d863d02be1bb40ac949701ea44b25c9d16508022e4c7aa8d2a98773d546a34c21899e58e25c9c023050a0482413c15d19a910063788401104e0a948b08b9322ca1bdc8d38d7e97270a448b08023099e1bdc82685e91aea44dc7ca482788020a9437886f71df22244257440188020a9437888268f37180c3cd89d3283614742aa858c904f15ac37b91a71c01100620082a50ad62d5c2b584cf0bd213a446f88e11fae410479d86f71aaa209a484c5df099e17a427488dd08da5062200c2a50ad62422152c2a508022e4c610916502be15ac61d811318f715ac63d8d469877008c2678485053e4ae4090904d0de635142fb81592af6027a610cb93099e1214610802315fe44dc04f85f7209a13a414f88df1e46475495f4c218046133c4048d430bd2413413c829f22aa351a5c9c15f0ad6308461d8ebf172632ac6958cd989462ed2655c56b18f7241495c4c3b899e12142f484e911be47542be8d2b15fe44dc04f8ec317130a349f4457d890a25c47aa8beb013e3b040c28e1888030a9426784850802008c148857d171225148ea88df05224584011856b099e1214090938f0dee413465585f7013e044cadf8d78976b1304272847d08fe14143188c7c8afb10044a291d511be0a448b08023099e12142be8b89a09a17dc57f809e8afb133c2428121271e1bdc8268cab0bd217dc6b98b771ae235dc04f869509863184120817f1e06156c68e44018ad610045c991650af910062b584cf090a100457f9137013e17dc27488df23aa2e240008b63176a3bbc48293e8976b0a648d892fd27d23b3477693a71c412e2637b92bf1ddd100627284cf080215f434a84c322aa090413c8779257234cc69a85e923de13a461d8d028afb22445c44401899e3d542ee8d3309d2237437b8fc711a6100469b4121899e0482152c48501ba15ac1528daf15fe33bc01580210afa371c2d5cb63182e37222bec02b0ad6133c23685e925fe2d8c46f88dd11c237248628fc72082) (q (ReplayFast.packedGroup 6 0x122404d8143026e35cc47f80e68913029c08380b9049a1674090856b0912018c000915f125a3bf40c2899b96c635c2496c0b9020e04e40a180e7030a2d8c10b459d80ca122613f9166849b013c05c8107014e12241268b7f1a8e1bc46bf92211ae604e40738633121d093602780b9014e0ac41264489809e02e408380a700ca24b413c824da2aa1b0c5c186f116bd048605c8107014e15ac2678485013e0284090824d13362324097813f0262238407384e91d1a23e42e98d712cbe35e2090c09f0242019409e9609234e026a090c04f0242385c6a3412184f2027c325910b098613e48af85030bee165c10186bd16ee1de4090424d820e121404f856b0172028402780a7099e266c097813f0262039c47c824d00c600042448a190262039c09f812f0c960ac48aa93690fb2182c4d9965f135a16746b8424d81ce093450cc3db1ae5266e083856b01720284032804f0172041c053892d049b09e432584c30be6503c86c86c3049a00641a890fd21b524b613f8d468d071ba46a340f5890a027c06b85e50bf603d46ba4667846e0d7a207c40f020d070e6a186f91aed02e604a80b8820b040450c40b9814e097c49681070ad6121405c84eb190e027c09f813d158e18d205cc0a704be24b42b58485190e266c2758645013e17dc25184810a164e34259825f0d06057c19785bb2402087407e81050172030433395af03d6243c1b5835924962ffc3e68abf1246181c0e181590eb21faa56bc42b020d2b1e0af903d18aa274a50cc05d1c722b6415e832f02b6031a4e9c02d015656bc487492d8dee24b24cac1430c6924b604a892d014e12144ca492d814e15ac496899b805a1842496c04f014e1914251825f0c6611fc2408683096612dc197836b240208742dd906903d603f4809924b0f9a1b82487c39506d651da311c1430c451b0e885850b0a064744261864b0d85242609f813d1e9d1fae3f58a6691b31a5415890b891474a645e2480985ae138454f82592bc611342218a0919011cb61ed920c8aaf141c4228ff92599041e40481068813130460543ff89c2154c61f85fd0f3e1d3c89e416b8abe4322083c485020e06740b5411586d611f2083c3ff020e04543638485013e15ac79a840887ff04540838485013e155c5b141079012041c2b5872d217e00ac5b18485013e15ac267846d25fe237c37b8dc9030a0ffa396c115014e18cc2b5804f0e5a2ecc3078df68e5b013c01580a70c8a04543198485013e15ac267846d0bd24bfc5b188df11ba43147e3938b25be193c2868ac7177637f4272817f031606147018d950a963d0c344872d114611fc24084b506d61f2c2e848a3953e18cc95482db145e2d4c2398f0306d51cb6097815b0aee1e0404d460f8d2a442c272860e820f0454242809f014e15ac08386f70c66013c39684e50f361a548858b4f0c1d041e0af8b9b020e33ba396ccfb1776041a284c5d72bb90c062b18a40822b121404f8509114604542b58bc3177e121439680971eaa37fc3de946f24c20394169823708b20c0208ac8a3022a15ac2848e01090a027c6fc84cf0bd213a446e8fc711be15ac236872d285a37fc34681851e86365a451c1150ad614240788e008e8b152cabc4509822a121404f85090e8a202691080a68e8b1ba42b580a704b231ac5dd8df70d1e25446fe92a528de0b4c32291028a1304542b586e9197d0a6e27f910a822b1a840278485013e15ac3a28115098e0a6c5e18f551bfe138c2a984bf02ba1424a1e429b822a029c242809f29421a84027856b0de21bb45cd829a822b029c31f874500561a84027856b099e20245e18df925fe2d8c46e8dff1f8e138c9c584c3022a442a404c485013e1d1440480a7294215ac26786f10dda2d5c6e4815909c6062c97f860111be23746ec8fc70a863d223a8c6990ea120d634b954e9013029c242809f294215ac4848b568e8b121404f80a70e8a1e6e12f8c868e8b029c2b58cfd29423462396c09519f918a65c4809e8afb025469b4557804a0722257c7bd205e2f12135c0951aad048609f863a81eb35dca498d7081bb175c82640a784d6048407a8485014e03742b584cf08da3cd46de868f182e36dc97f88df11463d0c2a18a411b0d0c062ff815d0423025c951412184d60484010803f01ea0b7c24280a701ba0c242b584cf0aae305c2be863d0986025c0c58f3528de138c8059261095e2f0c1698f9f06b217a497f847f06021164a328ad711ba084413c80ef2222075c0a28d968afb15ac26780971e6a51bc2578e0105864bfc50c88de8adb154c04b8f3528de138c85b91a305a6598a2a4c553012e3cd427192610f7a42dc2a484be8aaf09ac09080f5090a029c06e85570ada130c31e8021005615ac267846d090a025c0c5946f09c6498416182d3090640bc2be88df11c23f5c8208045047a0c0413c92148afb0b7c18492ff09d21bb45d985d31bf63e7c0f2868f0b924a4c2a190de8adb008416f83090ad6133c3748bbb1bee025c0c5946f09c6402c97f85e905860b4c46f8ad704623f5c07784590d1e52f40eb815b0135155e1358485014e305c06e4549a1761db494f450f8aae12fa135c121090a029c06e80f50ad6133c236826b1eaa37d4204868f25fe237c6ec8f430a8629046c944af85be0c245d98fad1bf109ae8d3826a888f180c223426b81ea0b7c24280a701ba) (ReplayFast.packedGroup 6 0xb7c1848a7280c7048c9cb80a700c6048c3198bab175e183a1e9c13b1b1d048e05386950b2e048c265848d07a6057c62885f31e32138478184bf0ab640a458145f3814e44dc1e98d411d7a00840919235232e39d21e9c597024644dc05383d3232e0cf6270848d0062132c34a863d048224e413582b5125227041a5833d180a2dbc83d810908c203dc217807912e90f4e2cb8123091a132c34a83d30b2e048c26586950c7a0904a1a84e518c215d62818a8487a705349ef8a3d09ca318459785630ac240a47998c0d217a1cdc494871f07a64c64137c07d29a5048e89b85970246018c053846d0d2a37146da8cf5175600ac01090cb107220dc8628fd71f8e50b46f684c322aa18f412084e11faa09e4a1a87791b1e13e4285854b056a18e43ce8657170a37cc36f81e30bd60b0c00a8575021a09ba2cbc5f300c6165c8cb8167151e22ca31fc02b157517ce031859701330264016907b1659165e0538bab0225095e25c8ac10dc1018e89b8257014e018c73a8d41003e1a542618597258e48d478c459784ae029c0318e751a82007c9c2812280c7469c34a82410ef2455413c80a704ae350400f802b0246018c421884710923f1c8208fdf285a010c78c81851c56159609c886284af095c8d3812284af017c05386950ace159412b80a10be62dcc5b78d311a3e18fc31985ed09860904241836b0d861e2c2cb45f38aca095c05385670c7a007c34a84e522f6211c42490411fbe130c120848323461de427c85430af2035409f94c5047a39942f980308acb017c0f98945108e21248208fdf0376029c31e84c3090613e434a82410ef2455463085430ae217ac15b879d1add095e053869509ca2cbc12b8b6f10ae34c212bc01f09ca029c31e805f0d2a45ec42188491f8e3f7c12b84c30482120c8aa91a3285a1de427c82b70a863b942bc85710f3a061409c85eb1ca9095e2b3869509ca2cbc31982570986090424191a311b226ec96c90bd0a0627240bf856484af466c4dd867304ad1b160c083108247029c78b88911bd6029c2468031272e3b8c2658caf0d2a465c74d842f0246359c31e824112720ad48a48f7a824712348cb84e50062132c6598caf02461b14046926918ca393480082d91a2e496a448c0a71e2e139489b88911acd1a9e12086a7286922460538cb3195e1a548b08ee310af18cc4dd46a7a5b20daa31ccf031a45048e04681228c532dd495f83ae8c47130c86c45b186d650d22ced1d72195071609f81c48ad704fc73244f58aca187427a4569954a147427884be89133ef425f442b8bb644aa102c4c509ca31943629269011a385416c82050571103e01884392ab239d2181c5ed01ee284214dc0cb2c422d4a135c4cb28b63ccc39b92d90f59048600b8124820f2fb441e40f584fa3c5a05cc4e50241029e08380f5284a029c910829b060602e407a8107014e3c8c329826a8607013c05c80f5020e029c242864b2216130c8af85030a1625c47aa92b9013e09e45eb9277190a333a14dc107112203d2135c09b05124ae205cc0f5099e041c00f846d053602e20ecc543148102e605c8107014e12140ec814304d60c0c3298f5101350c0e13580a70c8a041c0ec8143027204bc027848501ea133c6d8809f017218d41818e3118760604535430385621b0c5eb8a4117a909ae08380f5099e00ac135429b881e0a34346859f209a15a4421426d98b6243c718426b983a4bfa0ecc40f01e9048626082df061209643228e1b178103d6053922101ea02e426781d909d21ba409085e91ae904860ec84cf09d2048416f8309017212142f48b771f5a4d2404f41d983b203d4090826b0dd216c2135c1d911be475407a81210172041c2b584cf08da09b4135828d00c60194002859c84d7041c242809f01ae46c4135426d84da048422980a70546041c07a84cf08da056ca5b96590ed60a6cb4d83a08537025c169830284db041c26780f5024202e405380d7170609343538d1283b3048446f91d501ea02e4083856b099e11b4242826d03b23544146859f23620194002859d013d07668ea81d884db029c09088df01ea02e408384cf04da2ddc54b824d1a1909b609088df23aa03d40ecc0b9020e133c23684850c523cd44908181294e49b207ac0a7244203d20e1c85705be0c24325829b054e0964a42909e81eb048405c84cf0386237c27480f50bd235ca07ac4cf09d2048405c80a703b2528407a41d9814e048426784852512528404f41c3814e02e408384cf08da070c6b991d516fe0764688824d0c46026a126c0ab05be0c24151832f121e56bc31c92d683b346548ea813904d9070e05382a703b1048605380b9099e04848ea88df09d2070c37486f71a922d7c18486450c6613942f48d4310ae32720e1c0a70172013c0e184c1049a070c8af80a68387029c05c804f085635cc0e18b77171e442c261863323220daa215c4cf26060482126cb7f1a8e1bc46058d7e8243029c05c81070ad6133c236848502420934215828d00c60014244809f244216762ce80e781ce04e477e459d825e290405581810a8604941c2868d129512269109608849b0484083824d0912018c000859d090a029c05c809f2442041c37b8d4302721a340738951030a3512496c13901cd167605c8107027e04c407383db274e266a244c28d020d093656b81218172041c090824d0b3a)))) (q (q (ReplayFast.packedGroup 6 0x2b22330c55d2a71158e0c88abe877f1fdc77d8b430fca2c721dbc0ab077d0eb61db83ad26810ede4db83b7137d149e4e589bd07560eec4db448993d229c429b8a6c87a70f4c01841ebaa4e087400d81eb018e21948f8443f884a1084370442b8e6e40421e9d5ef07a637aa1e2c90325810efe8b8812686970f145288e1314890cf63e2860110410ad653c87e714f905865308a4d074e299a092c12515960efc58283ad1621054e7e281611f361fcc592412588523fdc56541219f262fe2089c12100c604940a98c97192610fc0894153822612340908031024a018c7af82b51c86044c64981531e1644dc8cb8e8f08560cf47b042b58242018c09281131926132c63084e5192e1a542b18561205226cc79993df181a534c39b807d263245c2137c9930e51049608981252962252439441258226123408984cb109a23cc265884d0abe1584092834b0a4d048608986a1009e22cc090426b9d1a4c7caad412182261234090811300c6198461386a1009e132c34a8c6102a63aec1358f030ab640a479982b50f2a1be4770426b8d42013c2658c6109ca3b6434a8edb04d63b24613826e86271dd489841258996213401c8125115d0486089848d0242044c26586a1009e1a54120863d14bd048608986a1009e132c63084e50cc244dc0318695024235746af8b6b1a9a09ac137c6a1009e132c870848913920c4a090c1130d42013c2658c61024209ae48884e50d2a18f459786a68243018c33086a1009e044c0a988910996318427286950ac643841898a13048628640908c9b091226cc13586bb263209bcb4a4121a1c20c4c2658c610ac6150c272869522aa09044d987790241286608990e10626132c630854309ca1a8402780630d2a3cdc10b8c6d0be2122476a88df218a3262509c6a1009e132c6268f0d0c6a3c3c24489c982822e44a2d4121885e13940a085f10aee23d447b907322420bac88782c302de02247d58069024126ce4d493a1226116fe2df86da8cc3044c265884d0cc223ce01c88af89ba196c741849b0ede2f2a330c1130d42013c092c4dd0d2a2cbc265884d091250d47998737029a137459785630f5a45c449486610c3e23cc36f801b024a01f403743198be255120b5c4252591044e0b5811300c6055476b411380c605ac0aa8c93022605ac89b8155136622bc27280631ab6377c7858f5f0486008434a90570c42272412083190f3a17ac7b349c9827e04e47478e4314821b1425a9440915f22bc4d9c15502d6018c6ef91371ab6018c7af8c9719263eb4747813f09ca008434a85ed06312686310905693371f74302493d9342268c1d289a48d4f130c353480d80724b2c8bb80a08d77130c2448cd122e1170e01c81c882d71a840278113226e018c0b585c302aa34ba2f9c3850d89170e2e1816b00c6055476c45c380c605ac2f98db30b8605ac2f980631b66519c6d78db909ba196c74187c50df236fa2f9c5f302aa05ac03186bb1db6175c2688b591d751aee0aa816b00c6139400f869509863f5470e81390bd20c622f9c155003e17ca2e1c5d70a8a170a311c36b0905160e14485828b87134401c84dd0cb63a0c24d87b50a1a40b427445b18b8a126a17cc2c3056f008c0f28285212a413415b884a82d709840b542b7895242120b5c2f90c46018c89b8d5d0d42013cae3816b1e1a27247b4893d128a211c820824322ae1be404f8f6f0b620ada0b5c0230d2a139416b86e12b8e1a8402784c323461aec7b4816b1e6a524c49e85b30ab6170c722809f1ede4364b2080890bf63cdc0b682fb23a51aee2ee84d11365188e17c86bb133617a489b880d004613940318623128a21247ef82910486008c34a904d22fa129c0058fb50c42322c12046238d2a3c3c261831923de188a4cdc99b05f12716148904c901b018c4e28d3e8d77008c2f9c69509ca1a8402785f3013e17c409f8319a34609042a1831887a336c404f42f980c6378417c8dc307a2378c5d386a1009e1a54261893d048250d439b82b50f3a1aea1e8c695048218f43bc85450bae3b5446f90c5183615c217cc0631bc21a84027880d1bc63cd404f85f129263cd434a84e505ae1b840318ba70986468c49e90d90b8609e4155808905f20f42406c6950d42013c2f9809f09a21a5484f824105561de46e88141101a3f7c47192fe9393381c4a249c5928a475446f80230d2a130c76a8d5f1faa1a5468482410272152c3bc89c493673d148aa499b8bae13449f948f191e202124bacc6f093525c6b078677103525462618489286d252e65882ea87a3018c6e88de9086637840a0869505de0bec1e884e123de1b840b685b314cd0f466f484331bc21e043048de3163e2a8c1e886b703ee2c6a49cc42f29a105ae0b58f6891b3008cb1c489191223aec13e8ec891230a0c13d863490c7218c6d982891d91218e142967690af4e3c7ba46bb8df237a2311c1391c510ade15b8622879b0e241e64639801238aa307c32f02b603ec50e43cd84fa04ec1e691df1159142635d87790a1116c63ce8ace8aeb152c09c930682471af45eb923080c7048c03182df06121a54261863d04820b5c2728a1318c2282496c86570ac21c7c39b94348247018c34a812309c22cbc16f830905ae284c63a86570f9618f42d8412382461a5427284c30c7a09048d18575286917ce2728a208b2f0894166412380c6) (q (ReplayFast.packedGroup 6 0x3c6435f8ee505ee3dec15a8d690042090c1498e9d196a32e41308f610056432c41c883f107a17b407b88711fae235c0f2868d29e241c40fd8621058e0b14a2d84f90a76150428a8361114a497215ac2f7094632ec65b8c9e84b73dec78c8f8304b60ad417bc6eb1f090ad678c8ded1f06098457f8f611ad228e400f8843108e21247e390411fbe0ad410b80490f0e050c79f85790a862904a4442b5a08246f4772864500560114021823d01de0cbc0ad85fa84b73e0c78c86eb1f0a37b478c8f831f0e3dec74e829927d221247ef90c7108e410409f82611ec20ad4772825b0c8a3a747bd825f005a128c240860709f217b42bd8cb10d522aba15ac2611ec23dec74e829927d2212c01182b5219a35a215ac4e5105a128c34694f120e21884161938d0902248c25b86df0cae32ec65b836a84b746e46b441f994c6096a0fbc7b11ffe21520d2d1a70fba41b40fb8063226e06940fc86ef137a35042a2859b02aa3c2a0fcc1f903ee018c3ee87d3226e069478e8f7f1ada1d8415a80311f8610c40aa851d1eca144459d8b190fce204c59c42b58fba018c15883e91dd22e341218fcd06fe58520fcc7dd20da18f435e824103ee018c3ee87d3034a07e43db8b47137a1ca43f98781168a00c41bd83e716aa29f42b78b3483f31a2403186c11efd07de8d387dd20da069418187b700c61f743e9863d226e178c59f896b03f20aac15382ad00620ad417b9409156a2c2c0fb8db51dc634c400f8ba8856b1f745c68b210e5e1ccc3d68b0b0ed60e9458a41f9834a18f403187dd0fa6178c18187b70986427c4dd86990ece437431e8b3f0fba0ad44939647161607e46da42b58c7a2cfc3ee86a10c5a2e341f583e508a60ad458581f91b6a15ac771462d902616f45908b0b10fa1cac0fc889911de18b23b3c63d0fba26bc3b3890307ca2e32181c0631efe0c0c3b0d09f0d121b0603191371ada1acc0aa8f648bc7241c35e82ab00620c0c3db8b3f168e1ca43f9878105ee2d147718ab50e6607dc5854303855a018c7bf8df100c60aac15380310fa23ba217ec47b24e6137c61b41a5834a018c37c86ed014e055478941a58fba1b0430580630fa606942f187a30dda469c31e86a1009e130c3ee8fc306062e3442682fd05f6386c3b38af324ee1e9c39b945a86071f747e187790c7a44dc2f186a1009e130c3a485bd0e5e204c4589277135e09e4156876113ae376c6fc8cfd08660c0a3d1c0630fba1f4c31e86bd0c161e8a360c6ed0d811cf6325873c8fc30d2411847a7906a3b4c6ed46c1a34e1b040d287dd00c61f4c30287a68fa71f4c81082408f4f0a9c13c85e30f461de405390f70bc6284c3b0d1370ec2355c6ba8d390a8a050c4e5476189a21d823d1c72905f6276c3f089d88e531ca452a8b1e8d831b048d3899a8d83130c3ee80630d8206948d380a721ee1f7484f863d0d321af485e87ad0ece49cc397886315e50696a2781a70f4e1f7430484c300c60aac36085e30f4610a43fd87ef171a2d1c43289d71f9a22c41bf8a2905fe069403e8a948f471e9c3ee86090986018c15586c113921bb415585e3014e275c84f863d0d7a1e8c509813f02aa3db23d1c7a307d6204c15a47a38f460aac3ee8b8d10ca299c3a4875907c20dfc44e807d05fd27263d387dd0c12018c4e486ed09861f7415586c1014e277431e86bd07d60f94409831515e60ad4b168a1382aa379a4eec6ed09861f7415586c10bc62e343948ad1163e3f342de863d06860cfca468b011636066c0fc8a8d02ea38923d3c063033a1e9c4e4c9c913af055404f49c98fba178c30289c89397008c9bc49c989861f7403182ab0d82114c04b8864938f0a2487a49bfaab6434cb5e482b9056251a4decf7f0dde3c5a4ddc6c115e11ffea588ca88fdb0aaca254791850a39b2104c09708020b4c16782ab08a60c1c7448249046200d487e945704121e445f847a78fba1e9ca2a81630556114c1fe87d30b7a054a3e8cf011fc231022ecc5350bb11d9e88590b90ece42f215ac2b50ffe1fb454046958c0a2e32189c313097d12ee25984ba8227139416d87d080c7044c31984e50d2a0554350806321de2cbc4dd484d909a276c3f389d6936f52c4ad947e5aaba1f924d9c4e51ea5265625c907484af12f412b40e780be039a4c9c55d186518461ce8610813302645664835874645aa40bc90929551ca63fd872888571d2c215473f89c61cfa361cb0d0d851cee3a7873a86930d2440b46618d3a1982058c55b016118de31b88349307533c8a6447b893a11ea40bc353102d24f61438a5c9223127c5c040b18162489a481c5bd1f9a0974110463b8c76027a479c4cb211522ce05f9344915f027c747489183165622414cdc3132a3c322fdd345018d149627985248bcf179c3ca452581d614922eccae113f9048609085fb0bb2597474e47df952a2a4c3ef8a908fef064c5fd45e78ff21fda090c12110523a8a2ecc5e70bb23a6a2fdc5fb1d62178c7524865938e1fbc4ed484d8ffe1fb44ee425b88c243a412d4805815a00721deca5700610ece4118c1510350e9e1d383a987520ef41d989be8753268c1d489a4874f26144c183a7130d0eb61d6893c8fef1ffc4028b228fcb26a49d090008f2b1e545a18801163d1e563fd87f90fe62c72394c7e10ff22c8235dcab7157a2ac2353c4250fad0ec65778ac30762) (ReplayFast.packedGroup 6 0x3b5c3a98ee283ff1354671942c80d307f4034863f115d01a60fe81ff0baa151412182930c0e08bc27c85030a16096c23b806901ee012c41c90c507d501a64ea8aaf15d219ec0348b3d14ee05040188725160e0ca405f822a84b713147d486eb22923d9c6498c971eca204427291190f7e4b6436d8669103108bea2d935f0cea19e454d899f00d2287c55241ff9ebe452474d41fd9ade2dcc6ad8d3116de347c0fe86c9063e141c64786311a16211447e8953243d07f668f85e11ab6144426a846d0c0e359c2a281fd03fe1884a2d84f9283604520ffcd1f0bc2356c28884d508da07fca2d86790cea08bc0188e3d11fa342a117c29302ca287c34681e5154a0b8c4a641ffa83611dc59b41fda6be506c594403b80b202640fe81ff093a1914240803b2a5e12743228481007613e4466822f04a7127487f84b309261914240803b058a4d52117c299045e28e442486eb1fbe0dfa117cd1f1ace08362a281c483ff07f40ff849d0dd64ea46f841ff841a07f404c822f05a228e44248fdf10963f6c00f8303093a4d545348261114e1bac7bf8ee90a8a175412181cf006212440ad81e303fe07ec310831b10ea1202117c1fd00b2098445a420d83fa016404c820d014236d467a8da30486178407b822f05a2181a117c97b133e3d749e9420d85a20c0c24e8607045e4ea451c86eb10923f7c7748ea11efe03dc09f8ddd0d520832117c0a11a62359c68f89450bc2151409f81c5108621244d6898d09f23edc86382c107da053c8a88d0a83fb07f41298059013208bc12d8ddf08da1354a1688c7244255846f5425b83fa191418f809900b2094c0fe822f147221247ef88431f6e212c416829904b63d9c6498c971ebe473c2a281cf0062056c1978457063a139c319890f1c8604e4a6195972c850c764248fdf039e00c4346832f192e324c425882d219e0a6466f88db0592004c7b292e10c660e1448783f71c861de4a61425b9f8e50b404c422f8c8a33d46ad822f063e359a117c29916de2dcc2a285d5063a210c4768065039e04e40188d0b065e02ac48794d7030607b4ad78a2f045e08720fec25300b2026412d81fd1be60e747b341fd83fa1304833831f0a0e057430186790cea18c432083351ffa20cc2aa8569048630a46158d8483fb0c0c1f28ddf1dae3d7c8e78a390a8a212c42388491fb641047ef81cf0062056c0fe83e709f20fae354857087cf090c00f883b008a03bc8c341fd848607f4106831b01de58d406791731c850f96015839d157636d212dccf51ab634c44a2802310860c746b3825b063d0c76346911684b72514425862129e1094e02c809901420f9412986452442181c2f089d50d561a8c354825b0a8a0c7435983e71bbd0c7667a831d1ab50f9e00f937a84b737ac7af8b331acd094e04c805907ca028418182530bb6159c30395ba84a7026402c83e504a60c7c283825a87cb347c6d188af073b50a451c425b8c420c0c050825320ce19e433a839d01de5a0c12d83a51bbe083476b43a5a2922ccc6da425b8142356c12d851107b625da1cec5e113da096c07b897912da25f412185291b6a3b5c9298e1e84b7178467a8d5b25de342a129cdeb1ebe3b8c8668d6680b32de402c41058a223b5a02cc4a3013201643dc86450c4a120427c81051bbe37ac23684d50a8a506c2ea8511022a3eec3034115a5e62cda082c4a300b2191412f8099020a128c322825f2a4e18943dc8115005a017407e83ea822b0a643758f7f074a4fa475040598dd602641818059259e3ba484386eb259e37c475089451092431c37592cf0bc2008c01984a3239a29a412d84911efe078c2a2813f26f232c43548fb480b32bfc08a8ddf01320c0c28886eb1be22ebc5d58da30bc2128c5da860700b25a0c15d8ae4822b2bfc04c825307ca128c1ce94cf07ce04541f5c4a30d0a4e3434084810d0e12dc32e87310702569c3ac41158946094c04c839d07ca00b41f384e5299e1a143189069249626e41f584b70d3a04521f5c6df087e403a1f3c35301b6247c6378680873b128c028839c84a7094c04c439d86065682129c4a3299e00b402e823d07ca016449f8bb50c420e7202cc4e5094600b402c805d0c0e094ca0d84410e9219dc338938d096e348436f807d005d094e251802d00ba094c2408677123e007429287ba87cb1bac774894522ca0e964248fdf10863a847b28f071efd0e7682b8c2a86ff3a84a4c8f7e86c3507424084b30cd241fa19bc52306860cda181c293053236d217bcc6f09210b1e26093211c1e115cae9847a8077127432d84dd007640c2162c71d0c8a1204276851f06860d3c0c3925906bd0ad626284df093a00e424b865921fe226a04cc099056a029c7878f2900722344ab342b581320ad40538f7104c2560a15ac6f70131096e26084a3271a18c4275889a820f18948ed40999f06041c12d90971f06096c78c82f71d3a130478c8cbb196e02646b48c0b1dca090c01082611ec2020441c8871282a59f204cc39d0131096e78c92211dca0bdc78c8ded22ca35a451c8847237a09847b041079e323e0c12d8107214a0ad47728f7b098a43fc7b0846d042e3e0c870804929fe393a15ac1f3172d041e7bd8f191d3a0ad46b482c5042e1e1c2178141058e3b9408382f6858f1314322848309f217b407b93f8820f09847b0802b028210bc08390ca858b))) (q (ReplayFast.packedGroup 6 0x56412982c78c060b1a129c3e515fe024c04c803b09a2094c1818d4287cf177479342538bae134412982612ac50f96049803b02022bfc04c809300760f92181c5dd04a7007c7934101814e370a049c37f00760564049879f09823144184831f0a0e05a42ca8c710a02155440840938126026401d837f020202846a08e751b8a3c5c2a2813f2582210c42490c7060611b426a85a6820339d46e28101129e3c2c2f0851107b6094a080ce751b8a3c5c2a285db0c0e040424f8625259e3af478e92c509b21a2c421896910a504062ed813f1e1614440808253a4a638aa080c14f015629d4b41941b0191024e01d837f02b2026404981010b563c5a080cd4102023c2c24e825323b504062a281011b890f2e81980a30715040600f846d09aa2672049c03b06fe056404c8c510612024c78b860302c6164a049d0871b8a115c78585110202056c049903b2bd24564715813913150e9625984b91c1d0dfe01d815901320dfc1d283cb07ce02841de828d07d6233424e82c1134d0fae14680a709a234fc04f801f0bca41321f3c635014e253c6e180a71ce65a4c8d843cb87960dfc1d2863507d60a2c0538dc30c060f9a1f5c603051a0f941f3c8cd093a0b042ee8ada87cb0a34053831d1a7d0f2e1d2837f0612029c26083cb1b863834a0e84ff0a0a029c6e18b9b0dd2446c6e643cb8c060a3404985dd135a13ac16043c58e9a12621d2c3a506fd0c0e1818f0a874b45946a083a505a23c2a1d2cdc5051a0b9a1bfc3a506fe0ef60538dc301e30984078437f874a0dfc1468635066e0c746a1437f874a18d405383371e1a1ba41bf43a59b8a0a3431a8f170a8a17540824337851a0cda1bfd2cf1e490cde2a285d702090cd615d8faf07f10b1612f8f3884b7135493741fd89ba54fa0e7c4f918d1037627884f3025500ee12d916504b62de412d8099007607f406e81cf09a2029c7b58de51dba175c8238e34839f128c92284f9039e027c0538f6b058a37920e7c4a3248a13e412f8645014e3dac6f285d70a8a040402e85bb15b20cbc13c81cf0135096e06e81fd013200ec268825b066a029c6b092211dba090c2ee9097013e03dc9ab4335814e37946b09221208e0c76703909484b703740fe80990076134412d831d20ba027c0538f6b1ac23b7412193cf25fd0c76262864528b613e462b809b20ba027c0538f6b028230c218dc0a71ed5096e06e81fd013200ec0538f6b1bca358400f84d11b41037615a80dc80d312747d4863100d108be01c84df26025674ab98fa481bb0b4406e42158bae179475340dd842a4b3c01d81fd013253dc967862509a21bc477c8f9500460a4406e4215807607f404c84d1042a127411780a104b637dc2a292e711a64f2a12dc22f014200ec0fe821501321bc412d82611f29096e24e85450de213449d493cb0d9e0f146bf422f80761bc40fe82150132134424e93a91c0235fc129801f138a3be210ac03b0bba02620fec6f7007507e683c9138807708bc5bc803b013208bc12d81f91dce3a7c6b59149056a3d8a0fcc31b042a2b147b18e9f0a2217842628607011a00b463293dd03fa00c421781f916310c6e74f84c51ad63d1c7b1942d1196431c9108f7d18ae4f64018425ba0ba08be01d8f8b013208bc12d831d22ca026401d8f8b045e096c18e831b09463d8c26a8def1d3e3b9c011829111d2330c7be8545027e176c10692bf26f213e4421877908fa120446984b50c4218c43208335047a181c28895311ba616a40b78e510f6a02acb08802d103e1ce48e0805c866b008c1488fb5001e078c9b78e51005a416218ec31b1ec63a7c1d28d6a86370b446f78e9f1dce008c1488f7d0a8a04fc2ed820d257e4de427c88430ef2234c18d8033093e50741b084b3092a14349678f8909b2181cb6985a886373a7c6f78023257e2124863813f1ad60284181c4b1128d096e01d822f0132096c7be830322ca35aa181c03b013208bc12d8f7d05a23d8c6f78ee7048650b485080d484b737bc12d83031ec6144419b80931bde3b9c14882bb13550c0e7b18ee7052235ac173d4292129096e8438def1dce0a446b5909510963f6c12185450046175424e935514d212440f18fb503f6188418d8481041613e40979360845f00ec6f78099045e3a7c12d88cd1ec6178428892531ca20b8e28384c10e59096e01d8def045e3a7c04c8f7d04b63d8c5998d6b0c8a128c24084f9058b09fc106425b9efa189474f85db1bde04fc6b580a1258221248638fdf293213e426f8039128e1a4c0b7910f036a026c07795552a3108be04c803b04a63d8c6f7822f0f3635aa117d42d118e233c8ea838f212a0b9c06a422b879625ca105c8a710ea0332082c143020907f6a0d852328b6082c07541cf82864d82082d39f039d01661f983bc807700ec15a805880d343fc24e889a80b300ec02c809900d2417432292210209045642e88ce820b041426281151ebe22bc07b8c57006210bc8d04115898a120c27c942d0a22231c46590c511ae315c01881151d3615142ea87870ae1045607b85e10a7504162628483283613e46ad846d09aa14449108d1f0bc2181c6b38545022901a601d8b970076016404c81fd00d208ac76b81051cca1354a1685e1119621bc64794dd1c3d08ae03486c903fa0c7c28381670c62287c31f8a071ece325c422921f231e4f42034c1fd00d2) (q (ReplayFast.packedGroup 6 0x128605385251b1a378c2528db30a96202434684a11ba112962a582d709ca00842aa816f094a022a2aac0f7036a15064338869232a410451f811a894b008407b8025209246dc25284a9107220f414381e5002a2b4c86392028a77027c5d18b09014e0b5c2728de30326157ca60808b1ff658440128035025e374429d80211b66191439f89a9205e1b8425b84828a7741248db916f03e9003604f83090b32003429684d1014e363497f912321d514b616b8a0909ca024452988a9006a066c7138425087e0c1436e869d0d3619b44f3400d89a2027c0538b0925fe237c8629393174e3744126854509a2029c6d980212092003497f4525825e04d445b8d8c8a2b04bc0a088b71ba1144e07f809f1746144a165c0ff04c21394031809f1746029c1658f710a26379486e945f012222a4629827905523b740128e49013600848888837236d144e16b801f258204fc276c8471092410486383c981ee46dc9a681b48597018c05384d10596517c4548edd004a008482442cb89a2029c0318db11bc903fe18480970a1203fc1e482cb26e62df482e8dff09a2025c4a3875f1b2e12646ed84b382060ca40ad963f019e320c1fec49d26a90b2e1fe905d012e2f0c6f38dff099e138c0c5946f0d620b4c3f084590966376c24c8d970de6225c16586010c8512ce5e1946a87fb41741fe444f89da392a1fec7531bcd0f2e23684b2879303fc1e58b7d0792517c12a8e010656482a1e4d05d012e4b2c16782c3007252a43af8b7d26e6137ca5885671b7a38046cb84c303ca18741fe801d1bb61e9c051838907924eba1fec2ab145e056c194963f2d120ff21e5c0ff014e379c87b8f7681ff025c00f80a70ffe03fc227851300724dcc965894716fa1d7ca5482c302de145472d8e71051a0f2c10b45158bae15142b38645093a4914a4684f9295a0a349b04513814e1ffc00f80970a263dcc271818b28de0b4c3f085e9051a413488f84a702b6041479e4513814e007c04b84d10bae15140828f3d0546144c725813917d62a6442186ad0d4a255a289c7ff0499113e07f80970a264dcc28a844f1f2d14563af8ed511be47545f5844f1cb9144e053809717323dda07fc09701fe14549b992cb0ebe0b0c289884b23aa20b446f8ed52a023bda28ac0a7012e3b7c962884b23aa20b446f951128de4cbc7b940ff812e145407f803909be4dcc4a3849d092a05bc28685131086234c29281551f2d149626885d7288d144e5f59095050a389207fc515014e025c7258edf0a262fac7b9884b050a0794a37882d05863ee407f4515814e025c3af81811eee130c2898f7309c6582ca3787510abe005c16996608a27134407f450986120a9207fc01f014e03fc76f44ffac52413201ec4ff007914063798de8807b137424e8493007913fe270849d2062196c249851b0a2e41e436d8aad0f963e7c408868083f31344793403d893a00f40fc4105854204121e1c3c318b913c608284a7209913b64b98f3c89d7012c885864b21c513a62a5868f2d7a0a0c41684ab113d12ce346825a89634bfc824892b11bd0f0e1c483c289431d141c4828b07851266145897288f7196c2d886dc88e30e44517446f8ef6500c238846f1155113e153809716fa116485844458eea12fa220c4670f5e4262218c4db09424ecc0198c728467138c01684cb011a499c89388bd05ba44d48e382331f6510862d3884308690fb60538de087cb1dfc3c08f22877b00741c5c71903e10dfe251825f0c8a491434385bd12b616ea163d5d3140909b64308e288497113c2228358847f097c2dd410789821d7499f40f188ae06141978c488133130c27c84770a1101a601d806901263c6c05382b51e21024e04c803b00d23c6c2688dcb012639ec0538f1101e2041c6a380a1003e2fcc7189049004a137c042815119b5041e78d80a7129e3c42078c03b00d23c6c6e580931cf602642688f2301e236c46a340f180d200ec6e580931cf63c8c09f8f1b014e3c4404c85e509a20c2430391cd0a1a03c471894dd279223ea078c0a71e22127c534803302164164078861b04da31ba078cdcb014e3c4424f8ecf057a2b6a049c0690076056404c80f101263c6c2ee86031b96134462d8309129e351c00f904d058e279429640f180d200ec78d830901323c8c04985d71b96134462d90871a8e007c27488df209a47545158b75028638c404d80ab03060e2c48240939e36029c788406981261314078803b0132041c125806906fe177489280a71a7e03dc26884e911c2410402588dd11a6237c7eb8c4b188e323c9108e291d7653743748245047e144c612424b898a39d412580691a823c2c8a492211d79092e73a8ac504963334785812f0c71041e04980f100760264083837f056a029c26884c51e1a15145bc8d3f25fe237c47390c522424e4c87586351c522f4c85a8eba86ff0ad404f4107812600ec04c8f1716f235043a982b51e15003646f800d24d9001e00390ac81e34174049c03b01260ef4078809901260dfc01d8107014217741f292cb128e10841f681691d8d0fb6303849d13a10fae1308d4887cb029c04f8d3f07ca2fcc78683db1c510f960538d3f17c2027a083c0990076024c07883e5093e041a1f2d165013e029c78684a304a63aec92284f9051a0832129c4d116cd03c604983e504a603c2181c77507ed094e1f2837f0076) (ReplayFast.packedGroup 6 0x64cb599147070a048c8fd8d7e8133355c0aa809884ab082c01c94b10ace02ac82c825528f6582c0c996b3228e11ac50d8123135245a4a228713072e1cfc16782f5082e30f4938851b0c1a08dc40d832b29960e0423c829a84ab1ba41058319007241640aa809b19f635e46928141051215149b084f9093a491412a41238986137ca588a1b05a60bbc0ec81231f7a3f8a073c56719f6026c68880e7062b1a3c14483890956308a189cd1b09320eba05dd10b0df6241a04cccfd1afe0cdc6bd400da86a2eb439e80cc800f003404c84a5001a0264184800701750bb63b98444800f1ba404c82ed274e0c2410584df2962134c17c83131b62134c1898d9525fe237c34780071e850c4e1d7941f1b510be6155873503510bb604c83fd0072229c00e82cb893a194c12acc6f14d107d601c94b1049a07d482c420ba8422df401c94a906820d0c01c94b107fa28bc453851f003a1c6428181f106564d6a05dc6e9017507668988773062502ee05d80392962159c0ec816d1c7612740aa8a6926aa026c32f820b0a36145c12a8399033217042dc85c5245a3e7c165801d05da02fc17c82bf0c8a22ca17cca570696116c3d742ed88fa120425b866910221ddc1eb87ae8597146c24e801b18de191419580c728ba311212ac09b14d200e44a38a1b05a60bd41778fa32002295c1b9832b06ea31bc00e80bf0911082e7988f5883f303245d68f5d125d06a6261875117ca06a41b541d9817600e482c84df2962076424e8a6926aa197c63792450c8a140c062831528f6147c1a1947f05de26da0ecc03920b252c48a3849d14d24d5432f8c6f0c36287c105832b0a16162c1db40bb812e4b2c161875f007252a48008b7d08b202ec0ec84d3028604ec1d48d95054e4bfc3478d8711be3f5ca5e40bb96fa159c05d81d982aa026a05dc1030ebe00e4a54900108b20d0404b94210176095419583832416149c3ab87ae8177137c01c81d9017600740facc6f18c502ee05d80bd075a149c15f86b7286907664c283a703c2261c15f86050756130c4c786b50f1613d425f41478a06322205ac75106d5027624e848108fa32240a38eb881330c2437480b5013a035c82e81f518d6035c363856703f2130c31e94a10132138c0c5946f24c21d4453f82d3286a40bc0ec84bd17ae090417690bd1c36180410bca2f270507660c584e31266174430087d48133134c04c81d91b72085c2748d9283b3177c359409988da134c0c080991b72085c141868f010620b40ec889e813300ac89988c7218a02620fccbbb013631ac06b84d30d1e1acc6fe84e3031651bc9308a7f05a60d6422c81f91b2a13a410d8dbb04f224d20fcc18b273a005c93084e30abe225cb3089a90e2a22420facc6b01ae1b1c2b38453214a07d431e82ab2d921af45eb90fd299a528c4508fcd0fc2321434a8bc683eb31ac06b846d03ea37f42a285df04b507d65dd84530293138c0c5946f14fe0b4ca35409d816a134c0fa809d013e14540fc945f012243c4584814883f337945d3863d286a13e4281850b0c764744427409d83ea134c04b809d1bca374431e94a11b66218c2748d8d03021ac404188831fbe1bb46f4845f0132378c300946f24c2225c8b487c88133130ca1a8a4108fe12f404c41f5834e37945d39246813b517c87b809d02933b7404d84e91c9102d637484d307a2025c053805f09a602d407f84c31626218c60940838d1e41c4b3f82c3070a020c04480172d2103fe00f8583013502d6269941f012e029c2b380b51c92130c58984010bd20be470e40b588a6025c0c0814911f20774302814908a6025caf481812c22504408184b9096a12f41c887e1191a3282006c0ff001a07d419d81f909e217c424e9355089e143407b85131bfe02d432992451bb613e45438784816b14942f8910d01ee36f401080b502de064c1658d96816b36f45348039143631bc1778287003a27dc05a8a488a4b04bc09a91471b2d144e2b3859909a2151476a860711ba25a42d344f19b56129624e844e83f303fc19d830903f212749aa850d25822124863884711aa410400f813f0de6433c2f880f722ae0344252906f0a7e06d41b1840509fa38da0fcc01f0bd2129474581f90ca639b2252c2a109e107e600f85e903f23abc24e93550a2e146c53486590cbe52c414f904d094e04143798e8b1d6e4e9c2249081075e0b1c09c84a18b6e4d8440d84f90cd2120219dc33b093a113c0aa8e00889f29a401c84c528be02449af806f18de5a5a19dc309089e4b0442490c7108e2354820813f0be2007c24e93550a1a03dc8db915701a214fc0da8029004e10141b181550e822004670833a889f007c26f94b11d66130c2f4844f1d5e1d442358629075e433c09c906f09f22f62235c1932d664e9c9268a1a889f17a400f856709a24cbc82688df23aa28ac40b86c30f2107d600680ff013e2e8c05381f51bce4374a2f809121e209e41548edf1eee3cf428a81e51612392c227854b0e8a0e24266929d11d907d600680ff013e029c6518ca71746007c960813f108e21248ea9041218e3f7c46f84a11eee1bcc07b9157236e034497f81b50052009c202836303ea11aa250d2c1219e04fc83784f9255d0036130800c8597152c2aa400d859603fc2b38309013e2e8c289800d0a7612840488a5305ae282429681990e8e0c1463f8fef13d5))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe2fb84fe83870bd40e182ef09ce029c223944f10c642548ea88df265e215a17ac0a7003e13042a484e705ea3ddc1f38f7285eb48842608549014e0bd4b14831c85eb029c3748f70844f0c2404191a7044d0bbe04b9261095e15b2113c227013e029c6f280111bcd089e1848083044e0bbc9108dbc85df020c0108de70056133c2368e01098215246ff942d118e23fc6878d96844f1ba40538de48107522c17783ed014e3db4041809f014e326c00f84c30d4217dc8268279050a49ec11340838d1e029c04b94a11db20a140f29095109620b413882c308023cdcb5e8e450302020a177c31b0417029c3748f6c8177001c168830905de055424e935504160be475380bb05ea49148018607142d0bd617a82f91f1e082c7538bf31cae0c0e24e8a69007231ca17cc2f505f2508400f865302aa026c7ca8ea705125a1217cd42105ea05547ca84d3003e3a9c407963885eb05546fb42ef8b5e007c37482ef1f22381c2cf42ef99ae334c00f94211d5217dc07b82ef1de2167c146868d1096211c424882d2082431c8db800b0052009c13a92630ca6101c7a78817111610b40de42efa8423aa466b8cd3003e4b144258847105a41048db91570052009c122426d804a4122122c2451849094e3e0881e842b1d3c1e241738ee21f643ce83f881e318f4939849d048212ec2499298817708547c740078176001c07880631a8e2d7c18480a71a7e13740b986f302b21f1432d90790db505ce12a8d4681e3001c05d8d490d06001c05d80a702aa34fa05dc00704a60bd405d80a720ba027c1368e29026a152c5d180631e22311c6268c4b098a0c2407b80f11e060bbc31a8c571d761a3401082870aaa05cc37981590f8a0be416190711102220c82090c71fbe012c8db80d10aee0d8c313895885f31b7432b836b13ce19ac9af42ef80c6152c7888c5d1fbe238c97f84a9059509b60318f110ec6095205dc0a700c6370c788801f0176027c5d1813f257e212c4238849105a4104863828d0d1a46dc4a083c881770bbc05d40f184aa3c4205dcdc3003e38a45ba91d511be21247ef80631e2204e437981590a9609b42f4863501764de40c5877901e230d2177c1852a4a0bba17ac00704a60bd40538f13014e0be471484d30bd24bfc46f90c520ba027ca7484f928b618f43748f1085f3438404f84d3014e1d8c0a68f0f0a8a0be42468aa11e223aec345802109610be631a8e3d02822e7217ac0a71e26134c177c5e9014e370c00f8c4d0ace4bfc82688df23aa28ac4148285051a3aec3618f10859704d42a5828b0785094e0038252856b1934198429b898a2aac9a182b884a7098412940bb9daa02ea135c329019e11cc281850b06d6446c96c830284a71274534865f0cb24d5426f80390612055412984c5214e3ea49af873b25b20ad42ae84bf18de1dcc00e80bd017e01d415c83f704d655c450d426b86120664a36845104d5094e14d8155093a028404c825322190b1e22b908107f10a6e0aa905d093a4d54534865f0cb2137ca5883090132062c28d8517013a09ae8598158813b1804225809d0f920dac2158eb925b104ee0a0813b075d094e2b382528473496426f803929620b741a0823904d503c622b860102b6207c3e0842301e20cd2135c49b114e08da12ac6f300d1094e2f88fd084131bb403440bb9e521bcc0494099a166024a003c309000e026405d80a70122437415489372d6e2dac6b0905d013e2e8c61c86e90de6358c8f18d648177029c1848cf30176018c16b8d61054a027c5d1813f041235341298d090a960954a4e828d27d24d8442484f91fbe5a9ca618d650ef211543e28fb11382206c25b86690905095610482531a12018c6b08a97261d094e6a68253274e5272129c0631ac2353414693e9109620b4421813f05ae1bcc6b282531a5e09642fa425380c63584346828d02162da45b2802303ca41c48fd8385080e53046af85451532169c3c1846e8413018c6b081052362129c63340bb99e60c24a528d6301763424104809f002235840fa82531a99082618481a904aa2dac3478209055604e42a58d2f00460a14033884310a6056c4ae42559a9a07d609c854b062902ee6b180bb03ea027c0088d6104a75b243768d6483eb2dac04b818108a61ac4055818328d502ee6b181a919e635340a18d63294a07d404f80bb0a9e34ba0fac09703020a24032884b105a020c5cc8d2e83531ba46b04123814e358a073c0a719e502662528261000e026418480e70416137ca588567024633f46898d272056152c2f881f5028e06a46bf828d27d24d8442484f91fbe530c8d787791b06115424e8a690902204433491a48353051c0d486c305560f1ca388d390ef2272a0fac1551af635fc32982531a71048e073820b09be52c42b381f50bd20be4091902b04d6152c12a426b875e00446884255a962137c17c81470dd21bb46c0849d0ca60b2c22a8a6926aa34dc075865f0cb20a141639081094107d6073820b02aa048c3748d791a22349436580230ca615f2091ccfb002233aa073c20b024617a42b38e3b09be52c40738cfd1a26355c2a581051afe2f9427c94b926c1039e269815501ce004418940e79a22152c07341238416048c6898d571a4e09ac6bd412382aa1ba426994a701cd0266184800703ea09541058d270ace33f44848039015641640f180992c16) (q (ReplayFast.packedGroup 6 0xb0c0518bb9055e05bc8198e32813b1f74034409b85862ee40cc824e809f127c01984db20fe3ea49af866d00ba030499b823520bd001e02786f7000d013e04e804f03f2029c031804f013a09b46b1404f81364884003809d0172034404d80a71dba1bc47bb82431942013c16f9097176a027c38d85f704f61be41138f7907fe17f4461867305722a6a068c0d12442026a068c0b9000e029c04e8de51dba090c04d89a1063d026e00380a7013a02e47b5826d01a2029c7bb80ff0c661914a2d84f9098a029c650804f20ba315c4f3809f01363c0c0a08c311ee103fe0538edd04863ddc16f8b97013e2e8c13d822709ca008426280a71942013c78180f7009620e43b190c510e239248c981350c422d82068c007014e027405c8de504da3dac0538a8323aa237c42490c7108e41047bb80ff045e027c09f915705d20342117c0a71daa3dc42f486f9030a056c7bc8e4908ae18040bf8139067a19bc53740ff809203fa05cd1a7013a013c117826d0172442c32582b300c6029c65484cb24f102e600380a7013a018c1368f6d045e3b7c12180630c7a516c27c905d013e02e407b84e72866012a05cc5e900c6029c04f80f700960e3c246876320de02e4725426f811e4a92117c22f00c6001c053809d04da3db46f38063014e32a488584f90bd22a0c86786c320de050c79e42458c6e0daa117c063000e029c04e822f09ce09b47b98f6d1dbe379c2eb8244845f018c00380a7013a09b47b68de700c6029c76f8945108e410412185e922ae45fc15b88bb013d02760aa8007044e027426290ff013a055401c800711a2131401c84df2962013c16f849d1f5229a49aa935f028e18c4408865f18de146c2ae92d9003a12fc05e80bf0ee6417c15c83f72ae2286c117922c8127024c3ee86050d2a4b243ca409d82aa001c113803911a2001c16f826f013a0282137c2df093a567a04ec155000e0b7c0c58f4d24b2137ca58849d14d24d5428b86590cbe013c04e86f9267909b63788006848b007c4e2422f809e1be43788f99210211443ab87c90b6e206a113c2df0df200ea105c471062106a615581730f3a25c4a70411f82ce047c51d413b87120a2cb214123812e51ba078c54d25e1039e34682ca81c700e426f894711e203a44ba80e2817304d409d8e8a804f139416b803908f6286a003c0270172029c69f80070d8e0faa003c0270172029c69f8b5f000e350c18480e705fa351a073c0272ac602e601383090172131407380f104c2029c6268c0b04c2029c0318f11189a1c6c12a8309176a2fbca2d866b118643e2073c0b9004e039c05382d11e26029c62686e904de3c42083d375045d02e601380f10172041c13084e509820c240538c4d1781041e05c8063004e09840538f1104aa02e4031802701e2098409180a71e223aec962884b105a0a7c260800706124b1c34490710de60b0c0ac957b020d048e1308100817303c401380b905a2029c8d38f108173029cab280b91e9a1274534959f0cbe028416e8423216d03c60038027014e3c3413080e7804e001c79286e91e46029c0aa8f0c81731a8412a402982c650fa013c027000e0c2401480f101720da40538b6b04de06a46b140b9800e009c01480f10612048c03180a71ac20a9404f80e7014e0b5c05c8d2f053e029c833831f041619aca4e86f31f623592105c0a7063e191446c8d2e8247001c013802901e2082c091809f01ae0044113420b800e009c014820b01e2029c113d1a71ac1082e07883090dd22e0c18f86310c821bcc4228d830c063ff20fcc0a71ac103c60538d5c817702ecb45403d861200f2014c309004e001c1688028810749cc2c080f0805300f401481551ae500a63748d74804f001c013808300520c240fc8063014e0da47b541f9a5621314945809f014e069c79b88a90122294ca2f802510d64f7c0b78ed9025e391401090fb2375020e0138007005202440418feb2d6e3dac82e886c810702447f5820a80531294013c08305ae009c0538063000e0c241528029013e07e47b58227027a04c404d83db1c91089e2fb801f048907e616b80a7020e07e411384d105c63da2113c2e3003e3cc479341f9813e029c00f826d0bee07e425384d11c8e04c42aa8a2b02de211c7d590411c8107e604f85f7014e007c9a388df209a475414f8a2b02621b32083c09f003e041c0c9855f1f56005c0128127236e04bc9174107844e12a404f80a704da130478181f90aa6130478184e5014e018c7d59093002e10245f7962908fa120c84a866b1022212c36e84f720c216dc083426d813e029c00f878d0bee09162768a2a844f027c00f8227032609b47d54227848a1304781809f014e007c17781f982de089c097813117b6141c18f81f905eb02b440842ef8aa613940538063212610241774245813e029c3c68584844f03dc2fb83868053098404140278106001c113826106120a9404f80a7174e10246d9802101ee018c0538de5174a2e8436382f51bc61344746904911be238401480271fae4104122804a85eb029c0318de505ae419c18f866b1f621402113c0a704c237820e1c6490f4102ee7df96bc8107001c18480bb0106089c0e191a7013e488417a80a7003e3ddc76f85f701ee4b1414f884b108e2124826882d2082431c26684e72a2246dc012808b02de064c0da81311c950bd6053801f09a6) (ReplayFast.packedGroup 6 0x18d60d189df0c6a28c231cc58910cd18d607781b1035518b601180668c4f1474b4196328b1343143c38589121918964d289ad149e26c2311c0cd175a501a0d5c9f1151a06ac51a461d8c0e25ec30ac5e10bda0f3a2fbc4e9076e0854018893d06e517c62838169267258cc19988c483ef4b640fb45e981ce0dca2f2c4b70d3a1a6c31141cf907221c4b3e40a38146073a1eed01b00c9049e093812d17f60f722f1c13f085e0a549f4884b109241cc863894a8bbf04d409f84868bbb03dc2f68d4a8bb717e42f683d0849b0934a6b8357068a04222ebc44501ce0cd22e0d377206916ee6aa82b68077409401d45b99aaa111a119d1fd0465096e236825a87830f0452145b189aa42aa2d7c137138d00ee16f803a834b16640d245ab897a26522bec70b0af90d26246905286830d041a445058a0a31f22c9c4e31901161673880308b074b643d4457d8e061c243828c5e8af717ac1df456f8dd606822b6c6470a1650d22b5c82114b6208a2b4c54907d9159e19881850731155619b81850785153e3c3856500850eae150806684e728044fa83ab13e5020e13980828a931bac1f2453f848608d229ec6eb08590166375844a800f001c02c43d3800e0f4a07ac00701e9103e003840e8a77001ca44452d800e4602293c007239d149600391888a37001c607430b800e0c2a28ac0071a79144e00386148a03001c32a44ff800e591a27ac007298913c60038b6e89db001c66044e9800e3e22270c00716e513760038be289b7001c66144d3800e32ca018c007006113460038baa899f001c6f844c9800e37ba25dc007192912c60038c92895f001c75044ab800e3322254c0071989129e0038cbc8943001c6484497800e300a24ac007180d124e0038cf48913001c6d14487800e363a23dc0071be511c60038cca88df001c663446b800e32ea22dc0071811113e00386fc8897001c6b54447800e3b9a222c0071ec511060038f828863001c7c5442d800e3a7a215c0071e3510060038f1c87db001c78b43eb800e31421f3c0071bd50f960038f7c87af001c65743d1800e3e021e7c0071ef50f260038dec878f001c7c343c5800e3a721e1c0071ad10ede0038f84875b001c6b643a9800e3dfa1d3c0071f190e660038f18872f001c73a4387800e3a8a1c1c0071d350dd60038e5086e7001c7294369800e387a1b1c00717bd0d860038e4e867b001c726433b800e395219bc0071a150cd60038e428663001c715432b800e3d9218ec0071ec10c6e0038d5a8633001c76b4315800e377a189c0071ebd0bf60038f0a85f3001c64b42f7800e3d9a177c0071acd0ba60038d6e85bb001c68f42cb800e3502162c00716e10ade0038ee484f7001c75e426d800e3baa12ac0071a6108d60038e64845f001c7714227800e36d210ac0071dd108260038c2883f3001c61541a1800e3712080c007175d03463c08440814f136c24b83cf0929027e31a83e502b1013e161894c809b13245534007809e018c0268227000e07e40538101009e018c9678f10809b013c02692cf000d013606888491fbe0684003804f00c6029c080802d19422bfc1048ba3013e159c02684a31326491412f84f900ba53a4a2c81191c910346027806303f20854053800715fe027c10480d127d106860278063020207e410a80a7000e00b457f809f0412138478890470df23de43e28edd128a2124863884b105a04fc5d184a303ca32c482b8621271a120425b84f90dc24d8416181a0842b029c0278101000e07e457f804d00c64b3c6f28ca1040908260278007259e029c080800715fe01340278063194233647b5403389ba41fc019849f05ee2642080c007009e4b3c37b8007094607e457f809f041217c42b38101014e00b4626804d009e018c12a86f3132605643e2828d27d2212c4218849105a3edc7ef8215248a097c27c805d29d2516408c8e28842b3aeca8082c31f560abc36e816f1c5231bc5b693088413013c0fc80a7189a001c57f804d19b23c32080c6f702010466272819310164352080c00703f22bfc026804f00c604040538c4d040904060fc810081ff4c5448f80da81370464433404f800e45940274099813a182a027c007226e029c04d804f000e025404c409b814e013c0038095013503461468b0f1e21026e37886e901363c4205cc1a90c09026e89b800681333c4c37b8f76809f001c89b80ff03f2013c04c809b044e3cba04dc04f03f20822027c1f901fe026411a8487046a03fc0fc8099139a03fc04c81f9009a08d4117804f000e3cbc2f8849f0066136c24a850d161e1be44238f9911aa034426d907f0cbe3cbc58788491fbe127c01984950a360854834824f086248b48478e5d143653a4a61957109f21de41b0881a809f03fc04c81f9000e01340278235045e17c4003849f0066136c24a851b0a1a085404d864504be0b1405c827927d2211c46a80d08137136c003890527d21bc44258ec3105a026c90a422f845e08d6003849f0066136c24a851701fe013410a84c30ea23a12117c0ff000e013c0fc80992a2507e604a800681ff421c00340b9893e5a6424040998d42001c04a8ac501321ba40038095158a1bdc6e68f251cfa0a340038095158a37342fb91cd0a1a127c534803327d2212c423882d11aa02e4068c49f04be191492282c50d0e13e429e40b9812a3b146379501003a))) (q (ReplayFast.packedGroup 6 0x8d488584f90b82159c45c8a65078901ce12180d502aa22ba005c08f001601cc85283e680e70fb40398107820e0f92039caff05de0fb426983a90d8608bc12181550be60c4a005c08f00e6002c10f905d0341087e10f905d099d0d1e2a5846d09ae23aa163d05d062a1acc1e4421f8dd6087a122c8372195087e85284c8801701cc0478aff0016076e16580b580b20eb2005caff02b602d419781db080213a451c884720821bd410f832b00161aa4034421f803e00ac06a8043047a03bc2fd400b880213a451c884b105a1a3414c805f007200ec7a682c3001609c20edc0b50c1e087c0af83eb03b60604a6b8a4101560c441c881030972199a0edc21f08562bfc0ad828d0d16007c02f83310a9604e4033884b1086211c34a882d1e9641043ee845705fa01a47a686010586076c13880ef225d087e05a860f043e0d1c0c094d7274e290405583110722040c25c86670d7a11aa10fc01f048a152c5ba821f219e1bac18b8444848b1bac1ba421f807202d400f8b75109620b413f8fcf0017002c0f1801d003e2dd442390410c8a1274240919d116502d602f8aff016a112c12a82cb075a13c414c821f03024e9c5208311072219a42a184d9057623ac164846d12c608e418d421f925a445205ac0b5042a100412184e91472211c82080d50656212c416805f15fe00eca888f4c816b007c0ad805f016a09ec215829f212a212c41682bb2a0259fc1c286c50662152c09c895d0da2108205ac05f120a4254425882d016a4e9c35e85ba816b017c482909510923f7c425882d219e02d46aa83690632152c18b40b580be241415d815b15fe00e4a588949093a29a49aa8c6f0cbe19640758491003a092c0a38f4d29ea0fcc16383f9017e02dc2de87790a6a1baca61837480e7023c05a821f00e60404361421f80e62bfc24981a1044e133c0c1cd5511024104865802b02aa0c5205ac08f016a2bfc1d684010306085423786c28307251442382430d8102d604780b503060fac361418396a21b0c3778470816b023c05a867b02be01cc57f821f06624e9c52080ab073212e42a181830d1e096c17e82391019087e13d80230a9604e41428067219e0c5c0aa82fc816b023c57f80b51226095205ac0b504fe4254425882d1aaa1af41b493a7056d02d600f854b16ea212c867882d02aa355418b8318811f02d410f808f07ca0fb4083c6eb0751023e0188245079a100426784e921c2023c1b98107009212621e6c24520ba15bc264424580622bfc12283ad080213a451c88491fbe1e1c254846f02860f341b98a410a86435c90843cd9472210c7db884b105a050c09d42458062050c122867b0856007c146806710861b9c034818510fe0cc2122caff00b209fc0188143003e4254421884710923f1c8208fdf0dd60914024844500563cfca4a942d0086110429781850ae6152c1ba424580621bac02f8aff09be159c3658374843f087c82e84c90ade133a10fc03115fe017c50a821f075a10041d4821509d228e40a182431086211c82080d5065600ec0c28f4d17ce0dca10fc569043e09ec21586e700d2061405d8330843f050c3759115088d02d6018821f111a02d41f3888d0342040457f849309a2133c261910b0592055418a8637090e456c1e6888108f623248c88245276918de0c081850622193c1e440b595fe02d41d483ed05de00c414a888d09860b2487f83130c6e0f4c0c0818506220f3c327c385285a592c45c463797ba210c7e391df285a0cf40c283ce8aab002c82140b580622bfc0a180b5075a100400f8295212a212c421882d221613e42e083b70986138c3a8846f0952442c7e38fb715fe0eb4446818506d60dcc31b838923be590c32782c327163d3419540b58062050c57f80b505960a54366831b08da135c88584f90d1e086c34885548d9b2bfc165888d0062137c2b383370d972f3c406456785924ccc0018e70816b00c40a186cb221613e405a82fd0512086c43b8566816b442c261803102860a5484a884b10862124867882d1f8e3f7c8ad88b9001a0e149da83170d8a193c185853b09ba18dc27180b4848b193c12246cb803e050c4468aff09be52c44a484c30c96442c2b684f90a0647448d185430d960a2403388491fbe40d41cc8f4d030a0b0c73883308d97050c14a8bfd2129087e0188aff043e0eb420083a9042a1b2c8cb84ce8d97090c7f488470d83410406a81550655087e10f919709a20404261856d0c7a50d428191d11791149e31e9435215e090210fc03115fe087c0aa852707da0bbc18982430be7355482a80d48a4f0a247f4884b017620b46aa967f0be60cc210fcaff045e09ec12a82c90d7a007c73882b7030a0da2006c335148202ac0c281450a86149c554800c818b279c062821e8d7f128c92246bd84fe007c26c8545238a45ec0099112861f0a342d3830e8d6f04fc60c46b5888a195417e44398f5e119c0ac843923551ab60188c1f052e09ea09dc13b09310346215842d006210bc1f280d108611aae01887af08ce1a6484c45fb8c8a17ea129c78f04a51aa60c283728d4b0ac4b2c439faaba0e7c25f46a3a31e43b234cc77f0f0e0f4234ac3310d020562349c6f508f51a0e38495e08d0304e43be85eb20c519ee57f82ca8cd32bfc1e146558dea01a2324d501045d191e0ad92e28c871bd4174459d8b3a2d2a31dc559097d) (q (ReplayFast.packedGroup 6 0xee1448283044d002e005803b00b201fc1f683a90a9202341c183a9091a132c119803127be0f3ca6f833c80ff0fb41778059075215241f683830752123401880f502aa0c4c03f8763029a0f3c5199149045d01fe31e82c9091a00c4265838309a60f5c19e852529be477c1e788ad09c61d445de89e70ef21a5c120405987da041c89b83ed075215241f382ef003e0e0c26983a900b220e48ea8fd700e600c43618d55045d01ce14a939080b302040aa83128077002c01d839700e610ac200807f011e0cc49d3814f0c0e0e6402c8e1515420b2c13d914906060bf202cd3a70732053c1cb85ed0d160fac0af81a100b204fc4e9896104f6506414f80232211023e1cb8401026a152c0478e1502ca0b2c55080f704f6008405a82fd00721274534935f18de4cdc4f440b581020e3c18b408f872e17b40d08059005a152c09a83eb02be1004146936100ca13e4421884911a63d2c7ef82fd2986137c24f91cd20fe50743bc84810a1a12d425b866d2b8601741cc80fd028e093c40883930f9e1dda02cc1a10596007c05a403b801601cc03f8059011e385406284cf030600ec1b94183827e13a414c806510923f7c42585ed29d213e40c186bf0429060e01194f10c422b52062c07300b201fc04780c500774e9c01d40c59c2a0e8c37585df0bda13b425384c906ea09fc3778b0f0a960b24425884310924d8441682191fbe13ec27e8fcf071a530c0f48942811f01cc10f405980e601fc10f808f02ca2a8402c87630075016602c813506ea1bac1b94059a0be09e42f68059075a13a410a837301ee1a340f280210486152c062832b08da00ac0408a2310722b4c0888014818b127401c935f1f5229a4637866d266e278202cc059018a1bac2238375068e1112062c0f70bda1bac22382430189023e03f8073043e17b40508183274e053c3038a8f131a04fc26484cf09260f2434580f705921acc04789b5062a4d3c11c4183814201cc10f85df040617b40c183ad09d203dc00f92c105320f74423816f2082251c040832a830701642f680f7003e4b0442388492082431c04081b502de251c375844481ab137c195407380e60fac03f848d03421b0c13d8023226e02d61cb81a1027e17b416580a101ee4b0442388492082431c04080d4811f028430e4073a26e01fc2468073099e040424986c30306089a039c07f00e61234050856d0bda04fc95784f90a0602d413f808f041a4d8423784a9076e150c8e88410816b0ac43618357068a138408480f704fe25ba047c27f27d221247ef884b105a04fc2b684f90a0608349b094e90b76150c18584e3274e468c26e91d080e701fc89b848d0912116c13f82dd212a211c82086c300e608d203fc08f0566068405a83970bda01fc5bc82ea80ff1314018842b0f0e0e5c0a080e706625a543b1814d00fe181c0fb8a7a85d70b2c200842b0d1600c40a085ed04f61ab4010858908ba20e424e808105f90ace05a808f04062de4018808f016a087c2f6820302820bac15986eb0896111413e93d910ce21a47eb90411fcd0bae7a385ed00620ae482f814d05d60e6e2f484e885d717b4175886727b20162175c27d02823f5c2c485b885670eb42748297048b18e49ec42038992043e37584ce816b023c05a81a109960e5c2008031021e02341198fed27be0e6413d89bf0661043e05a808f0342132c1f5815f08020b2c0aa82fd0406043c13d4203872e00c4010802b236e452441c83991fae1d8cb5e8330821f0acc93d40c59446012c0b7883914363f5cb4040b5a26e00c405a842f028217b404780c508de12a41d684cf27b203dc43490410ada055431e832b286a00ac27c850321964fe48e8810f0429031601880b5028217b404780c50996080c27884e10c7a50d41228255056649e2122c4e10ada13c431e94350a0647446aa88831fbe149a101c0f700624f64434904110ce43142f6820314660acc27542038ada050431e94350096140c121820903f2474429340c5806205042f684d1092604049ec856d10ce431431e8527188650d205ac08f091212bc01880c505ba00c405a812f146608d413e8021048607941648d5511023f94439888f03f60ee417540c5899612bc046823327be0f141d784d90afd02d62658c0508b600c416e8155115e00ac05a83c509c61d8c3a883af0c7a50d42818245040609e4062424580620e1c3068467081e42f48d940c5980a116c31e89e70d2e23cc1648389046a086412240b5915e00ac2658c0508b61514a16859b119e0e1c1c790cb046a192c8858a3305661bfc062408f806213d40478031016a10041cb842b051a17b403289cf1086211c42486211f8e41047ef878509f2120424e84a305fa0b2c00f839a816b09fc01880651092431c10f85ed27b24eb40b780b5005a17b401d8bb90586128c2f1421f8a7a12ba047c03109ea023c10f91370595087e89b821f006213d414a8065109620b4421808f075a0c6c23685671172495419b83852d660f0a10fc03109ea0a540328849218e023c26f94b1043e240422b83cd1222254222bc039052a019442490c70bda24e40b78a1b0586127c2f143cd895e159c1d7421f80be0b7405085ed128e05bc49c408f80be00fc00f80a100c2211c4249041218e023c1cb85ed010203dc06acbf705f9023e00f80611092431c4239041109620b49ec84af00e6) (ReplayFast.packedGroup 6 0xba42f580630896138c08382cb1e6a0b743068115066e064c3934115827e0a343be94c301ce23dc01890cf00ce008c3298254820f018c321844a81fb216c42c882d109222fc97040f580c6000206ac25d064d027e04f8438818b1c542ae80bb0b9a171a05dc55d0425029606480cf0152576a027c28d0855002e8d480308003002c00083a9009e0294189905d01ad0296252804f89a60ea416f8309009e0c4c06b8c6b014a06043588bcd028a114c10581d6814b0cf41898c6b01ae025417783e7003e134c16f8309014a0f94345807f079e138c091818b254a49841a082c305a6005c3338a2f0c8e1612052c31318d6035c26982df06124abc34792470ada134c16f83090a064744261833d06260f9c04a82ef00620f4c1448389014a0f3c271812303164a94930875106820b4c00b8667145e1164120928f0c0242f2052c54d022a50b203fc54d04b5013e1d4804f0ebe01fa027c3a9009e01fe1c1801102aa0f92027c33d07ce0ea416f8309012e508403f894725960f3c01883d302de0b0c2a683890d1e0a2497c811c8003002c027800080db13a406b8444809f1294b5b80912d2a0244036803120ba004c2f685d701ae0e6a000c00b0002029405a804f0026016400f92c1108e4104040832b0022111205ac48909920044267404f8016137c01c80a5009e17b409f80b92582177407b884b109210a441690c7036a05bc4158a1b05e60b0c05a80bb09d20a34a9490588177416434781e304e209dc1448385289a00c205ac0b9258221247ef884b105a02d401880c509d20dcca61868d2a021de405d8214818b00441ba94c30d1e1de405d96b1088d02ee9d58651141d02d605c801f027e02ec00880b506e502ee73883748173025422580110759013e26f8039014a000404a84af085a1a2c05c905903c602ec09784f5228e00c430383c5049a17542a284d90a3631bc027849b031e541205dc03920b2078c6eb809505ba007c30383c50baa151426c8bd10062053c4b084208173025416e842d003e1adc1d7854b0176212c421884920c220b47ef8f1f070e02e40a380c50062115407a8a1b01aa146c16185d326f2540410c8779046a0e1450740f59f6e152c216868b02de2a2408d800f0a361b4493140d588aa52c426f803905be0c244158a1b05e6094c16182b52a0208d2062c68b0f0e0a842bc86af09f218847f840b9885a02ec42183af0a961adc3458607078a175426c84ef017102ee04a82dd003e18a205cc09505ba007c216882b0a36259421040b587563f843a240a5800205540478059002604fc00f92c1108e410404082f910923f7c2f682df061215b495784f90a0617042b991d10aa20032027c82b14362594027408f899e035c18a4059812a0eb406b831a802712bc06b88ae801b0f141db80a5063900162f6914e8003025c16f8309012a003402c845300021d7c0c0818506220e44358946b08de136c270846b08760be2000c00d00b2114c04b82df0612025403f80010992133c08084930d160524163400182b6114c04b819d05be0c2404a800109c6048c0c5926104220d0488f82d30c020d64238846f0dce136a000c4e700020eb427483b70ea60caa000c53b0026112c49683c306361a2c14685d50a2211b46ec83170842231c47d8887000a000424586d30b51004e047868b002604e419a86b306c1004e047868b003e14ec05a86b300260cd205ac31d08da1082009c08f0d16007c16f85d50d66128425d828d084210d42ba801312be25844ae884b108613f430282a31fb620b454e8a890fba0c64138871102ee0b840fd408f888250ac222407f812e2df4259894680b32f340188097012a0f4c02c84e30246062ca10926106820b0c169807f0992133c243831509ae126203fc03100fe007c22583ad066e0a3410d831a80ff023c16f83091ce20dd426e8359145e1b9c22c81df0c020cea02cc03100b2132426784870792136424c40598062025c04a8059075a0cdc1e184d903e9016600f805909ce02d403f84e909320dca05ac44109320d8203fc68f03ea1acc19a40598a764b2c161807f00b2023e738837280ff39c41b0405989b217540fa8bd106e9003604b84c30ada0034229815b011e016403f408f801a0b7c1848101248d01fe155815b08a6025c04a808f035205cc03f906d0c0a0ba41d6892d25d60f0a047c15b08a6025c16f830909c6048c0c5942124c21d441a0911f05860b4ca0083590d4a11bc64282f903f2150c23684d7288501fe155815b08a6025c16f8309035205cc83686052c7e4bb45be87592d0601fc09c8373066a50ac1b0407f8fd629d41e3851105ed00365e680310ada130c04b82df06120f4c0068101090e0e2403f83c909c6048c0c592a524c21d441a0839f05a6005c11b8a2f08b2077c300847b0f5a1f543c08b170fde2c4203fc4870712152c267868f012a124c08084c305be0c240aa8315285a233c42e8701007500360188095001a0eb42708337017607d412a84cd054e41aa006c3d30062025c00f800d0246508416182891ce2019c1b9884b0d1e20b4a5e8b9906d1003600f83d300620a2403388431f8e00341b983b7222250b406a400d80620a2403390cf108614ec18b800d06c20c7426f9110801b1a3c018828900ce21247ef884b105a13645d481f500260034a76827080b306040c280b903b9)))) (q (q (ReplayFast.packedGroup 6 0x5acc36d816d18de295c05f801c818b018c0f9809507460b040a287c5005a53940ce8051018a05b41e0918b2395031601690592d660abc898871324e1016601694e509ca02541d1913f08c243a440a836f06ee017479c8473205e07641a5873f02d9015e000802d29ca067403184e5012a01441d1805908ce118487487c506de0ddc20b805d00ae3ce42928473011a031415e816d1ffe46b41a54059833a000403194cf012a01440f983a3023e1ebc39b8fff0f7e14e43868417040a14940a282c102da0584523805914ad047e031809500a207cc1d1813301fe0e8c0ce852503e60514160816d023d04ce84196b2823f0f045238a4d00b3030c0d889e28047459402c844b03ca008c249813d23f60e14912852c8047016401183a303e65542011c05908960a740f2868d05c60cdc296813304ea20b442580232562124a011c023086901661718063075a131c27084f1066e04cc02c82cb051e537c6aa83c3105a138c2a9884b097e047c316849280b3018c0ce805909be0cdc26383a30a5a0e7c141814909260ab404889a28293018c1d696bd105a212c14181330c59051e09e814107cd0516142828f0341050e228918a8237137c15384c70ea2070a028c6bf00a1037e0d082810991016e3e2809c80a3037c028811b299e000427284a308fa12dc370807d165e016a09dc13b13f62b9c29b8ade827704ec4fc853115c504ee295852913fd037e25180de81ff023414d40df82360004031874b299e025464f82bb120a037c08d809515fe181c0008063013a41b456d40df80a2046c000874b299e11f425a84810b8a1f2c48a40938cda31da028c11b0002014456a405381ca0ef485d4051805a3eac16c891f094600b400e80531f56457455f84e500c6014408d94cf15fe11f402e84b504c21a149258379070203948fc809515fe01a404987dd0241014e0168fab05b213940428abf00a2533c02a847d096e099c597835880a3046ca678aff06a60d5c35f800109ca0144930819700a601544c9848118b247e2028c6bf023600040288aff0066181c09d87bb00a619dc56a40538d7e128c07f405189ca037c029805101fd04ee1a980eb0716147207fc35706a60d3c1a194cf01fe1202029c05301bd0026244831507920024243411b8982083a05dc4e30aa612fc80f85d10bfa1b5405d87d4822b1fb401841058d1a079410040038002018c30a8003067a0f9c1e7822f07ca04c40ba829f258a0f7442180f711a6003c6e980330625000e30a80010a76177c2b988ed11ee3edc46990cf2242000c24383c91ba643ac18a8033001d000e314800300460da490c82b681f70dcc06b8334800b4b0442490c700090336008832a81470f1400883b680cb005c063400f85de003c00080630896019424980fb278a0332005c279052e417c0058aaa80cb0004031844b051a0bbc007800101f6018c22583c30baa151408a816f01460b74303813f07ba01949b0852b1086212446990c71fbe16b40dc85771e2a1ed42148779103e0ba2051c16f0072018c22584e509c213c40c3818903020cdc49680a3259626cc2d182c3020a08ac01841058206056c12580a503c2320c595826b1321028e0b781c7037e0704082903326c229340518030822b018c2258a1b05ae033207dc06308960f0c2ea8545063611b426a926d0b4e23ec42185b102de03ec249828d022a24849f482dc822b018c083c0cd089503ee18d83c30baa1354031844b08da151493688fb0b6205bc52980cd8caa0b2a007c00109c213c41778107019a046c07d8115001e04e616b8fb118fe2704182866d0bc9003e16e85ed0b4649849d383370a96124c49680630896138416284f105960a6497e81c51096210c27c84fb09fa20b409c82c324960d6c10c9265001e079c0f4903302e20c3209cc4e30112021c0b7922d002e0f74194925081f7046c3e284e109e204e4050818b0c02245c98685cb0ab6040c07d935124963d3209cc4e109e204d616b8fb11382186425b869d0bca0dac708411b89261f14031844b09c6138427880310f0e050c150868d02360194425884320c220b47db86af0276188419b85e5030a1b8416b80a08237018c225849300620a843c384e309c213c408a82dd0bda039c08d83370596064c51b411b80620b7c15e842f0c4904562d184e30316180496a8216819b0bbc3b183370a96417416e81350bda131408387c500c6112c27184e109e2039c01881652686315c82f8255019a0f8c08d84f90a16140c2b9911911ea581437040cd85de13c427084e300c6112c08384c51e06417416e8763066e17b40738031034e0b2c62b8255022a059482f854b026a1f14066833307b20ca41f7813928b64d7c33a83b28273138c27c85030ae6446447a84bf105a16d4a8082c3084e0d7a066c4f109c2018c22584c51e06417416e8763066e17b4073803118ae09542a58135019a13e428585030ae6446447a882d02472d34a8040cd82ca1384278945b05ea033208ac4c52686059482f80e70a9604d43e281150aee53a45b0877909f24d7c09186751039048e1f1811b819e576406d8fa6822b29f4140868d0fba23d447b882d22422174a80840d112604543bc881f08520f8c0de832114b1045653d83e905ca299a083c06308960bbc17485eb020e124c82e876305ba0cdc0738031034e1bd4165410785de) (q (ReplayFast.packedGroup 6 0x17fc3c48553003a00d401c818b098242ec8178709005224c42c6401d8316564c00e855312aa130436c401d81be09bc79a92a500c6013cac982d929ca138c0c2805d20f60524076801d03a207540e680cf0b7a03ac15d8125014a00c41e987af04e60ed429b8a4a824b1d3c09d40eb819e013c5a9832f0e9e0af409d401d81da052483d818b01be138c0c2805d04de3cd49528063009e564c16c94e52afe28bc00e8b530396056c01882bd0f5e17642de8124803b55fc03182d909c60aec00e80eb090612d42e4813d11a2039209ec063009e032c2de85d881d741ec23a891f100a051a00ec47d090212d475c891f0b921b5c00e80eb09e605ea076c14920f6062c8f0800f01be09bc79a8063009e564c271850b0a061ea407684b5096e11cc23c8c8506d64e640a782bb027a2b6c56e87f9023d053ead7954f01521b5cac4413da54a07340ea80ed08e6052406f80630a161ea4271818500ba09bc79a804f05760fe41e98a4881db037c031850b0a0613e483d84e3030a4784007826f1e6a013c07685d3027a0dac88c85b30cae1b6a09ec10109ba134c00f857481db140c83d80df031655fc40884e320f6140c285818b2afe446425f80df06d6018c1378f350cae553c15d907b01be062cabf836b0a06142c88c91e1254a195c30f801b2a9e5394ac982d9145e052403187a909c6061402e8f35029e03b492586470062054c33f87330279054e11683710249053e83d80df031655fc1b586570a06142c88c84e30b7d052683d80df0316018cac982d929ca246c30087c5096a156cabf85cb145e4c340a2814706d6052423f817f0cde20620a4c4770c2e184c075817a828f204424141459ffe44a43d8413d827a072c1bd83fb08c504f609283f5006104ce39787a881bf037c952855d0f963b2c0e681d1122e1c5c38687150e0a2314031959305b2539418080a50f5e400433040dfa54a15743e58ecb039a07440c584e30ba23c0c48b87132b2611e423982d904c240bc072834301d6031c5aa81f1040e1a1a027c04f01bd047e17b847b04da45840ac40c587ce0fb48bf822e8183104c1ea81d8817f0ba40018aff070d02f60cc94b481731fdc89f40ab8a7e0e5a017c52100c600ba049c06306920002043c39705960e6491a82fc80bb500420e83a080ab4a443ed84230111012e33585aa807b53a480b90ea806703dc0e7804a80471d243a5910702a611c2004c50509821a6c31d4003807a014401680230062067483d800300ba3854283810107ce00cc19789d30bbe0024a72825f09461914049823e801309840044033800600f40118031033a01740318e1500a2141c1f385ed0a06015404a82270576021c30383c900661d0c18a408783ca018c01e80230062385426480510a0e142c016907b0a06040488c83e7012a068427c93a7090e53a447a882d0dea498c5a6847a80bb00bc028405580a200bc04a80631c2a037a001c03d012a014400185070002018c027c27f009d000e001803d00a2141c02a800080b3195c600405580c600f4028850b0a06141c016907b012a008c01885ed0c2a176c1f684d307ca53949d387c522320cf497e884b105a0164043832f00ba3c0c1b5864d03da11fc02a821c810f139411786e100c654441f2405980c60f9426984e5005a168c04380850586260c3244003807a0144001802f8a0e0002001c03d005a41ec02884f9004600c427285070a06142c00194e5274e016488c802f065e01744c984be80bb0144016847908e6097c02e8093818207aa02cc4d309ba152c9b1402f800600f4016802f03661394016907b00a20dac78184730ed2016416c807d249607c4506405980a200b483d836b0f96142c281911929ca1394372865d0b2500be01e805100c6142c016907b0a064464011803100064e9c283805f0e2600bc00e80bf017a02a40558059245a492c331861f012608ea02cc023006200f4016805f00c60144283850b00064e9c389802f003a02fc05e94e5012a0aec1d08058815702545dc940124960aec02cc3f307f611443d4402f807a0144285802d20f6140c88c80030c2e186c01784a318021d6433e402f805a06ca001c03d00a20674281850709ca017c016907b09f2008c01882610a3a0164001814f015641641ca856325ca00bc05c858b03de0daa05cc3552ce100be0169059015641ec045802f0cce1c3c9384059807a018c04a809d06fd00f6007819d00b20314011803111ca02e426082df09c213c401e811f17de3c0c0b4831f102217c405880ad2451047e18d800f018a008c01888e509260f0c2f0851124a60f6c19b40ff85ae2a7c12c95e3089a110c2c940c58596031417480590dea112a062c059033a003c01180310f3e13040b485072646353c04c405989c213c40078023238600c2011c05909c213c4007802304aa1024011805904aa003c26080c5242e457c05c40c580b2003c011825522be076c02cc0510a0e0162046d4b105f101660118059045e025413d805109f202341138b0f10923f7c00085ed00c61e14223408d811a025407a829a80b300b41d18057812a1842011c023001e015c0008063012a07cc4bf81450002018c04a83a312fe0b040ce86070c2a128c56d40578002018c04a81f301fe00040ce80570c1a1f1403184e5005a025402881f30746051c1608059018a1cdc7ff85390d3a) (ReplayFast.packedGroup 6 0xc403790150fae01ac095406f89ca048430486e1096e01bc060832481b3035c17b40d38eda0b7c18484e50e461f3432e80e080ef004c01b82f7034a0332014c0370242182416f8309012a000436384e500c60b5c50480f1005216f406c8077091e034a03bc0370002018c16b802901b20254304812105be0c2450484e501e216f403b86c7001e03dc0798497092a0e0c1c3842d0efa2be458f84ad044a08a455986711681034e5018a111416034c51340d989ca04cc3b2810a81a7100c1dd87fb023d01de007835b01f20424508835d141500a616f830900020b5c50484e501e2018c01b81210c120254069807706b6042401440d38f2a2e3434192c90eca147c9a787a90e6e1eea03bc00105ae018c36380370242182404a800f05be0f441c383c70862113c2a280f7123a222403b85010f0613f42b888ed11ee3f1c867942d25820bdc9e2847a80ef025416f8a25163a2bdc2e784030b2e2ac201bc2df06121f74067811305c6000430386c709ca018c16b8a0901e200dc08c807701a60494093844920fa1f1c7cf80e105fe0d6c3ab80d91046148c7ff87b1154a1c842808b1d15ee100c112844f059a222448e412780620b5c03186c7012a003c16f822304a23d7432e82bf00761b7417f89fd15d6119407c851315d90496272892281a701dc067811305c60b7c184800105ae282427280f10c0e034c01c8a1b0cca158c2c584490492036417f410b8d3a1b8206cc4e51246196c3ab867f0eb6208a069c2e300020b5c50482df061207cc03b80cf0226046427280f100c61b1c30387dd0a46248c12c8a9f089241f43e389a901c20d6c3ab88231ffe1ec45528721065a034c2808af681a70894123887910f6222444a82cd0646101c57e4077824a0b8c00084e505ae01dc06782df061228240788a1b0a4611541d18113023200dc03186c70c0e1f7408580d312ce2c6457a80d90816113c48e885f02fa05e428885a10b4a0c54189830f0889034e04a82df080a04f4227891d124a217c46080d3087a049c501413d880a0b7c08f412786b60422092c07708aa0e8c067811305c6046400082d70d8e181c3ee82df151a2a2c201811f889e2474492888911820b3419c8fc880ef01dc3cc878f03220b7c18482e300020b5c50484e501e23e7cafa810707be0fc40598be880ef064422a82df06120b8c00082d7141213940788113019e181c1d9881f0f7e24ec7cf95f500ee17d4171800105ae282416f830909ca03c43ab8755020e02cc08980950212033c08f81fd21ce412a08fc56101661c648ac8c2c823318541c185d5078900de16f830905c6000416b8a0909ca03c44548a53006e06447cf40cd819a01b2089c0970302117c49080010296180c0ee41078e3e446432b8722806f00dc03b95fe81e30d0c1a7818f06bd02be0c780ae81c3162c1af40df811a035c57d846e8173023406b846e811315acae9918c8013033c271855f0326424c5c3801d01721304004805101be0384050889711f2055c04440e1a9c6535437193e481bf064c271801d1372539c04540b98ec6018c067801d032626e42af811909c6424c5c380b901be183439340df85b60074271805b0eae1d54925926101c21464050911909461b6c33893148173007406781931372157c08c826101ca5ae409680eb05b20b6c2719093170e037c20b860d103610545fd846106de02e481780ca81d70f848b440df803a157c08c819309c616dc39340cf8abe064c271801d28e6033c00b8039006a04b400082d7023242ec817871501d603b420f80de81db1b8436e84b7176103aea3980cf006a00e400e855f0002046485d871505ae40bc00b847d096e044c06fc1930abe04b42719093170e1d1c0939130819f0abc16b800081931a3403f40c58c6a068c0d581ad035e27ba05fc29f003e4b147da8555108d003e062800f019e041a007c0cf0896003c06280c90926000c27883c305ba025c05f860308be0a941d6868b09b2037c16182cf05a615ac14680eb07020574a3140eb80060b7404b88ff066e13c42708b7d04620c6c1d2846d01e200c206fc00305ba025c18290670cf20c7a05fc00305ba13c415280bf0dce0eb2062c01d0189033e8d3800e811307640c8841b011103260079097018b000c16e40a5825e451c2ef402980522c741b68a1080530d941b38a24803b305c000905d014a12d464289170986007401a80c50052191488180cf0a6500a605280c5098612d448b80cf0051031625a801d006a00e400b818b25aa242c0c681d1039a40bc0644029814a3cd48f08029001e12d448b801d0072047c26182bb009e32140c28035006e009400b8359145e191c01883d30f5e03143c085eb14a22bbc0e689b0814b02940318f35122e037c26486930341037e8f0801d007200a403180a5190a3cd427184bf122e003c0c28025003e033c2f28645023e037c21583ed0d020cc206fd17f0dea111a067c30911d21bd425540a59e06007400c80a5020213442ad84bd01bd0296014855b097a3c0c00e8019019e029426983d701bd033e2ad84bd030a0d8c26e80de814b018c2ad84bd1e06007400c80a509b623a406f40a5a3c200a4007801f16ea21247ef855b097a3c0c00e80190316029406780eb01be3c7c25540eb9e3e11c206fc811090628b41b540cf8c024a1a052c01d006a00e485d40298f7a))) (q (q (ReplayFast.packedGroup 6 0xcd416f8309008e025c2e18b7d00020dcc373806d067500ee037803b008d01be0148047001a025400785990a8601bc047833516660ebc04883731ffa180c373833a81230b7c284408f80520b440374089826248da041c2d1000101b63018082808f01b400082d1008d01ee0068131012a003c00f854d22a605d42a0406d84c2011e04a800f001a007c16f807b008e0c2426d8445088200ac00e842d00da04c49c391b707ca20e420491d51332111a023c07b0a9a003404a800f05be011c18484db088a50b459988c7085a46547eb809725aa24842d1816f218616bc2e98031145e58fa023c4e900f615342cc8095001e1114a16859b118e233c2188fd7071e0004036860308be025400784450056025c26d82df0612011c949830504f20b0c16982cf01121a3c138818703c6036c0ef4047812e0254007800d003e011a041c15d25d901ee014837480e304dc1c480fd023901be29d83cf0a9a0cf2035c0cd002501562a6803b812a0f2c007400d8076015403d800c809b1e1c346838910ba246447b86af105e15e2006c091005201ac02680912872003403580df01220b7c184802900e201b41ba842d088e139452988a90b460794037803506b2533421f827905521a2401883892762556a038c00d00d60244014808300262aac15480310bee035c038408380d6037c04882df061200a40414071915e0cd449e8318801b01ac06f809105be0c240148071001a020e16b8a531152168c037803506b2389c21283050dba19b43398fa880e30244014804da78a038c026800080d701ac0384077805203ea038c0911fd60002035c09109c60d0406f82df061202f4930835905ae01ac0148139115224ec41893530fca005c95887af0cc2032c2858503020d01ae04885ee80ab00ec16f8309005202540078101090e132402a831500d61224047868d00e210241f3854b0bda096c07383c901fe00c2038c05500d6023c04a800f062a00ec2648029090e0b7c1848227050e0794010848901ee00ac236914901020f2441c883d1fae005486392e1071204440868031036a17b42fc83e707fe11ea023c23d04c609440239065228501ae02a8315012a003c00e83c9285a231c26a8029090e1534236803b24da132202ac03b00aa025c05a82d71436137c03580710cb6423435386dc80e3015404b803b004e02d2035c055012e00ec05a806b004e0f22037c343243501ae02a8097007602d416b8a1b0b3200e403582d7143600a40cd865b05a901ae07481fc80ab137c01d84c902020b7c18493bb128e4b2c1a084cf016a419400e845900020154373847b0ad60e0480240558c061b9c23d403b80c6000402a84b9012a003c017806f062a00a4243803b003a0f242a68071104e11ea02ac02f00de0c542638029090e00ec00e83c90a9a025c0318095001e01c423d845f2c7601543e1806a80e30f24031859b099d01be16f802f00760c245be845900c6007426384df007252a4035963b08f60f2404181a480d71f6c3b6850e80770b7c0178101061200ec23d806b01ea131c45186b880d700bc03180010792122401484870202133c8af8227137e045201dc02f00d601bc0b7806305be00bc04784890052121c0808309012a003c00084c70d7203dc2fc87ed253214540188c89071210cc08d81b70076026a037c06305be00bc04784df02020c2450d882b05a601ac00084c70176145c42887a080d71f741e4860b034900a616f830900520a9400088ff005100de2c0876b028d00a6035806f00e2004c0148037012a003c067860b001a2e2c0d28077166602d2038c03701b20e9a037c3fd019e229c01b860b09be01ac05c802905be0c2404982d3016601c4057851f1f3e030403e80d31572037403795b5060d034e0a8802881831564060812c815f15640c780af018303ac3d940b3914e1564873818f015e1ecc0ab858703b1024e06788a709be01ac05c802905be0c240788a1b0a3e439c0c88f9f18c6197c4db80b3012601c2059cf090051024e38a8709006e1eac037936a80e300dc067860b2b7901be38a87090f56416c4c4406b806e0b5c03580390cb6286c0fe88850db901ae014922500e20b5c01b80290ab2033c035806f1a2a025400795b50c162e34049407185ae139401b80290ab2033c035806f0dc21a7425b86dd1412018c16f83090e5e19c488c87ab0166055c4c4862f20b60bfa037d01502d652fa035c0cf05ae1394014803700e2030403580cf09ca00a401b806f1eae2d5419f95c903b24892060c0cf0052345401b8095001e024e1c383c708f62ccc17b406b819e0b5c50484e5005200dc16f830900d6024c31d869d20321b7432e80c1082644c422680e0818348940144093819e0b5c2728029006e01c625b86e1202a4892037c0370c1501ae01b860b0bcd00a6067800100d600a401b81210c120b7c18484e500c60b5c50480f104ae01bc36e86e10cba12dc049833f089a0dbc03887af006207649a58324812700dc16f83090b160d6422184131fc604a2038c037067e11341b787af006207641d884ff05161322037c2df06120b5c50484e501e2018c01b9019202a106440380d31f3e11341b7803100de0bec1d8803b0c8a0882037c2d714122d742a382be80d700a401b82df0612024c048800109ca0b5c50488a900e2168c07882f104ae005c154939b1062) (ReplayFast.packedGroup 6 0xa4c1218011132e01041be9370801b003c0138003002e00ac18f8621001a488411380210486432c41c8871234e59f4264400da44200b4363801f02ce141c9938a3b005e130418f800f03f201543648631108a21042ca800d0f261a7c35c402d803e059c2839327147600bc260831f090a48840fc821500aa1b2431884e50aae2114072953d0b29007e51d8279063e18840078027000600ac6564017802e00b40078027000600ac18f8621003e090c14890f3017e4114018813107b613741b191c306e9007e0078027003e00b400181f9041200dc41c91d500e628e401891c3088d00de00780272372000a016c01f001e009c001803b005a4b04962807b234e01fa016c00f004e46fc001401fa442005e000800f004e000c00f805f006e4402007c01d15fe003c00b800120ba00b401b804305ce0f3a021c06315fe003c00e804300e21d4c03f404380c642544218fc7285a110437a809d078d00de031804e805b417400b800100c62bfc007801d08da00b41e481ff099100b682e83e6802f4884016909715fe003c01584850086011400b800784ca057400e8627000d005e00781010b3a01da003d067063e19d432086310d42141c260909702ba2bfc42285951ffa463c01b87a5009a02cc3118017003602a409d80b703a6001a022c043005a0c7c0ae801d090a00ec0fc82090dd60854318864109ca189c2ab4043805a010c8d384468087141c9578aff001e00ac00e807f15761102016d05d005a089c01c801d07922bfc31f800e805b2bfc007802b005a03d403f917f088d00b657f800f003a00b401d839d056d00b657f800f258a210c4238fc7208206ec57f800f003a50b4038402780de009c244802d001e00ac021917f0469010e9108027091200b4007801f0056020c037827f08b630141c190951086211c4248fc720823f7c322800100c61794a16842d00860f140049261075e3c7c2b2854f070e1de4018805b1382050c925402d804e0144283800100c610b4244850b180a116c281911900de00b411a8945109620b437a838702460272016c02d094641a402885070706000427c806f04fe116c602825f00ae274c54f83af0d6e467c2a5936129ca0462013c45b180a009c0079125012d009e037802f085a0a040158045063e18849108235015600840134045805e10b41c1802b0d1a131422d8c0500021acc1e28f03008a45d4319836a808b00bc216806f05021a3422d8c05046a02ac0108045107220fc7eb94f10dea41c43108387058617944e04097805e025c0004099862a04fc189400d801a0262055c00d0155021e006808680170034005404f801a013a02dc00d00b5027e006809e8167003435640af801a1ad204ec00d0139029e00690228147003406840a1801a1aaa04dc00d053501a60068068812f00341024095801a45b2049c00d206d0246006834c811f00340ac4089801a26e2041c00d014101fe006842a80f700341f64077801a0faa038c00d073101be006839680d700341984067801a119a030c00d08d1015600682b8809b00341604047801a0bf2020c00d04d100ee006827a807300340d040298a960132013cca5219500962c887970b1d004e1df80130fea1fa44018b268027004c3f887fd1691004e59187e31649004615d800d801a018c8d38000801b00ec008801d00260004006802724420ada006c025001a011c01d8011003a0a34009800100520d8404b8095001e007c03381370062419c18f845328d1009601d8011003a004c00084c108d60b7c184802502c60b4418f85070c4e18c432088450d45009e01d8011003a07940068047051a004c1db868b00520d8404b8095001e007c4258843105a59fc83882c325960c74236802b1e96045c4124025801a004c000805f24420afa009c0910023004c00888af04c200440098083115d0046009808d007600340238095001e007c02f8011004e04c4030884b105a009400080a300d6154c27192cd09821a2401c82c3051a41c487f82148073000401c8095001e03dc0068047003e04c40308849218e017c00882df0612286c0b781b50bf20e9c24e80a6804b003404a804705ae003c00f80270262018442490c7108e4104425882d00be0044009808d00760b7c18480f704c20c7425d84a100aa0c4c2608409258e0c64344829f03ca41c48fd838900620ffc17b85f907ba06f40b78171086e3eac2568025044a010202ac03b063a00340238095001e007c098806110923f7c04682df06125a9c09a82f6804f011c006805f0022004c01d802906c20dcc013833480270b7c1848047001a00a404a800f090a004c26e83af00ee4e1c866833d08120da2009c48500de004c0068047012a003c00f859f008e00340378095001e00ac01d83c500aa0e1c22d82df0612007c4258847109241847ed882d20823f7c0218f1f01de0e0c204831f0be208d47ee8621020a00c2037c095001e003400f808880ab037c16f8309026900ee04a800f00aa00ec064804680ab0154036803b00f622ba02ac04700da01bc02a832b011a000416f8309063e18c432088451ffa180c37382f680ab00ec02a804680df025c01d854d05be0c240068047012a003c0e48921002e05bc346828d00e200c403f808d1366040c323406d84c2020a01dc047001a017c014803b066a01b41d7801104c20dca036c0290076)) (q (ReplayFast.packedGroup 5 0x1774002842f02de00c43228089010a0cbc16d8019006a566a003c06d00120074003831924420032003c06d001200740f98007001b03d4057400780da002404691a7000e1112005d05d001201b402388af000600bc222800b24420c7c18c862104860084019400b80da00240178445098a011c4578003007e002c2588001062600340188c57003e4772006c5ed02820912004c00d002e002401c800f005e009c00880131476488402a401380f6183404f4011801e002400b8039005e0034018807f004e004403d8141013a1d8c035828b005100463ee8017001200e401784c500ee0c2418f850702ce18c401285fd00d1003600b80090072003c01784c500fe009c001802b007e11b4242816518ae01d401d82790042079407b808701021d8c41c883d00d63f5c00a90c725c2044408681b50ba617b42fc807b011e141c9914009801a002400084e5098a00bc0078027000600fc2428023013600440b28075151e007c306802d006e1c1c389869b0cae18c42c1945b0c3e006c00c81ef007a0104061895b269e0fdc02e87630fae004c1369149078d010627280c5018e01f419486e5245a1a9a01ec09307c618ac0634037801e0034004802f098a12140008023004e000c01f801102ca2a3c00f802d0c1a01d404d84e5006e048402092d90d3a0e5417684bf0ede010c27c803d0092024c0488e27008a18ac1bd8b9f0d761f7c121819f045e111c3be8a2680930fdc2de8012807b000c1e8833b007a0f1a022c093014e0f8c81f810900ca022a021d35f0096516a020c037151e279c1b589c326be287c056866b0b5613da01bca8f098a3c0c1b589c3016202b4915402d8c1a0004272834506a21c0c3a4874b09a611c403085830af5007e017809b013a016c0208037166201f45044011804600340048001098a00bc0078027090a00c40248055085e09f482f812f029a007c016809d00b63c0c0a28011006e010634d8058806f1314781802f013613941b589c326be03b42ad80b1231e01e416c8052805b02840514023801a002400084e5098a00bc0078027090a315c8ba8633006207dc281842f00460274303941b0242019c58f8b190d3214442204023890a002401784c518ae0124018857d09ca00340078027000600fc0ca8f030a4a007c38f84db09a613740058028803f0f5c1b1849911d1004604a80228013003400b800f004e000c01f8083020213441f3801101ea191400084c90bca17b434686b3079202949308009090e1bd4073847b006230044e089291f4614cc06a875708a226041f883b28023005c00680f50992043c0078027000600fc04185a3002e089c00680f50992) (ReplayFast.packedGroup 1 0x700da0024023800b062a22bc00180f7000220ec18c4001a44201b4004800b000e22bc001803f0106011c18a84b1011a0004189809909ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44119 : (runProg 6 (evenMask 217) (s44119,get4 s44119 0) p44119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h71 h74 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s44119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3282 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z4964,Z908,Z908⟩,⟨(R u27 Z1554 27),Z6316,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,Z7034,Z2471,Z2471⟩⟩,⟨⟨(R u71 Z343 71),Z3521,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u21 Z1099 21),Z5191,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6516,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R (R u116 Z2696 116) u120 120),Z7435,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u74 Z602 74),Z3756,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1250 u120 120),Z5601,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u74 Z2150 74),Z6764,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2929 57),Z7637,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4752 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1430 91),Z6022,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z6882,Z2367,Z2367⟩,⟨Z3174,(R Z7807 u104 104),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3315 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z935 u66 66),Z5029,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1596 91),Z6356,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z7314,Z2541,Z2541⟩⟩,⟨⟨(R Z405 u104 104),Z3575,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1115,Z5352,Z1115,Z1115⟩,⟨(R u116 Z1854 116),Z6592,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2753,(R Z7466 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z647,Z3829,Z647,Z647⟩,⟨(R Z1330 u10 10),Z5737,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2220 u108 108),Z6787,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,Z7673,Z2946,Z2946⟩⟩,⟨⟨Z780,(R Z4800 u8 8),Z780,Z780⟩,⟨(R Z1499 u85 85),Z6065,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2395,Z6937,Z2395,Z2395⟩,Z3201⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3359,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z995,Z5088,Z995,Z995⟩,⟨Z1631,Z6450,Z1631,Z1631⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7352,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3619,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1147,(R Z5433 u36 36),Z1147,Z1147⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6619 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R Z2803 u120 120),Z7507,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z687,Z3868,Z687,Z687⟩,⟨(R u91 Z1380 91),Z5845,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6821 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7706 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z808,(R Z4841 u8 8),Z808,Z808⟩,⟨Z1516,Z6095,Z1516,Z1516⟩,⟨Z2421,Z6971,Z2421,Z2421⟩,Z3240⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3463,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1032,Z5131,Z1032,Z1032⟩,⟨Z1653,Z6490,Z1653,Z1653⟩,⟨Z2632,Z7400,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z548 91),Z3691,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z5474,Z1206,Z1206⟩,⟨(R u101 Z1998 101),Z6701,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2856 u120 120),Z7538,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z712,Z4163,Z712,Z712⟩,⟨(R u27 Z1398 27),Z5986,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z6853,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R Z7771 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z829,Z4905,Z829,Z829⟩,⟨Z1536,(R Z6263 u104 104),Z1536,Z1536⟩,⟨(R u44 Z2442 44),Z7003,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3293,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,(R Z4981 u36 36),Z913,Z913⟩,⟨(R u27 Z1565 27),(R Z6320 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2485 u104 104),Z7295,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3536,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u21 Z1103 21),Z5221,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1787 u36 36),Z6524,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7441,Z2700,Z2700⟩⟩,⟨⟨(R Z616 u108 108),Z3776,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1254,Z5636,Z1254,Z1254⟩,⟨(R u74 Z2162 74),Z6770,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2933 121),Z7642,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z758 71),(R (R Z4758 u8 8) u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u21 Z1455 21),Z6040,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2374,Z6920,Z2374,Z2374⟩,⟨Z3180,(R Z7815 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z954 27),Z5041,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,(R Z6370 u104 104),Z1606,Z1606⟩,⟨(R (R Z2564 u34 34) u52 52),Z7334,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3594,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1135,Z5387,Z1135,Z1135⟩,⟨(R u37 Z1880 37),Z6596,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2764 56),Z7477,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3835,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u74 Z1345 74),(R Z5761 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2226 44),Z6792,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2954 57),Z7679,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,(R Z4804 u8 8),Z787,Z787⟩,⟨Z1503,(R Z6069 u104 104),Z1503,Z1503⟩,⟨Z2403,Z6943,Z2403,Z2403⟩,Z3205⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3376,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1016,(R Z5092 u36 36),Z1016,Z1016⟩,⟨Z1641,Z6458,Z1641,Z1641⟩,⟨Z2585,Z7367,Z2585,Z2585⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3645,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u21 Z1152 21),Z5447,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1940 101),(R Z6626 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2807 56),Z7513,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z700,Z3876,Z700,Z700⟩,⟨(R u91 Z1384 91),Z5872,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2284 37),Z6827,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7711 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z813,(R Z4853 u8 8),Z813,Z813⟩,⟨Z1520,Z6233,Z1520,Z1520⟩,⟨Z2430,Z6977,Z2430,Z2430⟩,Z3247⟩⟩,⟨⟨⟨Z287,Z3471,Z287,Z287⟩,⟨Z1036,Z5142,Z1036,Z1036⟩,⟨Z1657,Z6498,Z1657,Z1657⟩,⟨(R u116 Z2675 116),Z7406,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3727,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1219 56),Z5488,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6715,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2862 56),(R Z7544 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4563 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1402 27),Z5995,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2333,(R Z6858 u104 104),Z2333,Z2333⟩,⟨(R u121 Z3137 121),Z7782,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4911 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1541,Z6284,Z1541,Z1541⟩,⟨(R u44 Z2446 44),Z7008,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3300,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,Z5005,Z922,Z922⟩,⟨Z1577,Z6338,Z1577,Z1577⟩,⟨(R u57 Z2499 57),Z7301,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u71 Z382 71),Z3550,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1107,Z5295,Z1107,Z1107⟩,⟨Z1811,(R Z6569 u104 104),Z1811,Z1811⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7455,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z630,Z3787,Z630,Z630⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5661,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2175 44),Z6776,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2938 121),Z7657,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4769 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1476,Z6044,Z1476,Z1476⟩,⟨Z2378,Z6926,Z2378,Z2378⟩,⟨Z3193,Z7835,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z5062,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z6382,Z1621,Z1621⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7340,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3602,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1139,Z5400,Z1139,Z1139⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6607 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2784,Z7482,Z2784,Z2784⟩⟩,⟨⟨Z673,Z3843,Z673,Z673⟩,⟨Z1351,Z5793,Z1351,Z1351⟩,⟨(R u44 Z2233 44),(R Z6798 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),Z7686,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z796,(R Z4811 u8 8),Z796,Z796⟩,⟨Z1507,Z6078,Z1507,Z1507⟩,⟨Z2407,Z6948,Z2407,Z2407⟩,Z3209⟩⟩,⟨⟨⟨Z184,Z3403,Z184,Z184⟩,⟨(R u116 Z1022 116),Z5100,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1645,(R Z6464 u104 104),Z1645,Z1645⟩,⟨Z2606,(R Z7374 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨(R u37 Z1960 37),Z6664,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2816 56),Z7519,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R u74 Z704 74),Z3883,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1389 91),Z5966,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),Z6833,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3052,Z7722,Z3052,Z3052⟩⟩,⟨⟨Z821,(R (R Z4861 u8 8) u36 36),Z821,Z821⟩,⟨Z1526,Z6238,Z1526,Z1526⟩,⟨Z2434,Z6983,Z2434,Z2434⟩,Z3257⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3489,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5154 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6502 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2682 116),Z7423,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z570,Z3745,Z570,Z570⟩,⟨Z1232,Z5493,Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z6720,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2869 56),Z7555,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z725,(R Z4738 u8 8),Z725,Z725⟩,⟨(R u91 Z1422 91),(R Z5999 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),Z6869,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3144 121),Z7788,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4930,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1546,Z6296,Z1546,Z1546⟩,⟨Z2450,(R Z7014 u104 104),Z2450,Z2450⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3311 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,(R Z5018 u36 36),Z931,Z931⟩,⟨(R u91 Z1586 91),Z6344,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2525 121),Z7308,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z390,Z3568,Z390,Z390⟩,⟨Z1111,(R Z5317 u36 36),Z1111,Z1111⟩,⟨(R Z1815 u97 97),Z6578,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2734 101),Z7460,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z639 u5 5),Z3817,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5725,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2209,Z6781,Z2209,Z2209⟩,⟨(R u121 Z2942 121),(R Z7662 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4785 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1494 u85 85),Z6054,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,Z6931,Z2382,Z2382⟩,⟨Z3197,Z7852,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z980 91),Z5072,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1626,Z6392,Z1626,Z1626⟩,⟨(R u98 Z2577 98),(R Z7345 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u74 Z489 74),Z3613,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1143 u85 85),Z5417,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),(R Z6611 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2799,Z7501,Z2799,Z2799⟩⟩,⟨⟨Z680,Z3860,Z680,Z680⟩,⟨(R u27 Z1364 27),Z5820,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2242 44),Z6804,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),Z7700,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4827 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1512,Z6090,Z1512,Z1512⟩,⟨Z2415,Z6954,Z2415,Z2415⟩,Z3232⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3446,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u116 Z1028 116),Z5120,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1649,Z6482,Z1649,Z1649⟩,⟨(R u116 Z2623 116),Z7386,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3668,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u71 Z1193 71),Z5463,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1972 37),Z6668,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,Z7533,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z708 74),(R Z3999 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1393 91),Z5974,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z6838,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3101 u108 108),Z7730,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z825,(R Z4887 u8 8),Z825,Z825⟩,⟨Z1531,Z6258,Z1531,Z1531⟩,⟨Z2438,Z6989,Z2438,Z2438⟩,Z3262⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1095,Z5175,Z1095,Z1095⟩,⟨(R u98 Z1755 98),Z6512,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u116 Z2689 116),Z7429,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u44 Z585 44),Z3750,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1239,Z5570,Z1239,Z1239⟩,⟨Z2117,Z6726,Z2117,Z2117⟩,⟨(R u56 Z2879 56),Z7564,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z745 u7 7),(R Z4742 u8 8),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u91 Z1426 91),Z6010,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),Z6875,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,Z7795,Z3158,Z3158⟩⟩,⟨⟨Z901,Z4957,Z901,Z901⟩,⟨Z1550,Z6308,Z1550,Z1550⟩,⟨(R u44 Z2454 44),Z7025,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z4972,Z909,Z909⟩,⟨(R u27 Z1558 27),(R Z6317 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2477,Z7035,Z2477,Z2477⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3522,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u21 Z1100 21),Z5210,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6521,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u116 Z2697 116),(R Z7436 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z603 74),Z3757,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1251 u120 120),Z5602,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z6765,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨(R u121 Z2930 121),Z7638,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z753,(R Z4753 u8 8),Z753,Z753⟩,⟨Z1446,Z6024,Z1446,Z1446⟩,⟨Z2368,Z6883,Z2368,Z2368⟩,⟨Z3175,(R Z7809 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3316 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z5033,Z936,Z936⟩,⟨(R u91 Z1597 91),Z6358,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2559,Z7317,Z2559,Z2559⟩⟩,⟨⟨Z406,Z3577,Z406,Z406⟩,⟨Z1132,Z5366,Z1132,Z1132⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6593,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u56 Z2754 56),(R Z7467 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z648,Z3830,Z648,Z648⟩,⟨(R Z1331 u10 10),Z5750,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2221 u108 108),Z6788,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),Z7675,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z781,(R Z4801 u8 8),Z781,Z781⟩,⟨Z1500,Z6066,Z1500,Z1500⟩,⟨Z2399,(R Z6938 u104 104),Z2399,Z2399⟩,Z3202⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3372,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1001,Z5089,Z1001,Z1001⟩,⟨Z1634,Z6451,Z1634,Z1634⟩,⟨(R u116 Z2582 116),(R Z7362 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3620,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1148,Z5436,Z1148,Z1148⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z6620 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2804,Z7509,Z2804,Z2804⟩⟩,⟨⟨Z691,Z3873,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5850,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6823,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7707 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z809,(R Z4842 u8 8),Z809,Z809⟩,⟨Z1517,Z6096,Z1517,Z1517⟩,⟨Z2424,Z6973,Z2424,Z2424⟩,Z3241⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3465,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1033 116),Z5135,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1654,Z6491,Z1654,Z1654⟩,⟨Z2633,Z7402,Z2633,Z2633⟩⟩,⟨⟨(R u91 Z550 91),Z3692,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1208 56),Z5478,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6702,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2857 u120 120),(R Z7540 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z713,Z4315,Z713,Z713⟩,⟨(R u27 Z1399 27),Z5988,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z6854,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3124 57),(R Z7773 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z830,Z4906,Z830,Z830⟩,⟨Z1537,(R Z6264 u104 104),Z1537,Z1537⟩,⟨Z2443,Z7004,Z2443,Z2443⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3294,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,Z4984,Z916,Z916⟩,⟨(R u27 Z1570 27),Z6326,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7296,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3539,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u21 Z1104 21),Z5228,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1788 u36 36),Z6526,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2703 37),Z7442,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5637,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R Z6771 u104 104),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨(R u121 Z2934 121),(R Z7652 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4760 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u21 Z1461 21),Z6041,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2375,Z6921,Z2375,Z2375⟩,⟨Z3186,(R Z7816 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z964 91),Z5057,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1614,(R Z6372 u104 104),Z1614,Z1614⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7335 u104 104),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3596,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1136,Z5390,Z1136,Z1136⟩,⟨(R u37 Z1882 37),Z6598,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2766 56),Z7478,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3837,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u74 Z1347 74),(R Z5765 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2227 44),Z6794,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),Z7680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z789,(R Z4805 u8 8),Z789,Z789⟩,⟨Z1504,(R Z6070 u104 104),Z1504,Z1504⟩,⟨Z2404,Z6944,Z2404,Z2404⟩,Z3206⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3378,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1018,Z5093,Z1018,Z1018⟩,⟨Z1642,Z6459,Z1642,Z1642⟩,⟨(R u98 Z2586 98),Z7368,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3647,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u21 Z1163 21),Z5452,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1941 101),(R Z6628 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2808 56),(R Z7514 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z701,Z3880,Z701,Z701⟩,⟨(R u91 Z1385 91),Z5919,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),Z6828,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7718,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z817,(R Z4857 u8 8),Z817,Z817⟩,⟨Z1521,Z6234,Z1521,Z1521⟩,⟨Z2431,Z6979,Z2431,Z2431⟩,Z3251⟩⟩,⟨⟨⟨Z293,Z3472,Z293,Z293⟩,⟨(R u21 Z1049 21),Z5146,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1658,Z6499,Z1658,Z1658⟩,⟨(R u116 Z2676 116),Z7408,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3729,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1222 u8 8),Z5489,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2083 57),Z6716,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u56 Z2863 56),(R Z7545 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z717,Z4671,Z717,Z717⟩,⟨(R u27 Z1403 27),Z5996,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2336,(R Z6860 u104 104),Z2336,Z2336⟩,⟨(R u121 Z3138 121),Z7784,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4914,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z6286,Z1542,Z1542⟩,⟨(R u44 Z2447 44),(R Z7010 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z5010,Z924,Z924⟩,⟨(R u91 Z1580 91),Z6340,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7304,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u71 Z384 71),Z3563,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨(R Z1812 u97 97),(R Z6570 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7456,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z631,Z3810,Z631,Z631⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5691,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2177 44),Z6777,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2939 121),Z7658,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4776 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1477,Z6046,Z1477,Z1477⟩,⟨Z2379,Z6927,Z2379,Z2379⟩,⟨Z3194,Z7836,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z973 91),Z5065,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z6384,Z1622,Z1622⟩,⟨(R u116 Z2571 116),Z7341,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3603,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1140,Z5401,Z1140,Z1140⟩,⟨(R u101 Z1889 101),(R Z6608 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2786,Z7486,Z2786,Z2786⟩⟩,⟨⟨Z674,Z3854,Z674,Z674⟩,⟨(R u74 Z1352 74),Z5799,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2235 44),Z6800,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),Z7687,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4812 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1508,Z6080,Z1508,Z1508⟩,⟨Z2411,Z6950,Z2411,Z2411⟩,Z3210⟩⟩,⟨⟨⟨Z185,Z3410,Z185,Z185⟩,⟨(R u116 Z1025 116),Z5101,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1646,Z6470,Z1646,Z1646⟩,⟨Z2613,(R Z7375 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u27 Z518 27),Z3663,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u71 Z1182 71),Z5458,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1961 37),Z6665,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z7520,Z2824,Z2824⟩⟩,⟨⟨Z705,Z3885,Z705,Z705⟩,⟨(R u91 Z1390 91),Z5968,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z6834,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3074 u52 52),Z7724,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z822,(R Z4876 u8 8),Z822,Z822⟩,⟨Z1527,Z6246,Z1527,Z1527⟩,⟨Z2435,(R Z6984 u104 104),Z2435,Z2435⟩,Z3258⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3491,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5163,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u98 Z1749 98),(R Z6503 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 Z2683 116),Z7425,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u44 Z574 44),Z3746,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1233,Z5507,Z1233,Z1233⟩,⟨(R u121 Z2106 121),Z6722,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2873 56),Z7556,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z727,(R Z4739 u8 8),Z727,Z727⟩,⟨(R u91 Z1423 91),(R Z6000 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2351 u38 38),Z6871,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3149 121),Z7789,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z883,Z4954,Z883,Z883⟩,⟨Z1547,Z6302,Z1547,Z1547⟩,⟨Z2451,(R Z7015 u104 104),Z2451,Z2451⟩,(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3312 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z932 u66 66),Z5021,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1590 91),Z6345,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),Z7309,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨Z1112,Z5320,Z1112,Z1112⟩,⟨(R Z1817 u97 97),Z6580,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2738 101),(R Z7462 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z640 u5 5),Z3823,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1307,Z5732,Z1307,Z1307⟩,⟨Z2214,Z6782,Z2214,Z2214⟩,⟨(R u121 Z2943 121),(R Z7664 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z773,(R Z4787 u8 8),Z773,Z773⟩,⟨(R Z1495 u85 85),Z6056,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2383,Z6932,Z2383,Z2383⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3353,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z5073,Z985,Z985⟩,⟨Z1627,Z6394,Z1627,Z1627⟩,⟨(R u116 Z2578 116),Z7347,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3614,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1144 u85 85),Z5429,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),(R Z6612 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u120 120),Z7503,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z681,Z3861,Z681,Z681⟩,⟨(R u27 Z1377 27),Z5822,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6805,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7702,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4831 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1513,Z6092,Z1513,Z1513⟩,⟨Z2416,Z6956,Z2416,Z2416⟩,Z3233⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3447,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1029,Z5125,Z1029,Z1029⟩,⟨Z1650,Z6484,Z1650,Z1650⟩,⟨(R u116 Z2626 116),Z7390,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3670,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u71 Z1194 71),(R Z5466 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1995 101),Z6670,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2853 u120 120),Z7534,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4007 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1394,Z5976,Z1394,Z1394⟩,⟨(R u101 Z2313 101),(R Z6848 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,Z7731,Z3105,Z3105⟩⟩,⟨⟨Z826,(R Z4888 u8 8),Z826,Z826⟩,⟨Z1533,Z6260,Z1533,Z1533⟩,⟨Z2439,Z6990,Z2439,Z2439⟩,Z3263⟩⟩,⟨⟨⟨(R u71 Z333 71),Z3509,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u21 Z1096 21),Z5176,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6513,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u116 Z2693 116),Z7431,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u74 Z592 74),Z3752,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1241,Z5587,Z1241,Z1241⟩,⟨(R u44 Z2118 44),Z6728,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 (R Z2881 u52 52) 56),Z7566,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4744 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1427 91),Z6012,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),Z6876,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3166,(R Z7803 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z904,Z4958,Z904,Z904⟩,⟨Z1551,Z6313,Z1551,Z1551⟩,⟨Z2455,Z7026,Z2455,Z2455⟩,(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3284 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z4979,Z910,Z910⟩,⟨(R u27 Z1559 27),(R Z6318 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7036,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3524,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u21 Z1101 21),Z5211,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1765,Z6522,Z1765,Z1765⟩,⟨(R (R u116 Z2698 116) u120 120),Z7438,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u74 Z605 74),Z3763,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1252 u120 120),Z5606,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u98 Z2160 98),Z6767,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2931 121),Z7640,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z754,(R Z4756 u8 8),Z754,Z754⟩,⟨Z1447,Z6026,Z1447,Z1447⟩,⟨Z2371,Z6917,Z2371,Z2371⟩,⟨Z3176,(R Z7810 u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨(R u27 Z941 27),Z5039,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z6366,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2562 u34 34) u52 52),Z7318,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3579,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1133,Z5382,Z1133,Z1133⟩,⟨(R u37 Z1878 37),Z6594,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 Z2755 56),Z7474,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3832,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1332 u10 10),Z5751,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2222,Z6790,Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7676,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z783,(R Z4802 u8 8),Z783,Z783⟩,⟨Z1501,Z6067,Z1501,Z1501⟩,⟨Z2400,Z6940,Z2400,Z2400⟩,Z3203⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3373,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1003,Z5090,Z1003,Z1003⟩,⟨Z1635,Z6452,Z1635,Z1635⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7364,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3642,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1149 21),Z5441,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6622 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R Z2805 u120 120),Z7510,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 Z698 74),Z3874,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1382 91),Z5851,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z6824,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7709 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z811,(R Z4847 u8 8),Z811,Z811⟩,⟨Z1518,Z6098,Z1518,Z1518⟩,⟨Z2427,(R Z6974 u104 104),Z2427,Z2427⟩,Z3245⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3469,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1034 116),Z5136,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1655,Z6492,Z1655,Z1655⟩,⟨Z2639,(R Z7403 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z554 91),Z3694,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1210 56),Z5481,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6708,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2858,(R Z7541 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z714 74),Z4343,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1400 27),Z5993,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z6855,Z2325,Z2325⟩,⟨(R u121 Z3132 121),(R Z7774 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4909,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1539,Z6274,Z1539,Z1539⟩,⟨Z2444,Z7006,Z2444,Z2444⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3296,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z918,Z4991,Z918,Z918⟩,⟨(R u27 Z1571 27),Z6328,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7298,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u71 Z380 71),Z3540,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u21 Z1105 21),Z5261,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1789 u36 36),Z6530,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7443,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z624,Z3784,Z624,Z624⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5656,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6773,Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z7654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z760,(R Z4761 u8 8),Z760,Z760⟩,⟨(R u21 Z1467 21),Z6042,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2376,Z6923,Z2376,Z2376⟩,⟨Z3187,(R Z7817 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3326,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z967 91),Z5058,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z6378,Z1618,Z1618⟩,⟨(R (R Z2567 u34 34) u52 52),Z7337,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3598,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1137,Z5394,Z1137,Z1137⟩,⟨(R u37 Z1883 37),(R Z6605 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2768 56),Z7480,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3839,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1348,(R Z5771 u36 36),Z1348,Z1348⟩,⟨(R u44 Z2229 44),Z6795,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2972,Z7681,Z2972,Z2972⟩⟩,⟨⟨Z790,(R Z4806 u8 8),Z790,Z790⟩,⟨Z1505,(R Z6071 u104 104),Z1505,Z1505⟩,⟨Z2405,Z6945,Z2405,Z2405⟩,Z3207⟩⟩,⟨⟨⟨Z172,Z3380,Z172,Z172⟩,⟨(R u116 Z1019 116),Z5095,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1643,Z6460,Z1643,Z1643⟩,⟨(R u98 Z2587 98),(R Z7371 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3649,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1173 u7 7),(R Z5454 u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1958,Z6654,Z1958,Z1958⟩,⟨(R u56 Z2811 56),Z7516,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z702 74),Z3881,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1387 91),Z5954,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6830,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7720,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z818,(R Z4858 u8 8),Z818,Z818⟩,⟨Z1524,Z6235,Z1524,Z1524⟩,⟨Z2432,Z6980,Z2432,Z2432⟩,Z3252⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3473,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u21 Z1051 21),(R Z5148 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6500,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2677 116),Z7409,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z560,Z3742,Z560,Z560⟩,⟨Z1228,Z5491,Z1228,Z1228⟩,⟨(R u121 Z2093 121),Z6717,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2867 56),Z7552,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z721,(R Z4735 u8 8),Z721,Z721⟩,⟨(R u27 Z1404 27),(R Z5997 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2339,(R Z6861 u104 104),Z2339,Z2339⟩,⟨(R u121 Z3142 121),Z7785,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4922,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z6288,Z1543,Z1543⟩,⟨(R u44 Z2448 44),(R Z7011 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3306,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z927,(R Z5013 u36 36),Z927,Z927⟩,⟨(R u91 Z1584 91),Z6341,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z7305,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u71 Z385 71),Z3564,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1109,Z5297,Z1109,Z1109⟩,⟨(R Z1813 u97 97),(R Z6571 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 Z2729 101),Z7458,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z634,Z3811,Z634,Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5692,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2179 44),Z6778,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),Z7659,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z766,(R Z4777 u8 8),Z766,Z766⟩,⟨Z1483,Z6048,Z1483,Z1483⟩,⟨Z2380,Z6929,Z2380,Z2380⟩,⟨Z3195,Z7840,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z977 91),Z5066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,Z6389,Z1623,Z1623⟩,⟨(R u98 Z2573 98),Z7342,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u74 Z486 74),Z3604,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1141,Z5402,Z1141,Z1141⟩,⟨(R u101 Z1891 101),(R Z6609 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,Z7487,Z2788,Z2788⟩⟩,⟨⟨Z675,Z3858,Z675,Z675⟩,⟨(R u74 Z1353 74),Z5801,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2236 44),Z6801,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),(R Z7697 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4819 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1509,Z6082,Z1509,Z1509⟩,⟨Z2412,(R Z6951 u104 104),Z2412,Z2412⟩,Z3211⟩⟩,⟨⟨⟨Z186,Z3441,Z186,Z186⟩,⟨Z1026,Z5115,Z1026,Z1026⟩,⟨Z1647,Z6472,Z1647,Z1647⟩,⟨(R Z2616 u52 52),(R Z7376 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u27 Z524 27),Z3665,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1183,Z5461,Z1183,Z1183⟩,⟨(R u37 Z1969 37),Z6666,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,Z7521,Z2847,Z2847⟩⟩,⟨⟨Z706,Z3886,Z706,Z706⟩,⟨(R u91 Z1391 91),Z5970,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z6836,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 Z3089 116),Z7725,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z823,(R Z4883 u8 8),Z823,Z823⟩,⟨Z1529,Z6248,Z1529,Z1529⟩,⟨(R u44 Z2436 44),Z6986,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3259⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3495,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5165,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u98 Z1750 98),(R Z6504 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u116 Z2687 116),(R Z7426 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z582,Z3747,Z582,Z582⟩,⟨Z1235,Z5535,Z1235,Z1235⟩,⟨(R u121 Z2109 121),(R Z6723 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2874 56),Z7558,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z728,(R Z4740 u8 8),Z728,Z728⟩,⟨(R u91 Z1424 91),Z6006,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2352,Z6872,Z2352,Z2352⟩,⟨(R u121 Z3150 121),Z7790,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z892,Z4955,Z892,Z892⟩,⟨Z1548,Z6304,Z1548,Z1548⟩,⟨(R u44 Z2452 44),Z7022,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3313,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z933 u66 66),Z5022,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u91 Z1591 91),Z6346,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2532 121),Z7311,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z393,Z3572,Z393,Z393⟩,⟨Z1113,Z5325,Z1113,Z1113⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6582,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u101 Z2740 101),(R Z7463 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z642 u5 5),Z3826,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1328 u10 10),Z5735,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2217 u108 108),Z6784,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7665 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z777,(R Z4788 u8 8),Z777,Z777⟩,⟨Z1496,Z6058,Z1496,Z1496⟩,⟨Z2388,Z6934,Z2388,Z2388⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3355,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z5077,Z989,Z989⟩,⟨Z1628,Z6398,Z1628,Z1628⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7350,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3615,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1145 u85 85),Z5431,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),(R Z6617 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2801 u120 120),(R Z7504 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z685,Z3864,Z685,Z685⟩,⟨(R u91 Z1378 91),Z5840,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2246 44),Z6818,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2981 121),Z7703,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4836 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1514,Z6093,Z1514,Z1514⟩,⟨Z2418,Z6957,Z2418,Z2418⟩,Z3236⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3449,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u116 Z1030 116),Z5127,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1651,Z6486,Z1651,Z1651⟩,⟨(R u116 Z2627 116),Z7395,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3689,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1196 u85 85),(R Z5471 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),Z6680,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2854 u120 120),Z7536,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z710 74),Z4131,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1395 27),Z5982,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z6850,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),Z7732,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z827,(R Z4902 u8 8),Z827,Z827⟩,⟨Z1534,(R Z6261 u104 104),Z1534,Z1534⟩,⟨(R u44 Z2440 44),Z6991,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3517,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u21 Z1097 21),Z5177,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6514,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R (R u116 Z2694 116) u120 120),Z7432,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u74 Z593 74),Z3753,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1244,Z5591,Z1244,Z1244⟩,⟨(R u44 Z2129 44),Z6729,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 (R Z2884 u52 52) 56),Z7634,(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨(R Z750 u7 7),(R Z4748 u8 8),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u91 Z1428 91),Z6018,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z6877,Z2361,Z2361⟩,⟨Z3172,(R Z7805 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z905,Z4959,Z905,Z905⟩,⟨Z1552,Z6314,Z1552,Z1552⟩,⟨Z2464,Z7028,Z2464,Z2464⟩,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3291,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z4980,Z911,Z911⟩,⟨(R u27 Z1564 27),(R Z6319 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7293,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3525,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u21 Z1102 21),Z5220,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1786 u36 36),Z6523,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u116 Z2699 116) u120 120),Z7439,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z608,Z3775,Z608,Z608⟩,⟨(R Z1253 u120 120),Z5632,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u98 (R u74 Z2161 74) 98),Z6768,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨(R u121 Z2932 121),Z7641,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4757 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u21 Z1449 21),Z6038,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2373,Z6918,Z2373,Z2373⟩,⟨Z3178,(R Z7811 u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3319,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z945 27),Z5040,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1603,Z6368,Z1603,Z1603⟩,⟨(R Z2563 u52 52),Z7332,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z429 u10 10),Z3591,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1134,Z5383,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z6595,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2762,Z7476,Z2762,Z2762⟩⟩,⟨⟨(R Z666 u69 69),Z3833,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1344,Z5752,Z1344,Z1344⟩,⟨(R u44 Z2224 44),Z6791,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),Z7677,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,(R (R Z4803 u8 8) u36 36),Z784,Z784⟩,⟨Z1502,Z6068,Z1502,Z1502⟩,⟨Z2402,Z6941,Z2402,Z2402⟩,Z3204⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3375,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1011 u52 52),Z5091,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1640,Z6457,Z1640,Z1640⟩,⟨(R u98 Z2584 98),Z7365,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3644,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 Z1150 21),Z5443,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1939 101),(R Z6624 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z7511,Z2806,Z2806⟩⟩,⟨⟨Z699,Z3875,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5852,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2281 37),Z6826,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7710 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z812,(R Z4852 u8 8),Z812,Z812⟩,⟨Z1519,Z6100,Z1519,Z1519⟩,⟨Z2429,Z6976,Z2429,Z2429⟩,Z3246⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3470,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u116 Z1035 116),Z5141,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1656,Z6497,Z1656,Z1656⟩,⟨Z2646,Z7405,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z555 91),Z3696,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1214 56),Z5485,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2019 56),Z6710,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2861 56),(R Z7543 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u74 Z715 74),Z4527,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1401 27),Z5994,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R Z6857 u104 104),Z2329,Z2329⟩,⟨(R u121 Z3136 121),(R Z7775 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4910,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1540,Z6282,Z1540,Z1540⟩,⟨Z2445,Z7007,Z2445,Z2445⟩,(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3297,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z920,Z4996,Z920,Z920⟩,⟨(R u27 Z1572 27),Z6330,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2490 57),(R Z7299 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u71 Z381 71),Z3545,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1106,(R Z5269 u36 36),Z1106,Z1106⟩,⟨Z1791,Z6532,Z1791,Z1791⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7453 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z628,Z3786,Z628,Z628⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5657,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2172 44),Z6774,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2936 121),Z7655,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4766 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1470,Z6043,Z1470,Z1470⟩,⟨Z2377,(R Z6924 u104 104),Z2377,Z2377⟩,⟨Z3188,Z7834,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z970 91),Z5060,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z6380,Z1620,Z1620⟩,⟨(R u116 Z2568 116),Z7338,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3599,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1138,Z5397,Z1138,Z1138⟩,⟨(R u37 Z1885 37),(R Z6606 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),Z7481,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z671,Z3841,Z671,Z671⟩,⟨(R u74 Z1350 74),Z5789,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2230 44),Z6797,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2973 121),Z7685,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z793,(R Z4807 u8 8),Z793,Z793⟩,⟨Z1506,(R Z6072 u104 104),Z1506,Z1506⟩,⟨Z2406,Z6947,Z2406,Z2406⟩,Z3208⟩⟩,⟨⟨⟨Z174,Z3401,Z174,Z174⟩,⟨Z1021,Z5099,Z1021,Z1021⟩,⟨Z1644,(R Z6462 u104 104),Z1644,Z1644⟩,⟨Z2594,(R Z7372 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3651,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u71 Z1180 71),Z5456,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1959 37),Z6656,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2813 56),Z7517,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z703 74),Z3882,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1388 91),Z5956,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2294 37),(R Z6831 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7721,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z820,(R (R Z4860 u8 8) u36 36),Z820,Z820⟩,⟨Z1525,Z6236,Z1525,Z1525⟩,⟨Z2433,Z6981,Z2433,Z2433⟩,Z3253⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3475,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5150 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6501 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2681 116),Z7410,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z565,Z3743,Z565,Z565⟩,⟨Z1230,Z5492,Z1230,Z1230⟩,⟨(R u121 Z2096 121),Z6719,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2868 56),Z7554,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z724,(R Z4736 u8 8),Z724,Z724⟩,⟨(R u91 Z1421 91),(R Z5998 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,(R Z6862 u104 104),Z2348,Z2348⟩,⟨(R u121 Z3143 121),Z7786,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4926,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1544,Z6294,Z1544,Z1544⟩,⟨Z2449,(R Z7013 u104 104),Z2449,Z2449⟩,(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3309,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z930 u66 66),(R Z5014 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1585 91),Z6342,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),Z7306,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u71 Z387 71),Z3566,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1110,Z5316,Z1110,Z1110⟩,⟨(R Z1814 u97 97),(R Z6572 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u101 Z2732 101),Z7459,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z637,Z3816,Z637,Z637⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5707,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6779,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z7661 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4784 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1489,Z6053,Z1489,Z1489⟩,⟨Z2381,Z6930,Z2381,Z2381⟩,⟨Z3196,Z7846,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z979 91),Z5067,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1625,Z6390,Z1625,Z1625⟩,⟨Z2574,Z7344,Z2574,Z2574⟩⟩,⟨⟨(R u74 Z488 74),Z3610,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1142 u85 85),Z5415,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1892 101),(R Z6610 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7488,Z2797,Z2797⟩⟩,⟨⟨Z679,Z3859,Z679,Z679⟩,⟨Z1355,Z5817,Z1355,Z1355⟩,⟨(R u44 Z2239 44),Z6803,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7699,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z800,(R Z4826 u8 8),Z800,Z800⟩,⟨Z1511,Z6084,Z1511,Z1511⟩,⟨Z2414,Z6953,Z2414,Z2414⟩,Z3219⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3443,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1027,Z5116,Z1027,Z1027⟩,⟨Z1648,Z6474,Z1648,Z1648⟩,⟨(R u116 Z2621 116),Z7385,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3666,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u71 Z1184 71),Z5462,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1970 37),Z6667,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,(R Z7531 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z707,(R Z3991 u8 8),Z707,Z707⟩,⟨(R u91 Z1392 91),Z5972,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),Z6837,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u116 Z3096 116),Z7726,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z824,(R Z4886 u8 8),Z824,Z824⟩,⟨Z1530,Z6249,Z1530,Z1530⟩,⟨Z2437,Z6987,Z2437,Z2437⟩,Z3260⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3496,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5172,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u98 Z1752 98),Z6510,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2688 116),Z7428,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u44 Z583 44),Z3749,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1238,Z5569,Z1238,Z1238⟩,⟨(R Z2112 u97 97),Z6725,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u56 Z2875 56),Z7559,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z737,(R (R Z4741 u8 8) u36 36),Z737,Z737⟩,⟨(R u91 Z1425 91),Z6008,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),Z6873,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,Z7794,Z3155,Z3155⟩⟩,⟨⟨Z898,(R Z4956 u36 36),Z898,Z898⟩,⟨Z1549,Z6306,Z1549,Z1549⟩,⟨(R u44 Z2453 44),Z7024,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3314 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u66 66),Z5026,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u91 Z1592 91),Z6354,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2537 u97 97),(R Z7312 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z396,Z3574,Z396,Z396⟩,⟨Z1114,Z5341,Z1114,Z1114⟩,⟨(R u98 Z1848 98),Z6590,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2748 u85 85),(R Z7465 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z643 u5 5),Z3828,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1329,Z5736,Z1329,Z1329⟩,⟨(R Z2219 u108 108),(R Z6785 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7666 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z778,(R Z4792 u8 8),Z778,Z778⟩,⟨(R Z1498 u85 85),Z6060,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2391,Z6935,Z2391,Z2391⟩,Z3200⟩⟩,⟨⟨⟨Z141,Z3357,Z141,Z141⟩,⟨Z992,(R Z5078 u36 36),Z992,Z992⟩,⟨Z1629,Z6449,Z1629,Z1629⟩,⟨(R u116 Z2580 116),Z7351,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3616,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1146 u85 85),Z5432,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6618 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R Z2802 u120 120),Z7506,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,⟨(R u91 Z1379 91),Z5842,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6820,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7704,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z805,(R Z4838 u8 8),Z805,Z805⟩,⟨Z1515,Z6094,Z1515,Z1515⟩,⟨Z2420,Z6958,Z2420,Z2420⟩,Z3239⟩⟩,⟨⟨⟨Z247,Z3460,Z247,Z247⟩,⟨(R u116 Z1031 116),Z5129,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1652,Z6489,Z1652,Z1652⟩,⟨(R u116 Z2630 116),Z7399,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3690,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z5473,Z1201,Z1201⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6682,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2855 u120 120),Z7537,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z711,Z4147,Z711,Z711⟩,⟨(R u27 Z1397 27),Z5984,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z6851,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R Z7770 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z828,Z4904,Z828,Z828⟩,⟨Z1535,(R Z6262 u104 104),Z1535,Z1535⟩,⟨(R u44 Z2441 44),(R Z7001 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3265⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3519,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u21 Z1098 21),Z5190,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6515,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7433,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z596,Z3754,Z596,Z596⟩,⟨(R Z1249 u120 120),Z5596,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u98 Z2148 98),Z6730,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2916 57),(R Z7635 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z751,(R Z4749 u8 8),Z751,Z751⟩,⟨(R u91 Z1429 91),Z6020,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z6881,Z2362,Z2362⟩,⟨Z3173,(R Z7806 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z906,Z4963,Z906,Z906⟩,⟨Z1553,Z6315,Z1553,Z1553⟩,⟨Z2465,Z7029,Z2465,Z2465⟩,(R u56 Z3281 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44119 ok44119)
