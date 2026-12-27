import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 999906882033008700) (lf 57349)) (node (lf 3959791651) (lf 954870335869190202) (lf 3959791651) (lf 3959791651)) (node (lf 110514274869385) (lf 9150666016837537234984) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 7674737322161552801800) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3244399) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607917) (lf 1026943869671735392) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008921229322191048) (lf 9298239979323086733370) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 7674737324360576057356) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 17046790270) (lf 1253401) (lf 1253401)) (node (lf 4094124059) (lf 139649252048936) (lf 4094124059) (lf 4094124059)) (node (lf 6376104027) (lf 999897532962947084) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492541) (lf 9445723835731228196878) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386137229) (lf 837761898996252712) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 7084387479601361141788) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922204) (lf 76974940848136) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358969585) (lf 999906879751307290) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1138823) (lf 3547567) (lf 1153035866970521680) (lf 1138823)) (node (lf 59926672416781) (lf 1008913531800387648) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679499) (lf 8855247897879028072492) (lf 1679499) (lf 1679499)) (node (lf 139104396091565) (lf 7305550241306580729868) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 1117018065000661092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304852) (lf 8855473093253559795784) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389566565) (lf 81373390077966) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253513) (lf 1008913529116033048) (lf 1253513) (lf 1253513)) (node (lf 33539064504365) (lf 126455917625396) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555816989) (lf 135802840580116) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 114359142055956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819095695) (lf 810742500255236140) (lf 12819095695) (lf 12819095695)) (node (lf 11806492703664571351088) (lf 7379454321087469649950) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 17248821469) (lf 8117206978352254140424) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 114361021104176) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 8191345275000580702288) (lf 10000343173)) (node (lf 4228259887) (lf 1008916277022687304) (lf 4228259887) (lf 4228259887)) (node (lf 15906480325) (lf 9298167914032467279916) (lf 15906480325) (lf 15906480325)) (node (lf 8657969261) (lf 6936669403027247153164) (lf 8657969261) (lf 8657969261))) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515671) (lf 1135039060579942512) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 9372026979807314968678) (lf 14430134471) (lf 14430134471)) (node (lf 1040503) (lf 13154500622) (lf 1040503) (lf 1040503))) (node (node (lf 8043618171440365453450) (lf 810733704162213916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 139653010145376) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344076) (lf 16577593424) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153061709118619870) (lf 1062957274131955732) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 15101075609) (lf 1135001673426501676) (lf 15101075609) (lf 15101075609)) (node (lf 811075) (lf 9371729708147047514152) (lf 811075) (lf 811075)) (node (lf 134155788370116) (lf 6493947543058389352456) (lf 134155788370116) (lf 134155788370116)) (node (lf 3162383) (lf 15839297644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3277151) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 1026937276360065108) (lf 35737416622121) (lf 35737416622121)) (node (lf 647183) (lf 8486403089496225153070) (lf 647183) (lf 647183)) (node (lf 7583965233) (lf 140746884644876) (lf 7583965233) (lf 7583965233))) (node (node (lf 6641530511650192507012) (lf 14228217940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 131951865233436) (lf 8120639541) (lf 8120639541)) (node (lf 16711950549) (lf 936847137911209992) (lf 16711950549) (lf 16711950549)) (node (lf 8523833435) (lf 891820487888912398) (lf 8523833435) (lf 8523833435))) (node (node (lf 10537361557) (lf 810734803673841694) (lf 10537361557) (lf 10537361557)) (node (lf 7084401006900703232156) (lf 7084306414808068325404) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658228184424664121374) (lf 114362364092496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590897) (lf 13154598938) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503515811) (lf 963869285632622644) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9150485872852442087464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584145481) (lf 140746616209416) (lf 7584145481) (lf 7584145481)) (node (lf 3277083) (lf 140753327095916) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 8117459208518689669180) (lf 155655)) (node (lf 163831125229612) (lf 1008913531397734458) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027399365) (lf 9372062974519473537064) (lf 14027399365) (lf 14027399365)) (node (lf 68726792429613) (lf 8117504215927661133832) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328744) (lf 1080987065200279648) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069898653896) (lf 9298167925027583557696) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023603) (lf 9445624755439914237964) (lf 2023603) (lf 2023603))) (node (node (lf 10330428896601853558792) (lf 878294296514854936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528627387) (lf 109962706092076) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967087323) (lf 1112470481350590478) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658288700) (lf 84672327663636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 954855489308098600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 9150449837458353291292) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 7305541231908302716936) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224751841) (lf 8117459189826991996954) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1062971571004342366) (lf 1204363)) (node (lf 130304007577741) (lf 1035935129564659776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695883) (lf 9297996777246626889772) (lf 1695883) (lf 1695883)) (node (lf 8855504637150434525356) (lf 9445372553860781031436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1216014783430770703) (lf 3359103) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 846777897163571348) (lf 1144039662764933220) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832804037) (lf 9372026969911710318676) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 7674512145478718750734) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 1035935126880305176) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 123158187999296) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 107764153270298) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 140747421515796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031887) (lf 864785695783780396) (lf 105014032031887) (lf 105014032031887)) (node (lf 17248559295) (lf 8264916056523206393896) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 5682263782215928414216) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 140749300564016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 9445732879214366670928) (lf 13221666949)) (node (lf 385039) (lf 1035937878545055816) (lf 385039) (lf 385039)) (node (lf 15906480269) (lf 9150611975841031946284) (lf 15906480269) (lf 15906480269)) (node (lf 925777) (lf 8117261023746805940236) (lf 925777) (lf 925777))) (node (node (lf 46730922074117) (lf 13087637548) (lf 46730922074117) (lf 46730922074117)) (node (lf 1466519) (lf 1135043454868357240) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 9372081032898448162936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 122055320911886) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025429) (lf 900805696709787676) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399599773) (lf 138555109113976) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298154428528259072156) (lf 17181335680) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1148555360443547838) (lf 8191246162823429537812) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123158188507292) (lf 963865987097739310) (lf 123158188507292) (lf 123158188507292)) (node (lf 1859779) (lf 7084387486198430908456) (lf 1859779) (lf 1859779)) (node (lf 843815) (lf 7674539163777948139528) (lf 843815) (lf 843815)) (node (lf 3293455) (lf 122059079008326) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 1135023663659057236) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 9371954891426951331886) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 8117360102938608271372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825541145) (lf 92369580261406) (lf 3825541145) (lf 3825541145)) (node (lf 16711852185) (lf 1153019920025387016) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 1062957273729302542) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 954849991749959710) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298010295745849426076) (lf 9297915703657241051164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194702) (lf 936857586157355078) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889525313) (lf 129752707727386) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 2751782921) (lf 1026927929504596020) (lf 2751782921) (lf 2751782921)) (node (lf 7896134315035445444742) (lf 8486511172588747358248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912811049) (lf 8117360100739585015816) (lf 6912811049) (lf 6912811049)) (node (lf 3359007) (lf 999906881227702320) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 936857587298205766) (lf 548883)) (node (lf 4094042157) (lf 1144016569262653498) (lf 4094042157) (lf 4094042157)) (node (lf 936859236700815496) (lf 8486285994806401679404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639378441399468076) (lf 8191345235418162102280) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 147336437276676) (lf 3252619) (lf 147336437276676) (lf 147336437276676)) (node (lf 434227) (lf 1135030260728823904) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 9372026958916594040896) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 9445669791436188024844) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 810731505138958360) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 138550008840236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070931) (lf 107764153171982) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 7674539170375017906196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10551960982613777399830) (lf 1008913530189774888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 8855401011470265925660) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 8707493781512778776584) (lf 1843423) (lf 1843423)) (node (lf 141303956250817) (lf 8117504225823265783834) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597587) (lf 3539273) (lf 8707800060372300988486) (lf 1597587)) (node (lf 129754184654988) (lf 1116998270033264704) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794187) (lf 8486403088396713525292) (lf 1794187) (lf 1794187)) (node (lf 8523751527) (lf 882786900220477452) (lf 8523751527) (lf 8523751527))) (node (node (lf 927837190347636870) (lf 3178881) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1098981675319574676) (lf 1135033563021803622) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14295802005) (lf 9298240000213807661152) (lf 14295802005) (lf 14295802005)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426366930962) (lf 1116999920173121560) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311925) (lf 139650862661696) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861148) (lf 12013928496) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513899808129212) (lf 8117360107336654782484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12953313437) (lf 963877534184423468) (lf 12953313437) (lf 12953313437)) (node (lf 141300197728433) (lf 9150359772062875484200) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504007331) (lf 882786899952041992) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 120958896275516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 104465417232550) (lf 1117002668079775816) (lf 104465417232550) (lf 104465417232550)) (node (lf 6376005711) (lf 9150666019036560490540) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 96766418878476) (lf 7583965233) (lf 7583965233))) (node (node (lf 83418980732527781374738436) (lf 12080734260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1368215) (lf 1144052856904466556) (lf 1368215) (lf 1368215)) (node (lf 14430150809) (lf 806225706286743560) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 7305703364793423233038) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569883) (lf 1080949679992627228) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 7084324427007554584600) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690034719) (lf 936845484885434416) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023841377) (lf 8707800032884510294036) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 3154452519) (lf 1080959575597277230) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 8855301938875533361192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 96766150443016) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408153) (lf 122059750096976) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124835161333661736) (lf 1008923973604081750) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 9150620984139798331438) (lf 1712209) (lf 1712209)) (node (lf 132506990543024) (lf 7305757406889440149516) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5838725143) (lf 15436636262) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 109962437656616) (lf 12416622745) (lf 12416622745)) (node (lf 16711753881) (lf 891789696731340812) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 8191246159524894654478) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230797) (lf 1080971123556745246) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 8486276978811053899804) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 1153030368271532102) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926620958785) (lf 7674638252865355120666) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 101716705222793) (lf 1135006071473012788) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 9371954888128416448552) (lf 1646665) (lf 1646665)) (node (lf 8121000009) (lf 7305757404690416893960) (lf 8121000009) (lf 8121000009)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1153030369412382790) (lf 1138821)) (node (lf 7315365933) (lf 954868683447631936) (lf 7315365933) (lf 7315365933)) (node (lf 1695949) (lf 7084360466799689891884) (lf 1695949) (lf 1695949)) (node (lf 132507057873069) (lf 9445732839631948070920) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907278172292) (lf 3449251) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466531) (lf 1144037459110920259) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 8855446071655795523656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 8707863078881247084556) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 878307490654584856) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 126455514972206) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 936847138313863182) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719069) (lf 96766955749396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12819095707) (lf 1116999921246863400) (lf 12819095707) (lf 12819095707)) (node (lf 96718788228421268288241712) (lf 8855473069064303984668) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821469) (lf 78074452492296) (lf 17248821469) (lf 17248821469)) (node (lf 9482770506747171569856) (lf 8707863086577828479002) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 872488965) (lf 3260747) (lf 9445723866517553774662) (lf 872488965)) (node (lf 1433647) (lf 1144019867797536832) (lf 1433647) (lf 1433647)) (node (lf 14832771277) (lf 9298113870836938735660) (lf 14832771277) (lf 14832771277)) (node (lf 1648386740366983214) (lf 8707529812508821061644) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123072213014) (lf 1117024657037197379) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 7674539167076483022862) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 1144021517937393688) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810909) (lf 131955623329876) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218709) (lf 2023620) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658083935) (lf 891820488291565588) (lf 8658083935) (lf 8658083935))) (node (node (lf 15101075615) (lf 1035935128222482476) (lf 15101075615) (lf 15101075615)) (node (lf 17248559281) (lf 8486285992607378423848) (lf 17248559281) (lf 17248559281)) (node (lf 134706081079493) (lf 8191020976244990836744) (lf 134706081079493) (lf 134706081079493)) (node (lf 3244301) (lf 13289160774) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 9597689991) (lf 9597689991)) (node (lf 104465350049934) (lf 1144024265844047944) (lf 104465350049934) (lf 104465350049934)) (node (lf 647239) (lf 9372080991117006307372) (lf 647239) (lf 647239)) (node (lf 70926084186193) (lf 114358605185036) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525703317) (lf 12886040640) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 102265050841116) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 806241099449761800) (lf 16711868617) (lf 16711868617)) (node (lf 1153058410315284664) (lf 8707655914397899292686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 1144000076588236828) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 8855446045267516456984) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364451359) (lf 107764757454908) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808577) (lf 9445723839029763080212) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 8265042157312772997160) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 114358336749576) (lf 8121016421) (lf 8121016421)) (node (lf 3522841) (lf 129757136912476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030849705) (lf 1080981571400237142) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271052884099144) (lf 9298239976024551850036) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 111830139851395718072385586) (lf 990899679557025804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 16644137080) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 126455112319016) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 936847138179645452) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 8191291195521168441358) (lf 2072701) (lf 2072701))) (node (node (lf 14832345237) (lf 1144021518340046878) (lf 14832345237) (lf 14832345237)) (node (lf 4228243487) (lf 8855220867485170778140) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 1062963873282097232) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002361) (lf 8117414153830718210074) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 101166412513416) (lf 864793392365174842) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436416009) (lf 9371972902526925963304) (lf 5436416009) (lf 5436416009)) (node (lf 8121098281) (lf 990899679288590344) (lf 8121098281) (lf 8121098281)) (node (lf 3178801) (lf 8707800048277673082928) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 1062957276816310332) (lf 155653)) (node (lf 3959808035) (lf 963872584167505978) (lf 3959808035) (lf 3959808035)) (node (lf 14027399367) (lf 9298239969427482083368) (lf 14027399367) (lf 14027399367)) (node (lf 137454793089250) (lf 8117459179931387346952) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 7379454317793297612932) (lf 3260783) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 1026943873429831776) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080978823360118984) (lf 8265042170506912530496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007219) (lf 8117459182130410602508) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 17047249022) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341787) (lf 95669054717996) (lf 4228341787) (lf 4228341787)) (node (lf 8255152219) (lf 1112511163147206668) (lf 8255152219) (lf 8255152219)) (node (lf 70926889361469) (lf 8707863079980758712334) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506572181645) (lf 864783496760524840) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 9297996768450533867548) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088922192) (lf 6493884492663606050824) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304358904033) (lf 1062957274534608922) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1204359) (lf 3162439) (lf 999920076709412956) (lf 1204359)) (node (lf 59927477723149) (lf 1026926277485690944) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 9297969755648862617644) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 7674485122781442850828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 1135032459752079460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832804051) (lf 9150620998433449492552) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 6493920524759159963662) (lf 8389566549) (lf 8389566549))) (node (node (lf 1515673) (lf 1026904287253135384) (lf 1515673) (lf 1515673)) (node (lf 33539064504349) (lf 131953475846196) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 936847138716516372) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 120956211920916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966579343) (lf 878300894926897196) (lf 14966579343) (lf 14966579343)) (node (lf 12953575613) (lf 8855193846986918133790) (lf 12953575613) (lf 12953575613)) (node (lf 17248821457) (lf 8190993954647226564616) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 120958090969136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 8707854109065387671632) (lf 13221568645)) (node (lf 3288719375) (lf 1026930675532202056) (lf 3288719375) (lf 3288719375)) (node (lf 13758931085) (lf 9371954890327439704108) (lf 13758931085) (lf 13758931085)) (node (lf 7584194641) (lf 882790198755409932) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 11275427880) (lf 1220629) (lf 1220629)) (node (lf 2023609) (lf 1144046256076603504) (lf 2023609) (lf 2023609)) (node (lf 14967038151) (lf 9298276037806919712880) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 108861181181966) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 837755301926486044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187741) (lf 136355548954736) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265136760400524181660) (lf 14765416540) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153061709118619838) (lf 1153029266679529492) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 105563720745112) (lf 1135014320024813612) (lf 105563720745112) (lf 105563720745112)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (node (lf 134156258156740) (lf 6936669400828223897608) (lf 134156258156740) (lf 134156258156740)) (node (lf 3211535) (lf 17181474944) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 1035944471856726100) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448519) (lf 9150485876150976970798) (lf 14027448519) (lf 14027448519)) (node (lf 70926083956785) (lf 882802293383495692) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 136349911810076) (lf 4362543145) (lf 4362543145)) (node (lf 15101239449) (lf 990890333439754248) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 936856484162699278) (lf 8523833403) (lf 8523833403))) (node (node (lf 10537361549) (lf 878300893987373086) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697964) (lf 7822176177757792567324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424395685918) (lf 114362363600976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889590881) (lf 108861986488346) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15503581351) (lf 1008905281906409524) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 8265096200508301541416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584145449) (lf 882802293115060232) (lf 7584145449) (lf 7584145449)) (node (lf 3293467) (lf 891820490170613808) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 8191246184813662093372) (lf 286727)) (node (lf 163831125213218) (lf 1080971125435793466) (lf 163831125213218) (lf 163831125213218)) (node (lf 114912455598217) (lf 9372080988917983051816) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441600868452) (lf 8191291192222633558024) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1171595) (lf 3482023) (lf 1171595) (lf 1171595)) (node (lf 1080969475564880044) (lf 1080987063388209219) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 9371954901322555981888) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 8117504218126684389388) (lf 2056419) (lf 2056419))) (node (node (lf 1261038683667218440) (lf 774702708119928856) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138001394393243) (lf 123156845821996) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853203) (lf 9529876494) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768237) (lf 6936669407425293664276) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1302559) (lf 954870334661230632) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9298023790048298139676) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 7674476113383164837896) (lf 15101321437) (lf 15101321437)) (node (lf 141304224751809) (lf 8191246166121964421146) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1153051260133310572) (lf 1335435)) (node (lf 130304812884109) (lf 1080969473014235200) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 8265006130714777223212) (lf 1794243) (lf 1794243)) (node (lf 9298240007368015970476) (lf 5682263784414951669772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1098981675520925874) (lf 1080990367493259366) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443482325) (lf 9372026971011221946454) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 8117234003248553295886) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286226) (lf 1080947482781679640) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860061) (lf 131954281152576) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 891811142845382682) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 882802293920366612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606218076303) (lf 878307491996762156) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557171377) (lf 8412490009113151242280) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 81372987424776) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 13154877500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 882786900221427845) (lf 3391829) (lf 9445795929609149972560) (lf 882786900221427845)) (node (lf 97318524477583) (lf 1080973871060746312) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 9371972904725949218860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925745) (lf 8191048000041778364428) (lf 925745) (lf 925745))) (node (node (lf 46732801155093) (lf 11678081070) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 1135043458626453624) (lf 1564839) (lf 1564839)) (node (lf 15101255893) (lf 806221308240166920) (lf 15101255893) (lf 15101255893)) (node (lf 2023655) (lf 129751902421006) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069845) (lf 1008892087766876188) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 139654620758136) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976408625308) (lf 107764153450544) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2105473) (lf 8707754996888236507156) (lf 2105473) (lf 2105473))) (node (node (lf 123158188507288) (lf 1008901983371526190) (lf 123158188507288) (lf 123158188507288)) (node (lf 112713432342661) (lf 8855274917277769089064) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 8117261021547782684680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3326223) (lf 129755660517446) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91882494649641645491191848) (lf 1135023667417153620) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13893165199) (lf 8486529190285791756334) (lf 13893165199) (lf 13893165199)) (node (lf 141303419117745) (lf 8191147079233580695564) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7822230220957885309060) (lf 15033983072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639513) (lf 94569274638376) (lf 8120639513) (lf 8120639513)) (node (lf 16711950537) (lf 12013633548) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 1153029266276876302) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 954870333990141982) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808193998979228) (lf 6641602571436743295004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265145767599913156766) (lf 1112503470458011718) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889394241) (lf 140747824168986) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3288670217) (lf 1035926879670681652) (lf 3288670217) (lf 3288670217)) (node (lf 8486430125394151096454) (lf 8855446054063609479208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121098341) (lf 8191147077034557440008) (lf 8121098341) (lf 8121098341)) (node (lf 3440927) (lf 1062957276011003952) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548899) (lf 3178813) (lf 990900782826750022) (lf 548899)) (node (lf 3288702989) (lf 1144021520219095098) (lf 3288702989) (lf 3288702989)) (node (lf 745551) (lf 8855220876281263800364) (lf 745551) (lf 745551)) (node (lf 13429788193594314358828) (lf 8707854069482969071624) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 147337511018500) (lf 3375481) (lf 147337511018500) (lf 147337511018500)) (node (lf 483379) (lf 1135030259721961539) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 9298276011418640646208) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8191345237617185357836) (lf 1859763) (lf 1859763))) (node (node (lf 10268893321) (lf 878300893584719896) (lf 10268893321) (lf 10268893321)) (node (lf 1126003273486450842) (lf 139649520484396) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846151899) (lf 891811142040076302) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 8117261028144852451348) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960982613777367054) (lf 1026927928699289640) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 8855446047466539712540) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 9445363544462503018504) (lf 15101321425) (lf 15101321425)) (node (lf 141303419248833) (lf 8191291202118238208026) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597603) (lf 3162443) (lf 9445669823322025230406) (lf 1597603)) (node (lf 1062952877965025420) (lf 1116999922857476160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925259) (lf 8855337969871575646252) (lf 1925259) (lf 1925259)) (node (lf 8523669551) (lf 7305577262904345001996) (lf 8523669551) (lf 8523669551))) (node (node (lf 927837191354310794) (lf 3211649) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516153) (lf 1144040758518464614) (lf 516153) (lf 516153)) (node (lf 16443416725) (lf 9372026976508780085344) (lf 16443416725) (lf 16443416725)) (node (lf 16980549861) (lf 6936669404126758780942) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501148690) (lf 1134990678310223896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311917) (lf 123158724870216) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492372788973043740) (lf 12617932860) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9335178535360133824700) (lf 882808890990231572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100797085) (lf 1008900883859898412) (lf 15100797085) (lf 15100797085)) (node (lf 17248559293) (lf 9297933724652820332584) (lf 17248559293) (lf 17248559293)) (node (lf 8634112179769926238370) (lf 7305577260705321746440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 122058407919676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3178845) (lf 1543626759) (lf 1543626759)) (node (lf 96768768655502) (lf 1117002671837872200) (lf 96768768655502) (lf 96768768655502)) (node (lf 663631) (lf 9298239971626505338924) (lf 663631) (lf 663631)) (node (lf 8657969261) (lf 103363488743436) (lf 8657969261) (lf 8657969261))) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023591) (lf 131951596797976) (lf 2023591) (lf 2023591)) (node (lf 15101255881) (lf 666607519627640840) (lf 15101255881) (lf 15101255881)) (node (lf 17249018101) (lf 7674638246268285353998) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537050976269) (lf 1116999920441557020) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557073053) (lf 8264916047727113371672) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 936845487502917680) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 9445669795834234535956) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912548903) (lf 1080971124630487086) (lf 6912548903) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 9150449844055423057960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255433986214) (lf 103363220307976) (lf 135255433986214) (lf 135255433986214)) (node (lf 3424537) (lf 129756331606096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143286557491204) (lf 3195245) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524526761) (lf 1026938375871692886) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192777) (lf 8855274923874838855732) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011597390000) (lf 8117414146134136815628) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10671562903) (lf 16107266160) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 117659019165736) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 891811141905858572) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846250171) (lf 8707754993589701623822) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 1116999920575774750) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 8855211860285916020764) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 990906279244038224) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926084087873) (lf 8117360110635189665818) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 828759099802173576) (lf 1135014320561684532) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416071) (lf 8486529186987256873000) (lf 5436416071) (lf 5436416071)) (node (lf 8120999977) (lf 8117414143935113560072) (lf 8120999977) (lf 8120999977)) (node (lf 3260715) (lf 8707755012281399296048) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 990906280384888912) (lf 1204357)) (node (lf 7315234829) (lf 954870336271843392) (lf 7315234829) (lf 7315234829)) (node (lf 1679555) (lf 7822230229749414133804) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 9445795890026731372552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918820095354028164) (lf 3506553) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466515) (lf 1144037463741677664) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 8486529204579442917448) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253525) (lf 900803497686532120) (lf 1253525) (lf 1253525)) (node (lf 35738222026797) (lf 131953073193006) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 936826795805245454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 103364025614356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966579355) (lf 1134999474403246120) (lf 14966579355) (lf 14966579355)) (node (lf 11806492703664705601592) (lf 9298239962830412316700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843421) (lf 6493893499862860808200) (lf 1843421) (lf 1843421)) (node (lf 9482770506746634698944) (lf 103365904662576) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 8707863110767084290118) (lf 1409359877)) (node (lf 4228259887) (lf 1144021520621748288) (lf 4228259887) (lf 4228259887)) (node (lf 15906513101) (lf 8855401020266358947884) (lf 15906513101) (lf 15906513101)) (node (lf 13503584177087937364014) (lf 9445399575458545303564) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 10403094675) (lf 10470121500) (lf 10403094675) (lf 10403094675)) (node (lf 1515699) (lf 1117024662070427760) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 9150621013826612281444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 8191048001141289992206) (lf 16443547829) (lf 16443547829))) (node (node (lf 6862900449933387776138) (lf 756690508633669660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570745373) (lf 131956428636256) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890928797) (lf 13289021510) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711704186634616894) (lf 936856484565352468) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12953297049) (lf 1080958477897957420) (lf 12953297049) (lf 12953297049)) (node (lf 9445602264933595545776) (lf 8855220874082240544808) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 8707529810309797806088) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260685) (lf 13960249424) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 963886877818667092) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 8855301942174068244526) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186161) (lf 120955675049996) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 105563585773596) (lf 4362543157) (lf 4362543157)) (node (lf 14430052505) (lf 846775145363636232) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 882808890587578382) (lf 2056315) (lf 2056315))) (node (node (lf 10478020865789331144716) (lf 1144021518205829148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100905971885) (lf 9298239960631389061144) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 891816092325429308) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023743073) (lf 8707863083279293595668) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 11342766215) (lf 864790093830291508) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 8412616109902717845544) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040457) (lf 120955406614536) (lf 6913040457) (lf 6913040457)) (node (lf 3162395) (lf 140752253354076) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607919) (lf 1117010368419266646) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756686) (lf 9372026952319524274228) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023669) (lf 999906878811783180) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 16644595832) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 131952670539816) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 1112503466565697548) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889607277) (lf 8707800029585975410702) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 12684861581) (lf 878296496611885096) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329681) (lf 1153057308252569680) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002353) (lf 891820488694218778) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 828759099802173576) (lf 878307492936286266) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1477224663142154248) (lf 8855473075661373751336) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7583899689) (lf 999906878543347720) (lf 7583899689) (lf 7583899689)) (node (lf 3211569) (lf 8191345257408394657840) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 1153029269363884092) (lf 286725)) (node (lf 1342104577880981538) (lf 1008908580441292858) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 114912455614601) (lf 9372026945722454507560) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 8191246156226359771144) (lf 1941613) (lf 1941613))) (node (node (lf 900812294652502150) (lf 3285391) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912544936) (lf 1035951068926492768) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1080987069898670284) (lf 8855446067257749012544) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056439) (lf 8191246158425383026700) (lf 2056439) (lf 2056439))) (node (node (lf 1261021641035644936) (lf 878288798956634136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 94905178124558541550665754) (lf 102266124582956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869851) (lf 1062947927746248716) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366109) (lf 9445732842930482954254) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730837) (lf 878307491728326696) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114341567) (lf 8265006121918684200988) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088905808) (lf 6936606350433440595976) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304358904001) (lf 1153029267082182682) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1062970471492714588) (lf 1335431)) (node (lf 103915728511117) (lf 1026927930309902400) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 7084387488397454164012) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 8117206980551277395980) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1216014782356905990) (lf 3391869) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103916265447573) (lf 1135032463510175844) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 9150666034429723279432) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 882786900354695182) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1026927927625547800) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 109963645616186) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 1112503467102568468) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 122055723565076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966841503) (lf 837764098019508268) (lf 14966841503) (lf 14966841503)) (node (lf 12953575601) (lf 9371702681051725103134) (lf 12953575601) (lf 12953575601)) (node (lf 1843409) (lf 8707502788712033533960) (lf 1843409) (lf 1843409)) (node (lf 3416479) (lf 122057602613296) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 9445723872015111913552) (lf 10000375941)) (node (lf 385063) (lf 1026930679290298440) (lf 385063) (lf 385063)) (node (lf 15906611405) (lf 8486529189186280128556) (lf 15906611405) (lf 15906611405)) (node (lf 7584194609) (lf 7305604284502109274124) (lf 7584194609) (lf 7584194609))) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 1144046255204073539) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 9372063014101892137072) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 114358739402766) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 878304192388087836) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 138554572243056) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 14899634270) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445881521099733975230) (lf 7674737328758622568468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123155906789528) (lf 1144008872681259052) (lf 123155906789528) (lf 123155906789528)) (node (lf 1630403) (lf 8855247895680004816936) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 882790198486974472) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 114362497499206) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3342687) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 1080980471888609364) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 8486511175887282241582) (lf 14966989007) (lf 14966989007)) (node (lf 141303419347153) (lf 7305703363693911605260) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 138548935098396) (lf 4362543129) (lf 4362543129)) (node (lf 16711852233) (lf 999897532694511624) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 990899679691243534) (lf 17114833147) (lf 17114833147))) (node (node (lf 12684861595) (lf 878307491057238046) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 8264898035527627112476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862815) (lf 129755526881388) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 114359544709146) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503515783) (lf 1008913530995081268) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 9298113868637915480104) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016393) (lf 7305703361494888349704) (lf 8121016393) (lf 8121016393)) (node (lf 3326235) (lf 936856486444400688) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 8707755018878469062716) (lf 548871)) (node (lf 163831125229602) (lf 1116999922454822970) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490495625) (lf 6862972516317008347180) (lf 13490495625) (lf 13490495625)) (node (lf 1639371844329701420) (lf 8707800026287440527368) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880040) (lf 1080987068958376032) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107619411) (lf 9150666030031676768320) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 8191291194421656813580) (lf 2056403) (lf 2056403))) (node (node (lf 1261038683667202056) (lf 878296495538143256) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 855787295844221082) (lf 131952938975276) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846135515) (lf 12013649934) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 882790199292280852) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 963877533915988008) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9371810766343270563868) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 8117197971152999383048) (lf 15101321425) (lf 15101321425)) (node (lf 141304224686305) (lf 8707755000186771390490) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1597579) (lf 3457353) (lf 8117504250012521594950) (lf 1597579)) (node (lf 103365905588364) (lf 1080969471201927232) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925315) (lf 8486367059599694495788) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 81373255860236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 3441023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1117019164512288870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 8855473106447699329120) (lf 14832803989) (lf 14832803989)) (node (lf 16712114405) (lf 8191020979543525720078) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368998033204142098) (lf 1080947480969371672) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977645) (lf 136352327729216) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861204) (lf 936847139119169562) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 7305703368091958116372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 8486276985408123666472) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 6493920521460625080328) (lf 15369789603) (lf 15369789603)) (node (lf 3178761) (lf 108864268189756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 1080973869248479299) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 8855473077860397006892) (lf 1695823) (lf 1695823)) (node (lf 8657969233) (lf 8707556834106585333772) (lf 8657969233) (lf 8657969233))) (node (node (lf 46732801187861) (lf 11677491246) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 1144050657881211000) (lf 1564823) (lf 1564823)) (node (lf 14430150857) (lf 1112466082901360648) (lf 14430150857) (lf 14430150857)) (node (lf 2023639) (lf 140747018862606) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025421) (lf 1008913529384468508) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 139654889193596) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 135802840809520) (lf 1826911) (lf 1826911)) (node (lf 70927023841401) (lf 8117504222524730900500) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123158188490904) (lf 1008913530592428078) (lf 123158188490904) (lf 123158188490904)) (node (lf 125908377215173) (lf 9371783751342576058408) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255434215622) (lf 8191047997842755108872) (lf 135255434215622) (lf 135255434215622)) (node (lf 3227925) (lf 140750776959046) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126824) (lf 1144030862913814612) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14966972559) (lf 9150611976940543574062) (lf 14966972559) (lf 14966972559)) (node (lf 140753663525072) (lf 8707655913298387664908) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 2080579607) (lf 15301959780) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 95668786282536) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 806241099718197260) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 7674737325460087685134) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572230805) (lf 1008893187278503966) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592315) (lf 6862963500321660567580) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 990900781685899334) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926621089889) (lf 882802294323019802) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 3825541129) (lf 1080971125033140276) (lf 3825541129) (lf 3825541129)) (node (lf 8486466154191170060422) (lf 9150593959243499175976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584129097) (lf 8707655911099364409352) (lf 7584129097) (lf 7584129097)) (node (lf 3490079) (lf 7674737344151785357360) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 999907982081507398) (lf 9518817198302440767492)) (node (lf 7315267629) (lf 900825487919087680) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 9150368781461153497132) (lf 745539) (lf 745539)) (node (lf 132507057873125) (lf 9445723832432693313544) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 147337511141389) (lf 3408249) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482931) (lf 1135030264486920288) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 9372062987713613070400) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 8707854071681992327180) (lf 1728691) (lf 1728691))) (node (node (lf 1253527) (lf 878304192119652376) (lf 1253527) (lf 1253527)) (node (lf 1126004372998078618) (lf 109962840309806) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 1112497969141694478) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 8707556838504631844884) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10671579287) (lf 1035935127954047016) (lf 10671579287) (lf 10671579287)) (node (lf 70922862567473) (lf 9150593952646429409308) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248821471) (lf 5460875831733246869512) (lf 17248821471) (lf 17248821471)) (node (lf 9482770506747171700960) (lf 8707800036183045177370) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 8191345269503022563398) (lf 7158066364012550996100)) (node (lf 129754989961356) (lf 1135012668542779456) (lf 129754989961356) (lf 129754989961356)) (node (lf 8634058124478226382986) (lf 8265096202707324796972) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1648386740367179854) (lf 7674512144379207122956) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 7600842271574514024582) (lf 3309953) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 466967) (lf 1144040762276560998) (lf 466967) (lf 466967)) (node (lf 121510330671253) (lf 9298276029010826690656) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 882790198889627662) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 1135014318682636312) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311901) (lf 131954818023496) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 16577429564) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872510601273245884) (lf 7305757411287486660628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12953313433) (lf 1008913530458210348) (lf 12953313433) (lf 12953313433)) (node (lf 12953526449) (lf 9371720700947792756776) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 7674512142180183867400) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 129754989428796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3195229) (lf 2617368583) (lf 2617368583)) (node (lf 104465417232526) (lf 1135017066589290568) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465167) (lf 9372026947921477763116) (lf 5436465167) (lf 5436465167)) (node (lf 7584194641) (lf 13154484236) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670547) (lf 12483387450) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023575) (lf 92369446043676) (lf 2023575) (lf 2023575)) (node (lf 16711950551) (lf 806229004821676040) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 8117360104038119899150) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237020685) (lf 1134992877333479452) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472877) (lf 8855211858086892765208) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 1112503468981616688) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808625) (lf 8191345242015231868948) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6912598055) (lf 1135002772938129454) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 9371810772940340330536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 13154451464) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473689) (lf 140751448047696) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030849709) (lf 1035945571368353878) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078771784) (lf 8855301945472603127860) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140753663295664) (lf 891820487754694668) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14429659287) (lf 16107044931) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 123156577386536) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 891789700019830796) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 9445624756539425865742) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312397) (lf 1134993976845107230) (lf 10537312397) (lf 10537312397)) (node (lf 4228341791) (lf 9150359765465805717532) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 999913478498795600) (lf 1843297) (lf 1843297)) (node (lf 116061638510497148659695712) (lf 882808891392884762) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 101166882300070) (lf 1144013270727770164) (lf 101166882300070) (lf 101166882300070)) (node (lf 44535120453641) (lf 8855464068462118993960) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778593321) (lf 891820487486259208) (lf 6778593321) (lf 6778593321)) (node (lf 3309867) (lf 8117504237917893689392) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 999913479639646288) (lf 1335429)) (node (lf 33538393350157) (lf 963875882702389312) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794253) (lf 8264952087519248678956) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 78074720927756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 3539321) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 1035953271707844708) (lf 1482805) (lf 1482805)) (node (lf 1531287651155091538) (lf 8855464086054305038408) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131093) (lf 9445795892225754628108) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876937) (lf 963853892469833752) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 136351119769646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 12013699092) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 13154549780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671546511) (lf 1135014319756378152) (lf 10671546511) (lf 10671546511)) (node (lf 11806492703664705601584) (lf 9372026939125384740892) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 141302345474257) (lf 882783601417109512) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770504547611443392) (lf 13154779184) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 9445732873716808532038) (lf 1409392645)) (node (lf 3288719375) (lf 954873081494143048) (lf 3288719375) (lf 3288719375)) (node (lf 14027432077) (lf 8855446056262632734764) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 84671790792716) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 1135039056821846128) (lf 1564857) (lf 1564857)) (node (lf 12618104419007622332438) (lf 9150666049822886068324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443416757) (lf 96766553096206) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043492070650799079562) (lf 774704907143184412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95509714830349899919622172) (lf 136354475212896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218653) (lf 16577511494) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 990899680093896724) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15100780697) (lf 1080971124496269356) (lf 15100780697) (lf 15100780697)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 134156258156770) (lf 9445399573259522048008) (lf 134156258156770) (lf 134156258156770)) (node (lf 3293453) (lf 14765555804) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3162463) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365801) (lf 1008922874092453972) (lf 26941189365801) (lf 26941189365801)) (node (lf 778319) (lf 8265042160611307880494) (lf 778319) (lf 778319)) (node (lf 62129722499121) (lf 122055186694156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670533) (lf 13422911560) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639465) (lf 109961632350236) (lf 3825639465) (lf 3825639465)) (node (lf 16711868569) (lf 107764153122824) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 7305757407988951777294) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164998020038606868) (lf 756691608145297438) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100905971869) (lf 9372026936926361485336) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664186958) (lf 135802975191110) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023743041) (lf 96767358402586) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15503532199) (lf 878307492533633076) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 8486403086197690269736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6913040425) (lf 122054918258696) (lf 6913040425) (lf 6913040425)) (node (lf 3195163) (lf 129757271130206) (lf 3195163) (lf 3195163)))) (node (node (node (lf 756688309476966532) (lf 3162479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751766697) (lf 1135024763170685014) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353737) (lf 8855301948771138011194) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056437) (lf 1062957273595084812) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 16912572540) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 136350717116456) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 990868890009886732) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727732019293) (lf 9445669792535699652622) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832345229) (lf 810740301231980584) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313297) (lf 5239505895649074839560) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002337) (lf 936856484968005658) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 101166882300040) (lf 900822189384204346) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912455614661) (lf 9150620980841263448104) (lf 114912455614661) (lf 114912455614661)) (node (lf 8120770601) (lf 1062957273326649352) (lf 8120770601) (lf 8120770601)) (node (lf 3309873) (lf 891820490975920188) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 7674737350748855124028) (lf 548869)) (node (lf 163830319906850) (lf 1008908577555374138) (lf 163830319906850) (lf 163830319906850)) (node (lf 13490512009) (lf 9298275998224501112872) (lf 13490512009) (lf 13490512009)) (node (lf 62129722662957) (lf 8707754990291166740488) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 900812294652502148) (lf 3309935) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8855301943827497320616) (lf 1035951072684589152) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080987069898670280) (lf 9150593972437638709312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023651) (lf 8707754992490189996044) (lf 2023651) (lf 2023651))) (node (node (lf 1261038683667218452) (lf 756688309610414104) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 105016045559963) (lf 105564659515436) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 1153057303689166860) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 9445795893325266255886) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 900827139132686376) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 8855301932278463594524) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 882782501905465352) (lf 15101321437) (lf 15101321437)) (node (lf 141304224751857) (lf 7674737332057157451802) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1153042464040288348) (lf 1597575)) (node (lf 130304812916909) (lf 1035933476740448320) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 8486340038001930223660) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 8707502790911056789516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1216014783430647814) (lf 3416479) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 134702859460757) (lf 1144039659006836836) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785941) (lf 9372026963314640552008) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 7305577264003856629774) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 1035911486507892760) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 131953878499386) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 12013748250) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 129752305074196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87421577519247) (lf 878304193461829676) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744817) (lf 7379472340983537303592) (lf 141300197744817) (lf 141300197744817)) (node (lf 2105569) (lf 9445372551661757775880) (lf 2105569) (lf 2105569)) (node (lf 3514795) (lf 129754184122416) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 8707863116264642429008) (lf 13221601413)) (node (lf 516143) (lf 1035937874786959432) (lf 516143) (lf 516143)) (node (lf 14832738445) (lf 8855464070661142249516) (lf 14832738445) (lf 14832738445)) (node (lf 1056881) (lf 7674539165976971395084) (lf 1056881) (lf 1056881))) (node (node (lf 46731190542357) (lf 11543863340) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 1144046259834699888) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 9372081028500401651824) (lf 14430036119) (lf 14430036119)) (node (lf 2040055) (lf 120955809267726) (lf 2040055) (lf 2040055))) (node (node (lf 15944730714125) (lf 878307490923020316) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811278492) (lf 15839158380) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153061708849987774) (lf 8117459186528457113620) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1008911880251736216) (lf 1144021519279570988) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1728707) (lf 9297969753449839362088) (lf 1728707) (lf 1728707)) (node (lf 843847) (lf 7305604282303086018568) (lf 843847) (lf 843847)) (node (lf 3260687) (lf 120959567364166) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605737) (lf 1117009268907638868) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448463) (lf 8855446057362144362542) (lf 14027448463) (lf 14027448463)) (node (lf 141303419347121) (lf 7674638245168773726220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7822230218758660702340) (lf 15033524320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 139648446742556) (lf 8120705081) (lf 8120705081)) (node (lf 14295834777) (lf 1062947927477813256) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 999906878946000910) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345243) (lf 900806796221415454) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401632412) (lf 8855193845887406506012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699579551) (lf 135805525327980) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889525345) (lf 120956614574106) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1384489) (lf 1026919680415924276) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 8855401018067335692328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016361) (lf 7674638242969750470664) (lf 8121016361) (lf 8121016361)) (node (lf 3490077) (lf 990899681972944944) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 9445624781828193304636) (lf 286739)) (node (lf 1417261) (lf 1135009370007896122) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 7379481350381815316524) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441600868396) (lf 9445669789237164769288) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863656) (lf 1117015865977405536) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430150867) (lf 9298239982621621616704) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8707800028486463782924) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 878297595049787416) (lf 10268893333) (lf 10268893333)) (node (lf 1126004373065261234) (lf 136350985551916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853147) (lf 806241099852414990) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 7305604288900155785236) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 52228882882575) (lf 1008898684836642856) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 8855392004271011168284) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 8190984947447971807240) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686273) (lf 9445624763136495632410) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335443) (lf 3490121) (lf 8191291226307494019142) (lf 1335443)) (node (lf 129754989985965) (lf 1080971125838446656) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925339) (lf 9298023798844391161900) (lf 1925339) (lf 1925339)) (node (lf 9298240007367613317292) (lf 6936642381429482881036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476296319124) (lf 1135033559263707238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443416773) (lf 9150666047623862812768) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 8707529813608332689422) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501156891) (lf 1080971123154092056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977629) (lf 138551351017536) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839366271999406669852) (lf 1112518860668239898) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345000124) (lf 7674638249566820237332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671595673) (lf 954870334929666092) (lf 10671595673) (lf 10671595673)) (node (lf 12953559217) (lf 8855211866882985787432) (lf 12953559217) (lf 12953559217)) (node (lf 15772475619) (lf 6936642379230459625480) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 114361826410556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 855780697969049742) (lf 1080973874818842696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465223) (lf 9150620983040286703660) (lf 5436465223) (lf 5436465223)) (node (lf 8657969201) (lf 9445426597056309575692) (lf 8657969201) (lf 8657969201))) (node (node (lf 83417800140907063963435012) (lf 13087653934) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023615) (lf 1144052853146370172) (lf 2023615) (lf 2023615)) (node (lf 16711868629) (lf 806222407751811080) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 882802293517713422) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 1080949681804935196) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 8855139800492854706200) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701915) (lf 891811144321777712) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023841393) (lf 8191291198819703324692) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 124256760676515) (lf 1026916381881040942) (lf 124256760676515) (lf 124256760676515)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135255434215590) (lf 8707556831907562078216) (lf 135255434215590) (lf 135255434215590)) (node (lf 3375385) (lf 120960238452816) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (node (lf 11216124835161333678124) (lf 1144030866671910996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 999913480378695822) (lf 8855473078959908634670) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140753663525040) (lf 882808890453360652) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5838675991) (lf 15302418532) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 102265856147496) (lf 12416622761) (lf 12416622761)) (node (lf 16711950489) (lf 107764153155596) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 8117459183229922230286) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186381) (lf 1035914785042776094) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 8412490002516081475612) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 999907980940656710) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926621089857) (lf 7305703371390492999706) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 97318121824393) (lf 1116999922052169780) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 9298167911833444024360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584129065) (lf 882808890184925192) (lf 7584129065) (lf 7584129065)) (node (lf 3162411) (lf 8117459201921619902512) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1062958376864809030) (lf 1106053)) (node (lf 4094009357) (lf 900825483422752832) (lf 4094009357) (lf 4094009357)) (node (lf 181425459019842) (lf 6862999537914772619308) (lf 181425459019842) (lf 181425459019842)) (node (lf 139104396091627) (lf 8707863076682223829000) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988891270258692) (lf 3424633) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1532083) (lf 1144037459983581280) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 9372081002112122585152) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 9445723834631716569100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268876937) (lf 864774700667502616) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 936826793187762190) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719085) (lf 9445426601454356086804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671579279) (lf 1080971124227833896) (lf 10671579279) (lf 10671579279)) (node (lf 11806208975238779568176) (lf 9371954881531346681884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 5682236760618164142088) (lf 15101305041) (lf 15101305041)) (node (lf 9482770506747171700928) (lf 9445669799132769419290) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1089541) (lf 3244363) (lf 8707854103567829532742) (lf 1089541)) (node (lf 1062952877965025420) (lf 1135014321366990912) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432133) (lf 8855392013067104190508) (lf 14027432133) (lf 14027432133)) (node (lf 1648379043114500142) (lf 8117234002149041668108) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 1812111379) (lf 10201686040) (lf 1812111379) (lf 1812111379)) (node (lf 516119) (lf 1117024658312331376) (lf 516119) (lf 516119)) (node (lf 9003002017000365523092) (lf 9372063005305799114848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 7305604285601620901902) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 1143997877564981272) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661785629) (lf 126458065109076) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766813) (lf 1605811) (lf 139103053766813) (lf 139103053766813)) (node (lf 2089087) (lf 8117414150532183326740) (lf 2089087) (lf 2089087))) (node (node (lf 15100797081) (lf 1026927928967725100) (lf 15100797081) (lf 15100797081)) (node (lf 17248559289) (lf 8264925063722461151272) (lf 17248559289) (lf 17248559289)) (node (lf 130307497681093) (lf 8117233999950018412552) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 140750105870396) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 4764852231) (lf 4764852231)) (node (lf 855780697969049742) (lf 1135017070347386952) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989319) (lf 9372062976718496792620) (lf 6375989319) (lf 6375989319)) (node (lf 7584194609) (lf 108861046964236) (lf 7584194609) (lf 7584194609))) (node (node (lf 99516339658901) (lf 13087752250) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361316282518) (lf 98966515908636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255833) (lf 12013600776) (lf 15101255833) (lf 15101255833)) (node (lf 17249018041) (lf 8191147080333092323342) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569877) (lf 1135014318951071772) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 8855220865286147522584) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701855) (lf 1062947930162167856) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808609) (lf 8707854076080038838292) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11342766243) (lf 837768496066019380) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172895966150788) (lf 7822320299542938452008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584145509) (lf 108860778528776) (lf 7584145509) (lf 7584145509)) (node (lf 3490073) (lf 122060555403356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261111943) (lf 3260781) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783081) (lf 1035945575126450262) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 8855446060660679245876) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011597390000) (lf 936856484028481548) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10671546515) (lf 16107724912) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 125355600674856) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 1112497969007476748) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 8117504219226196017166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12684861589) (lf 1144001176099864606) (lf 12684861589) (lf 12684861589)) (node (lf 8523341883) (lf 9297933718055750565916) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051153) (lf 1112511167710609488) (lf 53332690051153) (lf 53332690051153)) (node (lf 116061638510497148122693696) (lf 7305757414586021543962) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 96768366002312) (lf 1144021519816441908) (lf 96768366002312) (lf 96768366002312)) (node (lf 4899528713) (lf 9150611973642008690728) (lf 4899528713) (lf 4899528713)) (node (lf 8121098313) (lf 936856483760046088) (lf 8121098313) (lf 8121098313)) (node (lf 3326251) (lf 8191291214212866113584) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1062963874422947920) (lf 1597573)) (node (lf 59927477755949) (lf 1008911878976176192) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 8486313016404165951532) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 882783601685544972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828892453707914) (lf 3187075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 1080989267981631588) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262509879316) (lf 9150611991234194735176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 5682263785514463297550) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393353) (lf 1008889888743620632) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 139649654702126) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 107764153221140) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 108861583835156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966579351) (lf 1144006673658003496) (lf 14966579351) (lf 14966579351)) (node (lf 11806492703664705568816) (lf 9372062967922403770396) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101305041) (lf 7305550239107557474312) (lf 15101305041) (lf 15101305041)) (node (lf 9482761497348356702400) (lf 108863462883376) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9445795924111591833670) (lf 9463472261)) (node (lf 401455) (lf 963880280748900424) (lf 401455) (lf 401455)) (node (lf 14832738501) (lf 9150593961442522431532) (lf 14832738501) (lf 14832738501)) (node (lf 925805) (lf 6493947545257412608012) (lf 925805) (lf 925805))) (node (node (lf 10403111059) (lf 10604339230) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 1135039055815114819) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 9150666050922397696102) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 103363622961166) (lf 991351) (lf 991351))) (node (node (lf 8043618172539944263818) (lf 878296495806578716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187765) (lf 138553498501216) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053717661) (lf 13960110160) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358756543) (lf 999906879348654100) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15101075613) (lf 1116999921515298860) (lf 15101075613) (lf 15101075613)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 129757741859012) (lf 84671522357256) (lf 129757741859012) (lf 129757741859012)) (node (lf 3326221) (lf 14899773534) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3211615) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 1026937272601968724) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 8412616113201252728878) (lf 6375989263) (lf 6375989263)) (node (lf 8657969201) (lf 129751768203276) (lf 8657969201) (lf 8657969201))) (node (node (lf 117110136348821) (lf 13423370312) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 123155772080156) (lf 3825639449) (lf 3825639449)) (node (lf 15101239497) (lf 891811141637423112) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 8117414147233648443406) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020038606860) (lf 878296495940796446) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139100905906333) (lf 6346391615862070296604) (lf 139100905906333) (lf 139100905906333)) (node (lf 105784551419033653416149022) (lf 114362363281459) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023611969) (lf 103364428267546) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11745419427) (lf 900818890849321012) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 8855337967672552390696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098343) (lf 129751499767816) (lf 8121098343) (lf 8121098343)) (node (lf 3244315) (lf 140752387571806) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900803497552822404) (lf 3211631) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030833321) (lf 1144031962425442390) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966728) (lf 8855473085556978401338) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007267) (lf 1153029266142658572) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 16913031292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 138549740404776) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 990868891822161932) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 8707854072781503954958) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832607389) (lf 878300894658461736) (lf 14832607389) (lf 14832607389)) (node (lf 12953575611) (lf 9297969746852769595420) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348688) (lf 5460866824533992112136) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 990899680496549914) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3959808045) (lf 954865384912748602) (lf 3959808045) (lf 3959808045)) (node (lf 13490512069) (lf 9371981909726180720680) (lf 13490512069) (lf 13490512069)) (node (lf 15906726115) (lf 1153029265874223112) (lf 15906726115) (lf 15906726115)) (node (lf 3326257) (lf 990899682778251324) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p31143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a401083e9057e0af416e82910d8a03bc3d38a3d143201bc48e810b0f9e1eac40482b906e60db41b88a6d13fe25a42b289618de21d1248ec1d30ba6298a3d3c0ef05820af416e86c5011a022c35480cb21ee28543d38591035a259c1b881e985ba0a440f4907d054524463d5880905711e9e07782c1057a1b14046808b021236546d487cf0f56213c830854d031a06b44b342558d8e230c210802d0052008400c82550db20bf417987a709c2135427580e707a2296c4f0891d147e020c53e47a78d8e095436c82f7057a1e9c26c896e8f4f1b1c12a86d90f4e0bf417b82bd1186008400c80831222133c4b749118d8e1b6417982fd084200b4014801901ce0f4448889e314ba247c53e8a4092231b1c36c82fd09ea0bcc17b82c1057a0234045897514ea276c488875f01da27d486a896094eb0064210802d07a200a436386d905e60bf407382f714ea286448b8a1514fb032c87b4a758032108401683d100521b1c36c82f305fa039c16082bd011a022c3af8a7501da29f44b490d514d929f606590bf21ee29624bac0290032039c2188421011a022c867854101da246c50e80cb14fa28d44ba875f035a159c5674a7d8ed6149453e8a14943b29a43b58a18923727c43b589da84ab230c35686b104aa27844f384d90bea277a12ac6b100321ab435786ab118610c421080290042287426c84d509ba020c2a080e704aa246c52fca5f0bea28f253ec06f1b6d246e53e89230bea246a53ec0cb1e4636ac292806f14a929c649b875112652876355867d0d8e230c53e8cd314e21dac3a88a1d14fe43161c2874299a71abc52d86b1003200a401084ef09d6039c48e8083147e032c0378daa8f4f1b1c15e82f70f4e133c270896f943a29c43b5875f14fa42fc53f47a792de0bdc15e86c70f4e296c50c84d514ba1dac3af8a69217e29b24b7c2f305ee0af436389db13c213544f1876b0ebe27c4493d0bf13e91e9e014801905e60bf407382f711860084354892714ea032c3d384d90106431466947a785220b6450e87a712dd272640187a50fa2041a493c2f7057e0af4461808b124e28744b790f103a209644e449279186249c00c86d505ee108401684d907a243cc50a85f5144643e62d585c0a1e7230c49382bf0d8e43cc87ac68b0b9d27f63b5875f0fae1bac567492793fa00a400c82f305fa039c16082bd011a022c87a81ad124d43ce15e82bb011a0c5426a88c314ea032c35482d9057e022c87987d7140a43c40e8825913951f5e148875f14221e9e08383190fae0a843d38804a1e70af4363874294eb0bf417b82bd0d8e245c48e84d51407247c867875f217e24da4fec1d321e643c44fe896f857a0aec0468a03062a1bc43758a7f0ea629f2493c0210032249c53a896f019613640418a4700de436a87ac02900320bcc17e80e7084200b401090f5124e29d406584d901060f4452390f780de36c287ac1d321e643c44fe82bd057610c4214808d14060c5437885910ad127f615e82bb011a136426a85e9148227f43af83150de22962879c2f7143a13642f48a14a1e31aa414882d906da0c6415c88090f56200414f50ef83c6174a876c7d31132206a875c6ab0db143a61c286e521cf437c3a250e591c222dc01480191176038c06385910372436c45f50e38d1e0b5a870c6e50d2d437e2188429036a15aa86ec6bb055d436e046808b1b2a36e40c68da8a1b31b241c7874684ab108400c802d07a6247c12a8a40a1af1e9c3eb50d58ace06b282dc29720b5434e14b86c90de21a5a868c29505550abe14a82aea19f247c499876b122d433608e8082a0b71bc482d50cb811243267d390c784363942862c06f11b9430e10d860ea18322ac42750bf8dca1d0a12ac06f1ba9094e12982cb04a92f262cd811b02f207325e1c50f02790aa614a82a88e6b1cd433e873096c32d845e18323179142f614b86eb062542ee34585bca1730a5c18650b78d6a1cca83dc36f073e0ae483d88168b871b2c0f085b10b9d16fe2df867f0b852f4e5ea8bcf0eae2f4a85acc8b19661dbc65b50b3857a0b2c0fc4cc3991a330c3a98cc4a16305f4023809aa15f05d40448045013542b626183e8a1570b2c1dd50a9888e01140c1809aa0af011c82b50a79132202a1f5c3c507d54296044804708860272851c2f505f2072a0fec1dd0ba507de0fb82bf03f902c604580b0a143078c2d585cea13f024c84ec26d21371edc45087faa133022c05780b1010201fc07d838d05f24172842c3f72109419e04490668fdf227c3f7509783d609b284ac53121271eec848c88510ad1e863d087f4a11f045c070508d8cd212123f8c8a10fe1422e12180a6a113029c835d06b0fe1421e2338482a10b014403a5083847e081a840c2f903e9208e44f8822a0ff1914306507d8572200483dc8ab101141e63f7889f0f6941de02b80a69863171c618505f87221b9482f50758f6a41ce44f87c0a0e3044c16b506f913e1f6a836c7dd20d722843e1506990f2218c3de5067887a0272832c4670161122620f84270901121e24384190911418e15a82b7073521ae436886aa0c3122c25d505f8d9215943be8744a0bb1b2c0ee82d6a0b70e2c18a505987161bc4188505788860f4a82ac371073d414e8298cbf0bde2ff2829c5d70bba3002828c5d70bb63292827c1dd0b9d413626480f509f90e6616d83190731) (ReplayFast.packedGroup 6 0x71c49d89410ee224f451c4941805624ec54b893d8d92269249dc7570eb2287a12ec02b06aa0ebc1d1825d13661d5c48589c484bb00ac12e875713fe263a12ed0cb1276097404585f30b7e094c4e7493b933e242e3648742866f242c49e89c1066e1e9452187631286266c29f8941148e24ea4a1c08912da25047cd82131ca51e9604682970f492506046853f217a250c4eb8940866f242c49e808d074a42e44fe853f138222ec523833713af0c9c4eb4a5b8dca1cb2523c08d01123c6c7af81471ca5290e4c7891f140a278c1908f1b12da031429f894a927b279c29f81c7127a287c3ac8a97143b1b2437289a587221d0a49ec76d0eae1dc451c898314561b94396861d0be6288a485c8e7086210843b68763129e270449e81450a8e242c46389a1850223ca485c08d217a285448589a5134203141918f1a942b022411649c981122b0c51f89c4927b287449e49c1852a0bb4156494f942a272249ec089138214fc4a7893d147f188411949c1811208b44e04a1d943a14fc4e08281157928764a78281127928563b687570ee228e44d48a2b0dca18843964943866e0c844a14a0393521dc44d949ff8be616fc54049fd92da27c64c78763133527ae4b4889493cf27245488765143d27263b18771146925b62f385f312da1d8c54090f9150925b655190f9155d15fe3ec857f0f5221ba493c6c921d1246e359861d0b761a2c395430387220c0a47ccf0b029e3cda446c6b70e5d207e3d4881e9013046c0714803828e3a4a3e9c12100f91f462cb85428f5743b408547a791321f4a3d2c37f06190c0e046808b01f6435212ac2ed0d7a0a5412a402b805623e212ac351055500ae015825511860c0c14e89e30d8e1e9436c82bd05ee276c48d875f124d1e96363867d0d56246c4f88751218a27d2181c29d097210a4016802109d60fa44ef85e913d60c0c2fa89e686071b1c3568a3d057e1b6214ec6c70d620bcc36c402b84aa12e436388c30852108401680290042006414e802b0db219fc35686af07ae0c0c27784eb01ce020c1f48a5f0f4a248c53e8a428f4b17d42ee85cd148d0c0e363802b0db21ab435786ab0d3219f4461825506061e943d38a690ea2431453647a791860954363802b0db21a6435686ab0d5e1e94181867d0f4e2a8c3a890c5154d1e9e21084310a8212e436385f50f4e13c452a875114b20e1487347a785ba0a74014801901ce1e9c8628a708f4f0a4436280ef01960a8c79188010af21eac40447a5884200b400c83d7053a00a452e8a810bea290427880e7123e032c78e430385ba0a4418187a714ba2a045488331053e200c3d287d10bea290427890cf01de1f5e06581068f4f0c0c16e876b143a2a8c3d390cf09e217d452a47a7852203bc06589c90545127e45387d0860710842188541005a00641eb8a19143e28d417ec5251f7900ae46182dd053a095436286c70052006415d82bd05ee1b5417e87a709d61394073849f0056286450f89170d52032c07787d713f2223451c83030dca1d142a69061109e1eac3e78106860728643548a1f086210840468541146a1494789830303d12236362837703d11f5e04683150dd61bc451a8751147100ae25c802d005210c424c82bd05761b1450180ef0056297435480cb111a1a2c3eb8a050dd6434c5488753152d1f5e35486c50fad22360468315140a1f5e1b681e888671eac4468678805703bc15f82bd05760b7436284b9011a1d7c0158433062a1f5c4f08a6c8faf03bc36286a90196041c3eb87cf0e8a1eac2a68809909e4182219c0ef0d8a1a2c21985d10916032c1ec8107097a074e86087ce80571d7c01680290862126416e802b0d1610cc35480cb03a6434c4fe4433943a1b9453641d38ed60b7414886a90196041c3eb87cf0dca1eac5578a0f1012074c51f402b885200b401083ef005210c424c8433011a00ac18a86970b661dac036896d141e28741b686a9019607a24b6c429084227fc4b6872c93ff10a4210891d0e5625b62db861d090a104248ec4310842247224fc255097200b401484310f4e139424c84eb05fa1b5417b82bb11860b74363843308521084015802112da0fbc50a849f219e247c3b9875f125624dc37286970b661874395872d123b05fc2a1449f857e0af415d82dd05221b1404680ef093e297448e8a1d0ebe042c53687cf0dca1eac18a880913fe28fe1b682b8893f03bc14886c5011a122c35480cb02121f3c3e887ab0f4a213c401884b20c20a8424f8317063215e485c8a04942b1b1450c8a1f122e122c35480cb01de04243e787d10f561e94427884b20c215e424f496d8f4e139427582fd05ee0afc12a86c712da101c2e9497592d21f424b6c4b90052006414e80e705820af44ba8a0312da278615f82bd21ea1d0a4b6c431085202340458569035a28543af8a5d13c225b250aca6d12ee278606590da92eb00a400c829d01ce286448b80cb1b551e9e17b82bf057a095425c86c7118610a4016802107d21e9c27089750bd227845138a3d0bea288a4f0c429004200b41f482bf13c2285451e8a850ebe2aca51ec5ab0ba128562fa8aa70ebe2a024f0c2bf057a174c542876b217e2aba4baca1514821dac3af8a55217e29623d3c2550972008400c82fd01060bdc461829d0d8e00a407384f50f4e22da4b7c81912d3229c40147a78032108401683d10972)) (q (ReplayFast.packedGroup 6 0x68416b499b90c621e22b8c443014115b62b884250ad92586364838b12c11d163648744931f0d2c375872c9313010c20683d481af0a5406b82f105590c3614b830c922f245c5188ac90ed22ada3cbc79709c21e6a3e0c7c1113e1eb24c1c11b0399260616082bd035925f62c58546907b20f420b497788ee25be3df8815109125b62cd8546861b0e2418648a98f7201d43d8c8910f611cc639888a892cf1f0c4aec8a110e525664b782a092ab13ec27a8781060b1abc18142938526049c182494f85260c124a5c8ab11512526283818d0259250e05b812c9283208c438493b816e024449bc12d126741bc3da4927877a116c02b83e1014a247e41388910f8924760bf85469237217444f883e920f047403f490181960a82407c8ab101d23f615e83429013076412782bd03e917460a78f0c805307742e840198052006440448e18042006446ec12100fd236636390ea91a310a421088c3881e120245fc4c30ad522ee09081c6916f103c0fd484f89461a5a403c38f0fd7076412c47a58d1a1cba155c29505de1adc155474382f2150a36cc6c705f643aa1a2c2cb057a07ea1a1c2cb03e90c0e36382fb0db1095636386d88373046c07041b581b6150a016c731109d00ae0168255005606d40dc86e50606263c36485e70be62a141a18a80860700ac3b881b504aa00b40dc86e5123907a60c882b9214e1faa0dcc93b123d06d60dc811b005a0954015893d037606d43a183451176201c08d84310842134426d854303d20c0a3a1c1b9037600b412a802b086210843d28907124e0e1437284d10e86150c39747a5837200b412a802b0f4a201e49388e70eae24023d2c1b90376046c12a8431084213442a187a4860702344c7898912fa257418189808f4b02340448a470f4a05240a987a982ae3922016c255037200ac4f389f112820e14016874312d900b61c286c9005a437c3a3402d884200b400c84d109b60f423a1c6c90cfa1d0a19bc7a9100d0a8614882a084ab06e427682550055097636486e50e81095646181e98bfa23720dcc02b04ba0cdc0f488b703721d3447e41b984aa267c56787651472246c53681b9018e06fc4ac41b9837e29b4567843108420234045854912b214ac7898eab0b2206e47aa818d12ed22de015833703d209740148019116e267c56787651472246c45f48b7805607a412e87590e9a28d40148019116e22fe0df80e2916f266c26f85fd14a90956499874d126d07a645b825d11b206fc19b802b0d7e238412a893d0372234434f88c31176240445f80c506fa07a212ac25d11b206fc014801901c2236412e8029003206fc12a80e291c3236412e80210032238424d81bf00fa439249ec29506a20bb435b82ac91c3230c12e88d90056008400c807d037206fc2c880290bfa238426f825513be259c4a480e1018a436a46cc337005623643ac890092571b2c51e491b89be17f452c433784ba0cdc37286c90b221d02398c8ab11250cde3988336922f245c3b287611455245e55e876f14690cde47e825d00561d944c186c9122e179c3458a270b9e0b2c19b473184ba0e1436483378b221d1a193c2ed07750976473832700561db43ab825d0e620cdc49e89c506aa2722463c6210e691cc6015876311fa231c12e4303819a149c0938f1284bb00ac3b887570eda0c9c12e86cf13ce26a45158a390c421b94398872b06be1ad427b8303038d0c9e01583271276246c48fca390ee22a5a48dc02b064e279c12e86cf123e263c50f876f151217f42f9894314822a0427b83cd1235248e40d88979132225a48fc02b13ce1b943b8891d9306245e36485e70be6289c51183438b56173c1658742864f09740158327123a252c3b18923123e24ac4ea8327122e25541a181ff141d252e015891d128227c436785fd0be6250c5208a8109ee1ae41e6896c92470cfc49149438d9217f42f385f314822a1454085ab07ca17324a0c93d152e1d34548493d8ec61d5c5674923923e248c3b18a0f125607fc4ea492b811609ec1294923811628141d781ff04a6272a48fc91f15121d8c55e491f8ec21db45484917828a0c9c1078369122e0dfc36486f10e852476015825d064e0d5c1a888c7122f006401480e1120e24743ab891f122e278a48ec93713ea245e06287a4920f252c3ab89588f4b02340448f231e12053c716432791ce1d8c3ab87a5064e283c50888c7870a2352193c8e70ec61d5c4638327070a23f446ac6c9217d0c9e046808912b20c9c7d88f5f029e394a463c901011202340c488fd00520064372872f0d6a1adc07343218d661cba12ec431084209742a1817906410cde3b6875715860a044e2432180561b3c12e84f7084210c42a0854306420cdc46a88e70eda231c4d08a1491ab24ec46a8a970606072a46ac0890ee2253c4d4872304690cde1ab835f14050c86015825d064107a607681e886430c843ab88e6864310842188541123a239c04690bd0eda1dc419b867d0dca24dc51c8a11138227d41908922866f023485e83370e46235448b82b1852a0ac246ac9071382023485e892311a20c8446a49239e36238406588d0920f241c495861d12450cde04690bd0e5a1adc3598337120e248e2f98922866f24f44c0897d066e262249ec5f311d9245e50c891713f2276c19bc0cb06423c6a12ec02b095a12a4255833702fe27f438a872904ba) (ReplayFast.packedGroup 6 0x2abc2308edc955f0884557845d20152abe045844d034628f40598ac91be129f63fa87db089a27f45404943804e10d243cc52f10e7215442047fd90e6228442047f58fb6114c80347db819e21e43ed84610ff91f6e3ed80cf10f21fd44a18a7d0e0e168c81f4a7d9286168c81c47f5819e21e43ed844d0fea10f42408a7d0812405a53ec7070812404a3fac0cf10f21fd422e8aae8feb033c43c87f519a629f4045844d034628f40598ac91c0d371e08081ca99a7033c43c870719a6117481a4cd3819e21e438387f514fa022c22681a3147a02cc7018ac98472271243cc87915921f6a567c4a90a812b262268a810812117480a487990f2033c3ed86f90b1210e428485410952118477047cd91221f32561c0b702612af60ec825090f311343ed80cf0df2162421c85090a8214242c481a30ad61334540430f852e0c3a3edc0cf04b61f6c22988791567111c5344aafa06a1c1c81d4aa380b202c24bec50912f92a5e02c803f010129d62cc85468fb7033c3ed845310f129761fc8a5c92871c04381903690f340c4383902c8ffb3bcc3838eee8feb3a1c3838e828fb729f40678a9715862a8c8188e81205e117c3ed8eec8fe7291c18087f30fc204ba3edc7012066168437c844d1566143c7c39011029a29c43de87b50f6e218c44f88a110f21ff43fa87db0f5e183455785b514ea062c4a18f4502f212d42a54a758856022c2d08d691ad628f405a8e01002e0134031806100720f5c1e989d70a6a0fc453a81c695671be420985470a8205140bc816709362af2551ca7d0df21144742903b0e0240f42d08ab30a1e2a8c7c580950f6a227c3ed8ac91e9205e4256854a9593104c05b830102612ace37c84130a8e15040a2817902ce126c04a8f4915663e2a561ca7d0df2104c284858b0a8e15040a2817902ce126c2298e81157b3d147c38095156700f405b87b50f72227c44887db0f9a04c419280d2955f08e4137831f04112a5e21f845320212a46267879895130f0c021840d07a5212e229845d205d127e24f884a950b08543074a69811229a2540c4390b3e120253fc1eb1bad033e06784611d8529a60be8a8894c700c421a4a5f8872167c4614a5584662dca520c6eb061d28d621a8a2787921a5a511c23d04dd27f62048ffc90eb15e4298485793ae072a067c08b08a6096c51180cf200e10f454b80cf1446114c803843d215e3cd480688570316065c7bb894314821f94307881510f5215e045844d015e005c833820f0c1e21cc45087fb14bd033e511808b08a6096c22680cf028a2a440458857032e3e1c0a88149205a42a47a24857828a022c52c80af205a008c00b815101363e1c20e813c819f033c0d1885708ba289a42bca2308a629fc067818b0346065c42b843d0116113443988a10ff627f443a8059007e02c404d8239035e298c13649fd887a022c3a5839504de08e483280171462026c39a81b1165d21d622e88749287104c4a1487590e622843d78871113e1f6c22684131f16381481e8a69025a16a400180091501215e209903113fa3e1a067c453144629fc045844d082628d452c80af0166005c11c80cf087a026c0ba816310ae183c7c68f4b016e29543fa830110c61f8c0984857882621cc43b88a1110a1fec42b826f072a21d42ba85a90a6240e243ac44d10ea1202534c1eb1c0921d643988a10ff609b40f584091be9033e2268a59146a29fc209903114d23804816860f072621c443a8877113e224444287db0f9a215c29885750392072c0ba816302023d147c380b7007604c418c80ce9447114c511900d1ce2401c1108a39139637c401b803d00b23ff479a840b120d288e2298a7d150a2abc5118197156639147c68a391396054c6e380371e1e016408b807f08163dea559c14d1cad2a8e742814d1f15288e2298a7d150a05145118aa2955f11347408aaf029a28f40cb8f86944729f4045844d0346288c51e88a10ff62abc2c980b3039208e41c9826e955f40c47408a391c012a9e1198b0c9547113451e845d20763a1451c8e04952f05145444a91887a2a26117809e94d329fc045844d14d240c2542ca7d150a29f443c88630f7a025472b4a858c1e3f2a52fc08b146a02cc52f8df0950301d41f8848094ff087c7e54a698c1e02cc534887294fb087c10e8e868f7f20543df4a75820201ca538c14d012929b6254854293fb27f43074a69914208e43fd826e93fb27f4438485591422152531c1e700f9297e11c909694bb07ac03a4a59811628c400b80ae94ab08e4523c3010411290e284856e9483084410a900c946b022451a4a3d811628d251cc0391395288e045844d144628d602c80ae944f40ec513900a9463111c0458a2b82fa026a513c21f0c1d288e3db88730c1e381c7438a1f8072024a50cc9a9108d285636686c90ad1284616386930b9d283e36486d713c128160bf81cc9407051c4a1493b828e24ea4ffc03900e91f8644287e093fb227c3ed8301025d1c3e387871b0d2d27e636b84fa9397272c04949f5823627c625880e293bf1c1c4ef49e7823612c405d804901c5278e2108419015d277e11181590c1e41a404a49db933621624ebc3a9076e0b5a4eac29b053200d24e7c091139741a430749c983d62bc24e2c03903d6427a4e0c1e704e126ce36986969353218c3fe49a5876e1e7a4d0c049087e12d41e8499f833a))) (q (q (ReplayFast.packedGroup 6 0x84c50f507da0fa287a4fac04913e946960c680a4a3470f4c1e884350b6e16e424885130d2d468617d81f4a2d7010c8b5519f881a01fa8cec63710fe22043f888272106466e00583e0a33301640d781a1033a24dc03e48a58f7a1ed43d09073114941e683c9082a32f010c090916aa32b227c8c9c7c30f6e02528c8c2292149463e3da8096a31b169c3cf879d0dca1d228c5c38b0de21d228c4c23f230f192c4e251858b56173a8c1c46121b5448e22c9122a30310642138628a2ff08e41364aeb83ee2baa8bec0af00c20b5a8bdc4b107ad44f6230913ca2f31f8420b517788da15ba8bac6010bfe41c625284af0d2d047e08f9070a2e71efc048517180be101c040516f808612c48ad516d90461eb2249c493018145ae200805f00fd45a61ff9056a2cf02dc0a5812ca2cb41cc0525163902a25b28b0c17d088e027a8afc02300fd457635c85bca2b710341e8515980be00d28abc6ff0cb6183a8a9c21522a5455626183e69b8f0e4c6e35153847a45443e180a6a2a31fc411e8833229f004c1035089802a20f2520c23d211229028a6c1cb020203428a5c419013545260908084a28f1e8c4385145802e02ba8a0d141040d450e2d381c8a2831fdc41e513f8886011c04d513d809e422a89dc3b9039544e60b09118a26f16442b55135849a0c3a899c46b00ca08e405a513182aa00f404b504d82c24132897c6ad225b16ac2de4113822624da895c8870c6d449e8378505224e04b2894d06f0a0a04c4893c0110f4544962828ac2a247171c1f0512187c2447e31b911d910e20a288dc2ff0415446605d813ca1e30e9487851178072024288ac43f009212d41eb51138a0e223a888c04f014904661108a1e821f043c08c82d6a1bf0ee40e450db809e42b612480a6a133013c0535061847e304a828c46b00ca02d2826c0bb01c529f60498001014d290611e8208801306344a48009014927861218638926f07bc0f882d6916b11ac03280ae91570ed453e48a7809e1ed483980a6914b029c0058206914310fc877489f847a41da44cc05921312246366904c911f00f449b488b889e437a43ec44f21b5021e227808690db1b244f046c588d242b225dc6c50975218e36290608da31afc36844bd8d8a12f239dc6c10e750f8e1de83e287bb0ef41ee43e1877a0f82410c5d920a10a7e148829e85470a4415143df877a0f7a1ccc36d0731205614b8a408fb320843ec42b991320ae200ac81500291fde40a87f68fcb20543f247cb902a1f2a419c8a1106520be436882e8fcf21b43f3482d911620b242ec8a711491fa645587e89077218c45a48279122209a3d1c89f0f4520e644f887c906f227c42e4679911e19e220bc839082d20d641b8416906720d420b480b9076105a3d1c833082d0ae640582b8802b1e8c00a510f82c6026c20e813ca0ef116c83b50ef80860f4a4c4c3c3131123462d288d08ae302242b840298d9600a2850c6cb21dd2f0e0468bc2a0cb1b2c85041fd8d9607f209fc08d027d04ee046813a828302340a04143811a050a1f7c3c507dd0f9e1e283e6815b022c05640b5811602d23a0c6c90e810c5614b831486270a5c18947498d921d2209ec08d027912661e38498813f022404f40a18112028204cc08901310f461e183d08e8f1b243a340c185360302156c2950559175636585d48b9b1b2c2e6504f8d96413a2e7c6cb0b9d174e36585d287db0f141f643e9878a0fa22d9c3c90b650f3e1e183ce87af0f0c1eb43d587860f521e9c3c307a5073e14c81ce8167022c05940af811602ba508c08b20c90276044809c8137022404d44c98d9a1322344c689142144362338a3c80571d2c01550a9811242a282bc3c320ad221631c8561110621864428860926f051c05b8937012d442e02f811700824426203807ea20f166c53650bf8a1a42fa4d0c3c507fe2682882c1f103de06640ca82d694db10fc53651038a12162c880c469117d43de08b8df103e207bc4cf90f7038543fe20c84250a8543f604581971786072401180bf074a0ed405690fb84960b5a443c863110d43e639c8638a1ef267c04583a504ee0b5c03080aca1eb04840e650f3808610fc1e184a9081a0f42878c3b521d7016c87550ed8436024a875c05d05ad28ae0448447145543a637c85b50c25439e10d8096a1cb0224223817d007e026a86fc03921bd1ece40a87b2a1bf437c04350b1887e022485850df90821edc04850db87e611e2043c3f508f102160428017010d435621c859d0909433e38385308fe701444ff433d8fe6099419e47f388261fca865c6b30e654316248851aa17f142c34b484b88b2212a853c209213f1e843f1480d8572208440647dd91421f7284bc3c3086e0f4283ec7af0f6f22843db5059878e10d281ec58d08fd40167ff86ff2009204e01c8812a01f0a5c82c500d944228ec3ab8a32a01714242a1500785ea073279bc7070c1d09c601c81eb0126426c1384c07980e2fbc3ab8c0a9e6b0e3c1284f0ba13609ba780c7351c0308cc6294df180b2010403e4311852e0e241884cd3852e0c42564c7010e0e3c02557c121039529f609181ca819f116406747ff902a1ffa4fec48f0d2d204e0f59084867b104c19e47f582621fb6007820a8fb721b43f6433d867a04bc8378812819f113406787db201a1fd453e90090dfe403c2d48aaf1ce210f44fe8480955f) (ReplayFast.packedGroup 6 0xfcc1fc8df4a59f115423c52cda59e4b32971c1eb1bbd394e110821f1ca54b862fc85e319454b7e2f085f70bf62ff296ec44f08f14b6e0278074a5b3019c1f552d787f2013c93a52d584de48e483b52d3a3964b468368948a59f4b3c96885fb0bda2fda968d2cf180217d465e52cf8bee17f42f88bf4a59b4b349678c9d0be63292967c5ef0bf2327a966cbdf17c217ac5ed52cb8cc221f2964c01b002e03fa1f2c4c907ca13f2963c4530f454b1632e847a8ac7062c25c8562a5870884322860ea58300fc03f52bf82aa452c849852ea57b1414298454b899e0fa22a2c545083a152a95dc38d04a14ae621e809aa56f01fc04081d921014ad601f862ea567086c4e752b188ce1202957c7390ac14ab60c38225013d4aae00d809aa5530be40fc52a782ce2f0a952c515033615aa951c0430802226287cc45d21f1459e2829166a543169c1d981cca53f06940e5529d832e02ba94dc96f08f5483e3de87c901260004052514b807a055404843df80a20f7a551c03f22962a8a317c449241d189e313841f0c5d4a660f185cea52f07640fa52958216160c949c7d910dd1ba628a813e8dcf1b9c3748434a52317042de91e380920ffc8f1528f834202ca946c23f04114a2e223817d0a851df6372877d0e554a2621c859f09094a1e371894ea50b019423580b0a5071a8c172833112014a0602f83e909ae01fa93fc373073549f61b8839aa4f710dc87740d786ba035a3ebc0ed0fad0c4609b8310a4f349e45f08bdd0bb22f6a93cd2790be6179c64d52799946177464f491b88a211d448d855ca4ef1d9417386d11247248c1cd527588aa11e442480a6a4e71b943a248758a0221d2919c18d0a0e48cc0525271a17e1c442a0526f88a6192423c5221877a4882936c84920ed49ae2bb8474a4d301448918649249e021a933c3910e9149962be864d08e9494e2cc9252a4c709243e19076a4ab058c92a52618f4621c4307525f8346072a87ec16721f949760b3850f0a85496e02281830141496625184ab238544660b49118a4af05f48e741158246045416b52558336071288dc7f10f6e086c419809309fe001488d814082531fc43db821b106602540498129000a082a928c16103364462926c1970389470631786290dce47028dfc515237d492e23681a3015d49260cd81c8a0eb41d48c144bb87720a3a0f6c1ed215e12ea424c7cb109148f63d1883e89773eb425d8dd2a4434884891488b8f66212225dcfaf082207b41f884bb1e363e6c01d91911f6a1ebe32a8051089e21f4420883f1086257441187b10c1a48f41f044bb882207b410790a4891b113c925888a83db104492683f11ca63ebc6e984531f5a00e41de81ed24921ebc3dc8843012211dc928883283db01441de80390186222c43e8145107e210c41187b107be1fcc03981ed01de041c3e790c10f4613fc2469107097614047d852538e3a1502924c44f249149162278039248a47143d7524da49a394a927c827108549367d6841107e2493c6e98faf089e00e43d787b70122493478d814702aa3ec42878f5ea49301443d88827249149462ba814509fe14845368fb08f5f01443d788252491493e6e98faf089e0ef4445887d108220cc20884ff249b05148838fb102aa3c6a925c05101221ed43dc88230f6249261f085e30fe5491e4ae860ca48b00e443e924392de024a920c8250a0a20ca8bbc1a322ed48fe01e8092a47b1774842523b84da02a491cd0730ff148de005921aa46b008c0414a41842a116c52052338f9620f2918c6bb21a144ae895880aa45f45e40984cd38dd6334a6f8c11d1be148b641e87e50fee4852915c44322dd48a622c8832a44f1f743f89215a42a04b2912c5130a22482a911c05708b60292910c8271069487e14e84f6a40312c4900521d848602a290dc215040d475e0a091d702794866203889988d6017c1f5889907d1485e02f83c5080e1b1290ac00f040d484e230908aa423092483b46f18a12130c37884350b5e0fba378c4c30b9e0fba1c5c6f10716242a907c2290139483603485cf07cd145e28c8517241716dc2dc86968f5b1eb44119122a4131f0c4ae907ea40f18dc902c8870f91480e254920187fe0f428ffc5870a8147de02183c3088243bc1e885b722ea47dc8384a358a1211142c385430a8e12ac2518711238628d28fec45d0f4543ee05790fb016147ee0059082a3f3161c2a150fb871a43ea8fbc519086947d605d8140a3e71edc88b51f18a1210d28f7c507025947b62cc8540a3d7018403182d6a3d3470c21a51e7888245ba8f2c04923c7110425883d0a3c3062c05250cd808243328efc06905ad477605d8041095a047407151db814a41d404851d98a9205048ebc389102947560278072a3a715e429651d1807e026a8e7c4490452027a8e6c18d111d472e22f818d0151472607086bd01c5471e0d1846d147947163db8092a38718048e0c5ff0d2d46d611e91b520ed46fe0cd813ca37b02dc0a38948a377084c50f87bf107946e685f86970c0210d242fc83310bd469e1e184410869204e8d3881293e301244f851b789d207328d2c45f234903ae22d85c704920f8448f907681cb03ac00d80e4a36b1f0c8d9c7b72363084c04951af824607328d6c1970169469e3d787b7234d41663918711217e416434b51ab832e44e28d4c387102941f683e8812a34f)) (q (ReplayFast.packedGroup 6 0x47c49b8084a887066c28a816502795106115809ca87f102c21b9310a57f140495f535588724d52a0ac43b282950f688692bb26f150ee23183e8a87300fc46ec05911b950de05b824325a550d611790a4a867016c99384faa3f747ec9095237907e41cc42087f1047a48dc8455431827a476621280aea2331174895508d8876423223bc4510aee11da451c43311461c22513c3c7144d060e22381830176143c8ec9118a85f0fe459a542d88c60ff4241542b8812415aa14c0650d89509e22994258c8611e2a11c4cb07cd50861de850108ae1e8a89ac519016644d49fd541f87ee4882a0ec5b5079d45ee024917aa4a31454928541b8a1e059c88354198a0214caa0bc463090550563348482a827010c20083d0a40710fc9015411808e12a4995540f898613d2a06c45f0149502e02280a0a813119424254078b4a121a8fec50123f950161f99122a8070fdc89154018c7e183243ec65510f94f5612193d4a7ff02dc9ea51a9869646a29fec449014148be180922ea7f702ec09d53f98e8e25841c2836685431a9c15053f78aaa04329fac2eb18714fce03681f8a7e3169c3cc527d81f606b23d5c0ed05ca1eac93e53ef8b4a12129f6c4e901c14fae17693e98d6e4342999c69f26654f9e36f894e8dbb1b7439d53e5870e0c529f1c7ef04114e8623093a0a4ef1a6c93b53e18e1e1e629efc38f24e54dae282936b126602529eec7210a8d1b8e371873a85730bbc86e405580a6015415c50898cce1c7c3154201840242228cac00d014d443e109919491cf23ac473803493c7065c0b1910f0136008c4f153db8806121a84dc26f2136025a483c041120d4f6639f81a50add4f5e3568302a7ab06344a4906d25d106562828301032a427c94641dd83ba07d29e9c23d24d91dde1ca87030eed4f4690b9016a6db00fc9b6526da4da21f29e7c26d05c609ba9e6c17101414f2e10e8159012946ce8d98840a7931c845489304a6ff115402781eb26fd4f1e3938696a783142423293c0a78b15f49b453c380ca00d29e0c5890add48e689e82432471444622f9110a77f08f49ded08b247348e413653bb8b3607329dcd073107e4ede1fc8478a76b10f485753b380c609429c0c05107ea4e029d8c43d26214e069c08086a75711b49d553af8f1e07329d6d0251e82459c7c153ab834629629d4c23d04d94e9e0e78034a74b211c9d1c8870c6945562349154a7434e3c053531f89864c7a9cfc05722454e7602c8aa3035e02b2894c30122514e6e282819490e721cc29853998a92137c2a35397a47a11d29cac24d02294e4e027803908f2210441f88430f6e41cc3d89117014a01cc0a2818b0202071a801ce7d042e400a9c8d075143d4e3e3e48639910e18e29c6c0250b860faa88fc459223e0f829c5c82b0f96029a9c4c463080a4e1e02f83eaa70b16ac2e6535388c64d4a9c1c455009e11e49c0c88b00e94dfe1fc937d88f2222c4ff537b883202729bcc0591421421601f90668f5b01441fb87ad21094dde02c81f103de267c05653758f861edc8a54a05875e28129b9c4150022065418087e326e31e84105536f82f6089404c41958602054409840bf817e065409e536d82f602629b5c14f0259424e8498094910b02bc058818b047222129b4d29b22954d9e0d988b4a6cb15dc228847aa6c7010c1ea53618e0e273a9afc4530c8611ea531c08d0a320c2c5314aaf8b4a2aba9aec45308f14d6e456873aa6b308641808417882e202c3f087a10fe94cf6224822b013d4c462c69310a503103c01f846325024cf28adc03f0886456a9abc4a925e14d56231859726a7100c24043e180a20f829a8c6f90c154d3e2c48480a69b0884049534b815e072c030806313ad4d262d18486a68f19fc25b5345a0ca0f3a9a1c5a509014d060cb88b4a67f10dc1fe83d0a67b10f42028480a2e714c48b9885aa6771a4433f933b086e12da99dc6910cfe16ac1e984b6a673107424046c5878a0ffc3625337878a1b1299ac71f0c4d494e222925290c7068c45a410d81e2218a082c10d056a0412999c2e10da1477e21e91d080cf019c8ef533181ca4cbe358932d85e64342995c44307a14ca600487b4a64f118c23284c8a64b06ac0a153238e7218d2990c509220d4c7e28484690ad14c760a68008a637011c1eb5319823a13f298bc403098613ca4bbc97701214c56032846b07d1298e5318140a6270ffc1e7531188ca1202987c45313d7194423c42a393d60a8a980c0cb00e54be602183d6a223063488852f782a60242978c43f079d4b8623380aea18f06140724c398d3a1b42614c5390d6a1caa612c3910e8d11ce58584731611308e9708be10bbe2f7260dc0b7007a4be409846a98d524c0497846a9a18e4bcc73646a38d4630e43528c1a8d471aa43518c229833305c60c82171cbd306610c8c17982e30bc61183191851305e60b8c25064a306260bc31f0662305a06dc0db25ed4c360bc84b5009203a2985c455014d4c261fc8cdca60f34340278cd6a5cf4b949738df6a60b05fc981c7210a894c0611092f2801341bc839845f00114bfe3db884108f14bf602780571b114bee07c8034a5f31f843dd8096a5ef1af415752f584463e6a979cfa7043a3ed2978ce531cbd4bbe07b8034a5db154c431507b9296219a130c26103a241ea975c45501514ba602b845b01554b9e1fb9010a5cb) (q (ReplayFast.packedGroup 6 0x14240bc91f8aacf05dc1d781ccaacb1c0c43a540f8b22503aab1c71d0b421e6a99ac227266922fe2c68463117d558690b8fcaa0171624805555f81760584070555d875e54baaadd21720714abe2308507031a4aba866c05f219908268358208aab30ec414755578316488aaaac40f262111fe201847e926724cc88b555387620a2aaa8c1970285070e0b281c2aa9f05640a68f90a2c7458ca43554da3fa05648c751638832458a8a1c19702ca450aaa5c3b90cd60a2aaa4c40307d5551ea3d824d0b22068ca6e924b00c611b408a899f076a497aaa2c85310e9550e2bd8474aa83066c880553f849243e2a9ec45f0f45548e37f9522aa77009400e807eaa73424429955378a0e45e48de553580be0fb2a99c68d0e5542fe38a8727217e1a5c25184c121fe54c624c802307d154be2d289828c171904305552d8b3e10e42a3552b84463afaa54d4a9284d54a62cd94e4aa4f1154967884901514fa608d8179095a4fa4a7d481580362052a92c6410e02054c4e755238c82183aa90c153012d547e36386c90f39547622a8898aa37086c50f406780ce4cda9a4c66b26915466321860eaa2f190c306551584922296452809285c705641715513a4ce071a8b2c18b22c954460c581c6aa1f0c040a693e3231d5436211841b0909542e2a0884f8956213a360c6c10d8618d20b9c50f02e6151aa84c1470121541e4b79116aa0b190c2298898aa07051ca70918ea2ff079c8bf5501830a1512981c185260553fe2d3879a827f059c09f54fd876605940e354fb8b3612b42a254f98236166c0bc8545038e4fac07254f782aa53d637f89ce9837141c60d54f388ae5232a78c1eb0f5953be83f887b0f7e4d32a76d4b30f7953ae2878142a5931314964454f8c86024c3de87b50f6e221c96388410c6a153c23d54e98b360712861c6f92185427684e934ca9cf114c31b54e582fe15129f0c3b327c146ce8d98478a233141c88c54e380ca11ac1f5928503c64aeaa18c2a501c9278ea1889e2a9c31174a46528d86024a324edc1031019184e4ed8612a863005c00d819702c650c242bc5a710ad537e46a91fd107d537636686c90ad949ae91e847891ab1144935477f8efe2352a6dc54f08e953662829358a9af0e041dd54d58d8e13ea9f4d3e901c9534e1c08250a9a311643d154cf870a1d1aa66c6f30625532e1089082a9931c0c64751f5847e0844137416982d247d2a63c41d0ad1531628292c687bb18d41ee855308e9530e438800529831fbc90d54bf8a0e48baa5ed0a7025552ee3f88206a97300fc22391d1013a061c1174a1988f2286413654b78a0e02dc91741118302026205cc041022202e407154b58b8e529a0b5c16b028103ce07982d681ff044405c80fea967221ca5354b18a0a05449ac54af870e0942a56c5670f3152662359498a957087c79b548588da06aca4281428ae7085430644d78ae6135c2b752618c8a49820c1c4ad03054f3622393cca9534b1c41f413f8a1e04fa95dc8b525764a12a53c23f0c6d5296a5185430e4e42faa51c5470a8a12ac85f5399884a10649cc54a1878a104446f549f875e0daaa4ec41d085e18aa87dc06321f5526e03288b5033a43eaa4cc6cb0d9a01941f75497832e04fa03cc40700f1458e0cb850f02ce2f0c09f802325de458a03cc12100f14bbe12681a1015901e603c8084a48714142808dcc9c3315dc2be8e189133490c23c4079a50a093445a846b00b207c444c807907d60fa434480fb20b922660f89285049a092c45a846b078a016404589d5113251c41f786cb0b864bba8dcc445237152562228625085e1502a31c41928c5524e229864908e9524622c83dea91f1144a46c5070f45522e28285011f25522614d82970281205640a8140a90f059c0cb8bc3290b008c05754838b4a4ac2a3fc7b728fd520620e842f0c5951fe4209364a8fb118c944529ba5360242a3dc46d034602caa3cc419084e18b2a3bc425027951d61b1947382ca0c528bec67d0d1617024cfc99f22f951c636680fb05ad51be222872902fe25f2a36c839107d33062e386470e723302977c059011624dc03c92eea8d71acc2e043ab87560a3aa34c64728cf1ce45a35361875e0a12894c15122510b8e111936084c30b8c130523388be48ca8a8c21522a14fe612e93f894fb115453e4195842206529b5c14f26d5510622e9322a39b141c8e64c1b828e306a246c03909191f5e16f87d6a4d30fe49344a4180ae29029ecc45324c9278632289e0a6ff19849bf53738b2a4f6298bc01326e54bd62c6931694e3088c53852df84424bd2611d2df184549161fb9244a85b1124a2046e3886e50b21bbc3770dc54c162d09304a55b111c9565465887a027a943c377250d48060249200a24b052c892525b888e496a9f5c35127d54cae023932aa637110c98d40db85e2036a06bc6b701ad518e213862aa8c341b409951dd82da4772a2fc597090d517623285932119516e28781670a8d157e280855ea82b118c2029414a8b315e495754178806505a1d6c3ad0399515e35d85baa8ab010408b904ca8a706641d281c8a8a3118c2028a80a89f16ac827544d8b36048450250cd880e4332a25c57d08f5509622a94248ae3011c2b85449880243ba93dc40b24f5511e21c8597256147fe28491fea88b059418381990275044ea22807f02260202a22c05d00b6) (ReplayFast.packedGroup 6 0x1d7465b4e2f8eb61dcc64a4c8b8ede1db43aa8c8a8a9739cc717814b1c81124e2ff85b2826b13942a540f781ee04d406a8492a97752ec3e155ab81620e3405755a382ea4742a4dc46b2935564e0a78090a8a7053410e8096a81310f4a044815892e03e4060417182e2143c223859b1456151ca298814a7bb16649ee557b88ce1212a06c04f28191fde20e93ee8feb1f943fb87f4a2370fcc69d50ed80ee0a6c68684550c924b3c42090ed0252349a876c7b708aa086c8768095000e051488d41298f6e43b40038128a9d7019423583eaa11f05e408d908ea9cb1f7409653c7888642ba9e1c5c5294d01de03b8d36a61f0a5414d81b8a5774c3c328884111321fc4841c005210549b622a9098a11f12b40724d1d8e525392501c84726b927ae22490ae92ef05ec99e4933858e4aea14cc08b05320a6c1e293c29197059cabd4259852e0a5411295ae83e7058c8e840779a8e07cc03b8cd7009e115412c88cb1a62422c839883f07f227aa465d19119d5096666b8455052e0a541fc8259041e56a410b8d33075e280c1b081771196350c0a28d1d1a9215f44bb425987f200e422a93c680ef07cc49980a307860b1c162825900ed2c5691f80951a3a051484748cb852e0a54113959280ef092434982c705320a6c465803522b2175469d8b1907e649b42f18b1500ee2bb20f9d4eb1a1a24cc6a381f307860a6414d808b006a01945c595a92b5507ce5c582c705760a5c67589e32b46349c66b81f31a620c040f58aeea9d724cca758d0cab57335c9228d3aa9d70f0c14c829b011600d403280792b56335a499c93329d63432ad7c3af06c153aea7595991a8e092422a8043006e0a5c14a95af044e0ebc1b0814501221ed4839909919ad56be01b95a9114956660238ceaa9d7011c67595af126601240218d0d260e3474699845502a6445c3da87b720e641bc42080a50316085c92280491a3a005c69d83ff2b320fe48de84771a4e53ac6a14933926656be0218cd6ab5b0a5c14d819702ca04ea501c297052a1ca40bf83689267012468e804719d6005c92595ab116a062c0cb8d451a4e141c0a38933140556ae9348d3aab53084c69855a78aee4afa5c5c08b171529f6420883f0f6e41cc53e551da4ea0004a8e55a5847a2c6aad1d42d1a65568601d93818cc207ac9c04c7386620c7c63953d38cc24f4aacfc40d20ad275604483c3008e2752acec21b2b3700e41fc86551131566669d93371a8953ae14b829b29d5565e2de9056ab2b20fc9af55938e3e0d8aac8c0472405563e1de8832ab1b0fcc66f558b87f2332a4bbc03d12ed456614c829b078a4562a42c51529092e2e02c80fe97032e2c1928b80aaf7143ca44554d842e5532a82d0692a2d104e00692c6861741bc10c8413225105ae05d830b02d553ce21f84a923fe466c97845af8b5e173aa6dc03907f24d42a36c7b710824edaa0fc0392a09500e3df8094a7474e8c4144111808a04429bbc841284d4d4610d9504a4b3166438e8445292a49643124173888a05ca8cdc5b526a146663da882322770144a0150f7910e510284fc5052003014422c941e8c171bfc3054ac3a842407246ec5011f7d220635b82b0906b116431b887f11021fc4413919b040d01e603c84d38086103446e43dd888616f4544427390e2545a03ccd3900b2022c03c8d3701ff0f0c02189d480f301e4020805925de045c4838df121ee24dc9bb919904ee03fc26981ca823f221c3f1407980b24bbc03c803f04e6047c03e427380b24bbc139893680f30164977807926f2092c886819d126e55ea03cc05925de01e40898fb900b24bbc08983dd1e39202e84f8ac287bb171c1de805925de044ca3591c700f2212c8008e771cf619241f9913b047202b40cb8e430a0e53cc41a880b107e209c44383dca6c3154c31a513ba38e39eca3691191cfe44ec72150018b8e0ef48e380791096016497781131f7619241f98fbf29b608e405693770316065c9b09000a9b7471c7df946d22323f0c7b0913b832e44ea9b0c20f26c2560a800d11329b6025c89881531efe5134800546d8e72550ca36863aab13062c88941138086103408948658fca2192ac3c6470c6d536e22987bd0f6a1edc44387a31082536c31a52dda5ba493c891558584363952abdc40f2af54e76346872c823f047c125939cab07085c7d55001a002444c7ba43ab844e0eaaa35ce5526f700f478e42d58ffa545a088c225022109ce0f781f1007e016497782c905aa4ddc4cf827326f548be1e4841b085a18aca358628988b05449174bab988a2eac2f38c48ab03051c7bc41c3832e070a89dc1210b4e44ea3d2c6810f4955fe36684f691f323e40a681591e25438e11390e2aaa7089c3339552aab312b492953c78c922262871c6672ab105ce39481728e2b1c549e3447388e62c32342c68521c555f610d957c894f050c0c440bd894e02f40714ca59846329465085e717bd1d0e22287428fdb05dc39494fa82571fb4095435986b2039a981c4ad26051f4621c850f095a1f42abec2171f6955760bb955ca877165c846440580be1014a1d557b823e0212abcc5a5211955de10b8f1aaaeb085c7db5569857e55a2ab9d217207d55c62d2840f090d55be0a78008aadb017c20380832ad70c0c27e447f88c611fa209c301082555a615e82589c333864708857b1c29104e20987f4a3f3))))) (q (q (q (ReplayFast.packedGroup 6 0x418265dd1530016450265cc577246d32966e58d8d029a37ca5f1cbe30a562fba651c419083a15ba47cc2172a1d1ea608d854b8f52152c47c81552b01152e3d4854a993f1184aeb4c9d82aa3cca086c55b0219326e36386c90f2930fe61f90051f6930fe38187012049308e1e185ba96eb2dd46528c230bca17f45fd4bfd878618742dd4b75994a308c65f85e9180120864108b75194617ac6504bf7843239ba3d4cbf70f5238ac0a88e368f5305243d44bf782a623e25fac74d17e117de2fb927897e7054c79e45f78bee176c2fa85f117f917de2fb85e50bd22fda2fbcbf30bfa32ea2f0cbf50bc232e42fb8cba8bc317942f08cbc97eb327c64d85df19392dd62f685f1197d2dc65ba85d916e12f765d485f3187d2f6eb039053197a582465d45fb8bf62f6c5ee8bfb0bb62f7a5eec5dd0bea32825edc5fb17ea32742f48cb88bf72f745ed85e30bf6326a5edcbdd17b617845f94bdd8bae17bc2f68bdca5c3018c970562d80c6092c056562b8c8a190c7f2562980c602b20edc4db07d613220ebc1db03ad589e231934292ab25542b4562582421034042510980be04848844273a98a09cab11c12100be101c9605621a9a221c243ac6ff10e94ff6022817527f9587e284817d220d57e6233928887c3015c1f994050c9257e2043c6651f6901d603a83e10bc6021ab0ec647105158162879604ac37119c846523788aa48dc96256198fe220cc90dc23f0026486aa82c24927414b7632492dc83af075c01a54718dda1d028d1c66508fd16be23486c507fe468c03485af22a94c662589318a593076412b49378c5e1124114809f002e119c84681b3015d0e96204848283e3168438e854483df541404a419f824245240f881ef074a06940cf947129aa24da1d2d149024253740e590f1074a01fc9648936ac2f1cfc1c6856eac2b3e8c0f58ddaac27168c9a9561184924472b07cfab06023d8285dc67d21755836348868b0a3554e6a9c8876ac1742cc14656098bc62fda4a1c46712862842b02c3c52c09581eb03960917ea17645fd56098be6179c65c56078bf2177c2f58bf2ac0b118c21a532983024ca2b01c50108be013c8a952258fea21ea88fc64b223d47a61e1922523d1580621e9554a3f312b48fc55ff8882504aafec197147956563df9592a43f4b1caca40bd853a13f205cd08f095a05e42cd80b9017a132490f55fb87060eeaafcd24f259d502e3db94f8a37b102ca05927aa0db46f48369110aa83164428a9540abef459c432855ea47b48f443e55f5886e57ce2049310a9d316d416ac2d526bd535e09094e8a86712ac8ff540b8086425c25285a502424d0c042919f27ae50ca994c4490456502a979d593029e4ca2557c56b0ada144c97943a183b22aba1cec3a105660e724acc2db12b249fa661c74f1986535c648516b80be1004021916b01021344a279534ab7310fcadc55098086100402f8082a9f707ac6e943b78b4e0eda3a7c7370e9d29d62228a7482e34ab40b854f9807a542290cc299243148be1e1922ea93712b4a7c534fa932526a96bc65525ad48a61de922893c311844f0528b8b164a2a12cc17b04b14a8e21c934e97172e2c95153358cce4cd29d2c17929f535e603b8d78910b117444246f188d21bc2910c45d27491ebe1fc87aea1ef11649104829a276171c87b8828abe3093c9bc55ef886e4ac2af6c5a526a557ae12493feabd3058c95c52d3816e052c96953a7808e022c4f183c308d60194a4d83ff07d20fac15f9057102a16ac9d355e782c644faaf2c66126c9503e1ff811b0962503a246c3f50919476602c819723b246aaaf1c049023612c482655e1809e0924985528b8a124a2aa7fc18b254d502611e845f031a454491687c3001a02aa8d7c59328110ede1db91aea9cf190ca7354d1877a534253ec3b929fd0ba61248a7c83d304848cf410386f20ba40e8810303d1222e23c888b23a950961fc9424a23f171c11f911eabbf121c30f9056abbb109c31249c187262702aedc4092655571602495c4a68710dc9a1521d88c24872aecc4092821575e10d9514a90f119ca43519f8086467a8afc01b22bd42560aa9095226144769cf911d2bab18fc2e384590c6d4bce1c7890aa5bf4b7c97955d384423f62ae8d5cd1f81572e1c0838d03953326a6b8cc31927535c664474f8e9e330ca6b95ca8e9f1d543ae874f1925573e1c6825699931da466454d78ede1d64a6b55cb8eaa1d3464754d78eca331a557c38d28e109de13b82f529ad20be417889a849f048420785a5010a572c16082fb09fa13ec24793271502120421b824f238e016448384c907d612dc33f9298849f16942078121010a121c13c81d9155e093aae6c2211f39572e090840f010a169494b8486955f0e041c68aaea52f09e494b55c9889207caae2c4092b894d0e2049342ab8f06348b3906d244557162589096ab8701a42d755c18a1e05b42a1451983c616ba0b5c51902d524ee01e893a94eb1c7453a53eb979205e484793eb29f556fe2da931aab7b16ac1f555bb844208f445251a38786005c01091a2a3ef02348fb55b9896a47e2adbc01700d246141e955b58c3e120aa55c64529554d3e232934eab671b1400b9202835706ac2b755b1a8924574a0955af829e445a739c65108a611ea720c039012d16c60f085b10ba938be7ce821d1f55322e6458e2f190e) (ReplayFast.packedGroup 6 0xa546918d6900a244ec2e3882b16422cdc3d9930084b31024843406b84b201ac67c840904b201ac67c8139280d01ae22189d507ba34fc2d28139058e0b2424384850816119c03545f78b4a102424343dd82721b8c69f42598d261a0c03b860507ba17dc852804708860964858809b041e05140b187ff104201dc6898d6d1ab634ac22a96388fff011c14c8d3a8bef0f7467987ff0bee332a3ffc0770c0a56c22fbc3dd19e601dc2fb865507fe04e459a45f780da22821eed59907ba33ac22189e31462096404d81451a86113c1de80771a66536469343dd87b201dc30286930d060b1c1648ceb13aa0f7403543d78bbe23da1b6c74f1992325a1b0c0472bd104e609c83612b520f5c1b68d4687af0f5c1b08d3087af58f467582bb0d06199412a82c50d1e242c1b08139041e0b1c1288297210a07ec6a49635047e2f045de87390eae35142c68bb686c317dc1eb866b0cd204e4107836d1a0a085c1b08fb486db0db42fbc5f702710f5eb1e813907ae17de10790a51a6d0f5e6bc836d8272086c6754361875e0d8209cc13906da0f5c3348d4687af0db4b1d43618d1e1a0c14b829506c60d840bf872a873f11b42c581a314850db609c836d073e0aec341866b04aa09fc34486050d2616f42fb84091a6d0e7e69f8d370c0a19b43ff813906da09d4942828100f21a3c162947b0e920e7c1eb881b87f256321ebccd7283e33aa1cfc6930d1e1a0c1128443008e42c42de83d307ae1ccc27293f086db181409c87ff00f21a3c3418297052a24cc336836d1ac20e7c12c916107721ccc60b8d32873f4c24677941f19b90db63ff8b03162a4294675868902721ffc03c836d073e337c1fc941e873f0fcc618436d8c0a24cc336813907721d2c34487ff00f2096c14b829507e2507c66f85c7184e307c616836d06320b6c1cf8cdb10360d8c44b87872666313a58ac68914052c0e4998d3e94070ffca7549338c0a1a4c34185bd05761a0c09c866b04aa1ffc3448079058e07e450189331a91280e6248bb10bba313a499c1390ffe01e416382bb03f20b14347866b12162ed409c87ff00f20b1c15d81f90d0619ac12a86890eae24cc2fb847d17b924ce15d868304aa2eaa3ffc13912661ffc33486930d0616f493d8d368fff1ffc5018d3e914f229c50f4a039a6e0b1c09c82bb03f219a434186930b7a19ac12a8689081217da499cd3f0fff34dc3ff80770c7a58fc45089330b6a545c4cd8a02926733ac16382c913aa45a403548a180ee1814349868307e2565cac548218b7a45a23ffc7ff1a6e010c03b8ceb21da0fc458a87bd0f6a1edc4cd88412a2e54649af85b521de22842108d4322b2147ca688d3a8fff01dc30286930d0616f4acf8d3688271d446034139827224cc2094139858a591c20982c70ffe0aecb2381390cca1a0c12a86891a620b1c0fd963510422c0c57b48219a62591c09c82bb058e07ecb1a86650d06095434488210c3e2e9a410c693058e2082581c2bb058e591c09c81fb08fa0fc4341866504aa0b14347890b1a62187c30e8ba917662f8c6b8911f19d1250e5e98c070ea61d943b58cb682730b141638251027234c411f8231160504e6b23841301161a4c34782c7058a10f412886031422250c00b8a310826591c23382c5058e09440598a11002e4ae409c868f0d2a068c28d47ff84a24de2370c40329d5104eb238b171a1e1b842098cd90ffe4e4467647ff8d261a0c16382c91a96275403585bd2c89104e3ff8b170dc2343c20982c7058a095cb23863d1aae1a249c48d4f181e4474aea8bb90bea491c43f46e1962e0b1c16282572c8e1a3c34182bb0cca1a244858fa904aa1ffc3704b17ac8e1a2460a9389047e0b1c16282571a76171c58c46e18dc211f458b8b1d0eae2c7a62fca1f20d241fa60ac63d2c6a34349838558981f171c6a747ff847e092468746e18dc21ffc6078c630c3e176462f47ff8bb6179460a861f18d91b866308c1118e2187c2f88c6a8ab3090c23093bc88270b1c15d81f480ab114c43888390d8221ec3ff90730486278490980a904de4f3c1b984130ab20154370935aac8f58f433849678ae6259c845564587fa415ab21d06b261547a61fc91e8ac8334fcb1fd0ed07f2335aad8c0432b61446e69f911b21d9491601c924507f235bc2288898ac7b1814b1dc0771a7d2be625b83e495ef2bf457c85d915ed56c634995b108424562b1cd31729b158de0bd913eac6b07ac66b532588aa4ef2696c297053613fc28293251a5958ce27f9106a3d300e444c4b15852a0a6c58a437986f203b44884bad8b7247a25d3cbad174e17945d85631967a2cfc3a68b40a8c719a4a31908cac5f37a46c181551b5932f610a8cbcac13085410d8e62ac0f1d3458055d784263e8aae9c3850e89432699485710b7d2f96236906096d3390c73c814b1c612d9610a90c8911711544454b6396d22d94294852516c52da65f28bef0a4e2da25f1c7630ea2315a5e6d5d31cb52d965f18b6497832f340ff8bc0ab03084c864553788be54da461c43b118543ee16990fa9c7756040a7814b1c75560674b81471eb1543e20d842d0c5949e622083d6a0c3018c057429386ea0a4a1bec55706fa1b72056c0590159414e7cd82151f69312e4a58376976b2ed42f98c4a9c57084473648218baa17da398c73106ed178641085e0997f11243124cbd8c8a)) (q (ReplayFast.packedGroup 6 0x214636847100da1534a1f84652762485c951819b26e612fc0fe90eb0b7e241c2d982af03121a5c18b86db0dee0d241bd86a3ab022d9472f437b8d462c4c1bd858310d2219c3d3894b0e760acc15b837302162d421bdcb53183a30ac61a80cb12b10dde2078c7f2692169424386650e9603ec09c8c63024202148af8c6d049e2344238806d09fa123c99393431502120463884b7083610f426480c30082241c2a6819b26e6159c0eb90eb13ae0edc3cc8177069a08dc85b86db0d5222bc589873b06ee0dec60648af915a22bc3d3886b020a160c5a94c7f81f6169420784870272048404291bd060613f42479327118631c4264819f0cdd31c6a28910b096d0b362d28c6305960b1416782cd0396215c1c2830518e21a04247956a98e31324993856e860b13d418284fa98db1b34a6a4c6b85a207d2631c425267131862d2961a989f5884a9140f383b203ca624c1a3038d30c6a3f8092982b32bc658876519090a2e2549528828f0a2c0a38c151b7d30b6228857b184f4d344b792c4983f19347d44c158cb243cc60a4c0f8ba642840f28a10875b267c08a83ac97bb171c9d1913a85170a2c0a38bdd1ec92f8ea5194a509461c525eec6590872051c2cf81451ec2441c2048425090128e636686cb07cd19660aa81471ecd0a2e0a381551ece051c0a98f5f028e305425493052a520a2c51c86591ed528e63948f688517051c60a84a92a521ca437c8145220e14241fc803d14720a2c1108f688517051c01e83f9028a30548838509095254a437c87291472102c1458f5c947322642288a391f310a2e2cd83af181e12a4a948729260a083c75883af0b362f8c5028bdd051530560a38f60981f1154027888b259e040441f9165038d2f8e238866c97bb0934125811526a234ba5e9c2f905f613ea5e0c363182e3e6a1acc35901c52e7e392862a96db475c85e4b5f8e161c5c51347258e261c94513494f8a021bfc8e947db8d6e0ab20edcb5f061a2db207ac0f503b50dd6420883f106641cc2a880a483230dd44a781910fb620421b7c36f24ed20f621b83ce802b00542218faa802b3eac8578f1b002a3eb441e8dd31a6a34cc89f919107fe4e9c0a2816320ae4cac75f8f5f0d7202dc5cf8fb3225a455241ec0152c463eb200ac3d9002a3eaa3f2c467145657e48b08273802e09d40584015a322011c22183bd1f6a00547d795d90812419c82b95f3041e16d47d98fb123fa21c430681ed8c7a17da00acfb5089e0ef485893c7214a3ec489f8f1b041e05140b18f5f0a0a20cc41e87c30fea005475f807903d900563f280b704b608d44a48fb3002a374c101c40d033d005602b83bd007641dc1018014833f16440cf41ed8c86113c238844304b608d41de913f214a07b4107941120ae16d4a8b88711336211c0b182731ba60fd423a95471f6615dca468f7884e73b7c1398eb2977b115410d8249114a00140009643040d2ee624d941c976b088483f887110f641cc3df921300024d325d9c50122e52ec62bb936897570fcc96e4ba9a356065c0b0842522692e9e0c691110a0e51825cfd2d122212e5e888818d0a0e02dc5cad4e50f852e26232851108692bb60f58aec970b2e545c48b8d0eae2e125cacb97173e1d7c5ca4b978eb21dc45cb4b998c9607ac91c4b3788be090c39c863a964321e423a48358b8e08fc41a4b1f8a3e4b0a58ed4ed23611f0602792db0f82484a58cc5b529dd2c5e10b889892eb086479b491fa306240648f913a8d3b084c84191b0821b1c1c8b9402d8d3a043401686d08faf0b9c34e87d712ea24021c6c7710719248e17b8254871b0b9c4918c3881e70e34079488d8d4a0cc414f482d86ba22323eac7d5105a0fea58ac0ef02151ac609b830c85e71ac417982ae81fb03f497d410981de04220e9c0ef0916032c25e81d302110d361a68cd2960751c412e862a957f0fe493749d588a61934a254933893656fa450c1872679208628090008fff0d5c39746e388b220f2246c4611079102e69b82359a6208d41eec06b00f20a6c021910922350a6e09c957084b3119481e42359a6208d409c85f72c8201aa11ac2591a622c5414d860500ee0f742048234853734c411a8b1504b201ac20483f11af20f7432a86e30ffe0a6c205814f08a6123466f881baa0e4eda246c655077a123487b9397009a15dc9258ce4853735e409c868f0d060a5ca4295ad0536212c399841d03da088c383860f157e451a3ffc4ff0a0a0a6c20546e39ada49a4671440b99aa49a4695429b852e0a6caa843dd9ae60f7469685011ae908d658a8689027208d421b84411af2102c6708d6907ee171c31f8ca0881704e432a881b16690f7667090011ad108d634481390d060b1c15d81f916ea09541dc85a7046a492c92f801709d20f4211ac13905761a0c3448b7504aa0ee414785a7210e01ac04786930d1e0b143a48a7d2c7a16f411a83cf06be46da12ccd3102721a4c3478683058e0b1415d843f09522c542ea825907a20f3c00b81f90b7a492c5ba874904aa0ee4ab142598d260b1c6988b150baa232c14a829b261a04e421f825900d60a5c1f883dd19be338466a8cd100ee19540a385c718fe2e640bf830103d90f7658a8139087e0964254829505364c3421f806b07860f7403b860501161a4c3478603081611b48f8440b80ee195410d924487bb00e434982c70baa) (ReplayFast.packedGroup 6 0x315455d8aab19b3179c4cb4cd788360f241e183c70b8247025cfc42d0836236412a86ad0c492ad615d868304a9294e6088a5307860f146ae86c90d8e1b2c2e38aad156a1d641d78a2894a7089c608842d08360f241e183c5173e04e439285cd0c5a17043568a530506332466ac3c3078a171c7dc4cc999922ac2669c9bf0bca26e2529cb9f0cd2294c1e183c51f760fcc7dc4a53844e10b420d8b9f02721c9431683c30792170435683c50b9a19a4529841100f23eec7dc83e11d8133464df89b90bce25ea664caad0eca28a2529c98714a6179c5244b9f84b6102c5cf4c97992e2b0455d8765145d129e2158031035e129a65bc11b01cd27964f2875f13ed3286650875d0ede2b32650ca3b0eaa28ca64bcc97146e1d845194c978ede1da45654c7f8ede2a3a638c14f1ee931ae22d82cc98af179c47d44d78856108c26b4c5587920f0c62a89950bde17e454e8b6d155931561e483c30bbe178c2eb899916da264a625c5df0bc626625b6c6ad0b81251e0148984867310ac018894706722db451b4c3584323f8260ec31b0632268a60cc5f911f5305e20d801f013a0d4c04d4c1187863f0a5cfc42d0836089c5cf4c0d87860f145f3d2e729412f060f587c0975b05ec95c4b83928e27ec1958a36970311045d64b77a42e3a0a5b8c24925d52dbe7238e3502963a2a5b5cb8116a70c641988b8296a310fc2549312956f1a049ce4a518b02292e949810492b31634b0d495582ca1ba60cd86e8922310ec33285a92af5241e22895428cb33d642bd8f548ba319642e88f3c91fb30142a98be68933005c00d84c1093210941f444f38d8e13ca476c8ed16161d6c3b68c5691db314462a875718790d660738359265d17b647688fd0bda17ac52848fd949617c455b48d188be14048a94613a656415c24d85b50c2614ca461c64504421564121800121391de62328487090a1364a6346dd92ba455a28ac6210f0e1cd2250c459224103ce17c80f2893f1b9435587790e590ade2a9894b21821b7415b92ec80ab191402a951887071bac39943818d5a16ea0d5c51508da06aa1b8c383070202ca076c0ed06e22442084c48b0212127c25048af8d361d8c368485f8f16248a3e8c85f0ac11e9e31190ca8d8714fc85b46b1826e0e241a646a986b60aaa2d9c2f504fa0eea2d8c5090a8d159e254854489134bfc04a415da7ce05743f38810880b1abc491437b9e26051c724415f82ba051c0af4379a3d602d20eac6c303aa0de21bbc6cb03c60b5a1a4c44107a10d0e2d885d5079200d2188c4092bdd05b60b687d0860b44f41218461240d0b36110823d2b760014000820720d6422a156cc4b10cd093e9bc81d92879076e09085a5081e31b404281db2146121c09c82ad059a43ac8cf824e855b16942078487024202140ed81cb0506428c244424f8b4a04840ed81c5028a103c243808503960a0c851813918da57c416690eb25823b0472a8f9d221e3ee20edc5a5081e121c09c8c630242021463695f10316076c20284f517a613ec18286af0f0e1e443329349039a0d0c6358349062207d4165805d035a4b040b38165026e08dc5b2824f055a076c7378349881e04842d28085060a4d245e9915f11a20f0c02181d703e90d0e2328954862316942078487024202140ed83050cca3f02127c1cd21d6434496082370d6230620edc18b0b4a103c243812101f6093c340867f264e2a0424088c3087a0d241888231068613240cd85670cde1b4c27e86bd0d6a12cc3cc81b107661aa47da854b03b62ddc1928b6a868704842078085049e19fc1a143498b4a103c2438139024202140cf834309910c462d2840f024231b404284870272093c34080fb264e230c33f88fd06220d2426485670cde1b4c9f0434981f6169420784870272048404295f12712485c82e927d05ea05940e64311849e048420780850cfe0c441a1d04f27110c462d280fb049e1a0499388c3081e04840428487268616fc240843d04622d94540867f099200a40cd866f0da613f4259854b03122dc45b7424f81f6062c2d2840f090e318c09095f118fe19949a483770dae133c3c38791039a0d241a187a7049e023c45784c90d1a0c44483823325be3f04156c14506f605841568c1717823b6c8878ffc86f725641de837b16a211642d94b519fce443c77249599ef640548098ffd262e11742d949078086425a457c121081e0214244d389209e172c0fa424f881e16946318c7f06ee133c24387870f4e0d0c1a487910dae4d243328489049e10dc7e0424f86861694207848718fe19949a483770dae133c3c387910692318c3d384891f6a0484042824f2be2584c0fe88af045e42147438e6d1c4e08f42e38c10915f083c8428e2a8f4f10e48f644898242103c8af848900824cbc0734489824216940e6840f090e04e463682ad091204dc0cc816321d608cc8cf8c191cdd12260a2818b0b4a103caf88189210a4a0421e915b041e120422684891ef60ef47ba8f6d1f023dfc383850124c112263d3901520263b842448fe28f4f0ef42d990231fce3cf477280b727a916ce2829359245a3e6c11e8eda86870d2409085a518fe103c24383770f22073436b934901f60214af88165068606b2244c50528110dee7b6910f1d690d2609085a518fe103c24383770f2207343c08787099e1b5c9a486650e9604e42448c632a76))) (q (q (ReplayFast.packedGroup 6 0xe0660881bd04ce22f40b7853d06ae1b2429f87d707920f1c09c871507021dc44f7835708360f0c7d58319141a49748074381951e0e042f9899087030f241e280290bb22a1a1abc35715361d6454743578ee21d7c5664337958e1d7c546426784ce22f40b7853d037a042460883c31a6e1aac36383c907860f1c38a8a27093e1bac4f28fab063228243af8a1284cf1f5c2da8267066e261c19b8a5707920f140148380866f05bc215841b09ca13ac2a042678fae05bc215841b04ce0cdc2a085dd0bea07fc2728a48866f13ac46f85f50fad099e3eb86a1037a30443b5876902de147445e826713da2a3426a853b14f22994245849d109a0cdc94184ef125d099e3eb86a1037a30443b5816f0a3a22f408483c31f8218241ab897f132214ec26a898b131a122c24e884d066e099a1abc10907863f04215841b003e009c1e283030d5e150427584ef0b2e19dc13f8357135a01fc97247d791de04241e185be8efb1d5c51d41bd8382236a0b7c8bd02de07040de8a3702121cd41af8a45135505be0b781bd982204241e18fc10dfe3ef20b7c8bd02de23fc084873506be0d7418b8c110786200451489bf13461dc43ac89b5138e417c3be895f0d6a26bc3eb81bd12192006084817b0e6905be0b788fe8703176c558429f87920f0c1c0416f917a042460883c3078e1cd4355872b0dd60d741af8957132e05bc14f89e9150626dc2778a29124a060425b8f1d0196298214fc35d06be0f0c14f895313450a7e3ae835f062e0f0c16d86a7138629144d38fbd053e2004307880f10ee4a1c84892bc948b0f0c4a949c387863f020b7c8bd02121cd41af86ab132e1cac37283c3138e05bc55486071f81265e1e48c2282df1aac084872b0dca22f439a835f138e1b3c60883c30eea22cc7e088552b0a05bc7b092bd1f79255e35581090e561cd41af86e518220f0c3af89c712a73f040bd9584929b347c38a43578786106c00f809d1cee086c46442818836007c04d41c18212304421583c3003e00c41408c17153a265c7e083af0cee0d5c522834f06820d540a0952d129a07040708a4e929b10aca9683c3003e00c44a681b90ba125364ab89530ec625321abc3af07860d4c1ab81bf2c1226fc4e18763136925ee4df897b0be626da556c56512c12aae1e184e3153f166c2e844e3803e00c407084e301d12a7617b88d9050229141a983c312461abc20d842b0a92305c01883410282007c14e80e9149f174445e4a458502305c08483c3119228a6ac28fc093a7574472a49b98836108ca8684eb09050a061e189971372106c00f8281013a04244c988c8937304243378996933b265447849998a9622f24cbcc110c8e23da4c9d00304362fda4c3c99d14ae17d455245d18ba22da24c2c7d317cd251e35a84b692133ebc1808f7c911b049c7ba47258e4a2b443af8a948e4b1dac3a98a9a8bcf179c565877115291b56566875315951a96124823f1d9d17a63b18a208bcf1d943b58a8e8bc70afc855427d87920f144a38a2884ef23c40ffc3c9078a1732084c3c9078a173447881090bce178c3528c1104fa07fc32f8a9c83ff30440848cdb0bce178c2f4827d0c0a0f0c54f8abb145e179417a8a4f04ee07fc1638077116e358213bcc1107862b043a6917d03ea2b1c165890a83ff188c4de86b30e4a289c13b86eb13a607fc50545e99896336455d45e3973e223417b8a2f0bc626122f3c1091822179c3638ab5173e223436a8cd7121217a42f187691326188c4ce45e992122a7c4cb86230bd22b04527876b09d62a32484c5d70bba265a2f3c1090bce1a962ec85d71575179e1c98c110d4a179a446c2fb173d179e64b85e715411a961c98c110d9e1dbc64b8a9f0bcf188c91742fd8d921b9451342dd8db223ea141ca330bb22892133c2db1119042613e810903ee076c33a410985060f0c1e282670c4224242ee85e70bd22a945508a45053a13944f48a6105ba1a9417e841109b213c40368a730212249217ec5dd14c217a45228aa50856106c1e1847d1506150417e49099326176c2ec89871332139414e897f13162674215841b0786007c01884eb09e215044c88359121214940658f3c84cf0a0c09c827d0786543c4dc8267132617644cc86c7053a2364392897f05ee26141968faa84cf0f0c2ee85e71542236417b8a2504ce3e724dcc9b70bba25ea141c28314a62652084c0cb021117f67178e5485074f5c30e861f0b8a09f4608867513722a745558283155a084c2fe4aad803e2eb2555c211153b0f0c1e285c71fc526e666989c3137e26b43b1847d136909f666a827c932b315c46245fd87860f14276c5c71ce90a0e1e183c50b8e3ff213ec27d1372187433483c5079217342768c1127ae0a0c66444ed956230441e1801f004e0f144ca8a53155a17f43b18a49150e1044276807c94a70f241e18b6c937309f41e283c90b9a304466a8a9d13720a0413f8621145226546648ab10bea1dac52484eb150d26e600f8a53078a0f242e68cd50c5e26e41e18aaa98ab13c403e4aabab06395213ec3c507921734216841b04fa18945558c55153e17642ee8abb0db2265a62ac5d718aa177c36c8aa0955710b420d827d0c4a0f241e285cd15562a7462a85eb0db22ab213ecc1104fa48ba66dc3c5079217341e18d5d0b8e191c555427d878a0f242e683c30b82188c3568c9704fa) (ReplayFast.packedGroup 6 0x2846088185037a0a7c1e18fc102de051407481ff018e10ac01883c50ea60dcc4f98aa505b60cbc1408935018a3ce4150880512d21f9c40c8677072e049409e819702b631ac7524281814230440af8185038213bc0dbc725147628dc3a88a20830b03a40af80a10d8e05bc0a281c102123044215841b07920f0c00f83c700621aac0db8281030a289c38a86eb0282026c13e41858272061440042818b3606da13ec27d028e39bc0a48e4284fb3ccc786814d1c6106de05086ab01d205bc0a28109085a106c1e1801f08461cd43958a63093903a606380a102de051400f803101d1057e050829d014205bc0a2801f0062057c074d3ed01d1057e0e081b702be277451b80a102de05140848c1107920f0c1e381ff187e0d9486986af143614ac19b41b781421aac55a82fc82bf02840b78145021210ac20d83c3003e00c4063815f09d2152407481b702de051400f80c7006202840af84e901d2106c2158549078627cc53580cd1e7a149c54a884d0ced057e0af816f028a0284063801f006203840ff8109078606de0db8fc083ff10ac20d854709c215220dbc16f066a0f0c393900482bf05bc0a280c7003e00c407081c108360f0c49a89f3018a0cbc799836512c2510c4be8676818f0a74050c8fb02be031c05081b7060e0a5435b82fc8143057c6088765006205bc0a2842b014205040e081090bce07fc1408cc90bb22a941338aaa82bf031c018816f028a10ac05081410382042460883c9078628cc13e8a3717063f040ff86fb0dfe1d8c6648a2102be25941c885650e8a19f42dd828284fb070451980c70212304440082fd0d6628942f985d904f906de0b78145003e00c40db877c818f00c40b78145085602840a081c118220f0c0638a3314761d3451b8281063a0a4c19c85d085270704063831d13ba28cc6088a3b0e9a28dc149816f028a007c018853901d20c8a18ecc110382031c1408a3314761d3451b81b70fad0a06140816e818f30440e082930daa031c2cd831d06720c1a18ec03102de051421580a102820f0c14081b70ba1031e60886d503820a4c650816f028a02840848a0d15760c7409c8347018e0e040a283c3078e127c35a84e3096d031e0b7814507920f0c00f83c70062031c29c871513de03a453380cd1a410d1e0b7814502120f0c00f80310e6a031c29c89ef01d2299c0668f32814305bc0a281c1021230441e1801f00620284149834b0daa1bac1a38c2901d20c1c53389ef019a0cbc29e848b1e650d2e60881c101420a4c0b7814502120f0c00f8031146628ec3a68a370dd60d1c61489dd01d214ec50d429386ae4032050c1c118220f241e390d312c20a4c05085e7146617a451b40a182de0514084842b08360f0c00f8031068e1ad407485430e6a0d2c05094430ba10a4e0b78145109a416a0afc9fb024e0a4c40887e702bd2136215803102822ab409e46d58daa1d943ac8ad08503051414047d78382304414a86b705fa28ec3ab8a21006205bc0a2842b02120d1c0a083c3153d06de084834702de05140e08c1108360f0c00f81b70e6a0d6c42680a114521d644d541b791b60a5435b82fd0062051421581410786007c3ac8357142614e4071884d0fae06dc4bc484d852a1adc17e841b0786007c1ad80a11452271a3bec0e9095a0ce22c5c6c90dca04e4513433982de051400f803101d21ad40e0810918221cac27186e506ae1df45104323982204240e0816f100205141e1858b14761d5c5108539143603342458f3306460ce44fd4801878604e46b28a2f0cb6102a2c5c6e50d920514215841b07920f0c1e380310e2a289c35a8a1b0a86033482f8f33027a0c8c80789fa860f30441e483c3078e1dc43ac876f060e1ad425b853906ae2a3436486e50272213a183c16f0212162c39a83070c121c9e0b78145085600c433b814128862582183c16f028a106c1e1801f093a04241e18f410e6a05bc0a2842b0836007c0188141060e0d2c0508e312886086c93989c68cef0f0c0a2841b003e12722c5c16f028a10ac20d83c30a8619dc3938f33065e0c744fb89d90b162582393c14508560f0c018860920be04f480787270fae27640668a008faf0c74446472792c603344b546778856106c0a2854307920f0c1e380310e4e122c30486c920be434c38a813d027234a44b881271415182653780cd13ed122e1e483c3078e34844a640c7982205bc0e08a33091614e4533810907920f0c1e38295068e283418e86090cee24c40638d210e2a3cca33bc6b705e20aba304c145003e00c430480e2868f1adc37583470e591826245814508560f0c0188141141a0c741c08f75024e06dc4b9438188360f0c00f835b01420e0224fc145003e00c4074849e8a7b299c084816f028a0f0c00f80310e561adc4f780e90a77033478e449f87860514215841b003e00c40a0849d81361742245c1450856106c1e1801f00620d5c54786c90dca122c09c8a270d6a1adc2a180e914ce27bc2938337819a3cf2133c3c90786515a0c2c3370ee61d7454d416f82de22f4133849d265e0614179449d84ce06f40b788bd0212304447d876511fe304429e835d0d6e296c1ab4381945226fa133c16f117a042460883c304ce0e047e0849d15961c040bf8faa893b0e0460881bd0eca23fa1c0c267037a05bc45e8c110a7a0e042458c7f1519122e3b987711575)) (q (ReplayFast.packedGroup 6 0x23da0dccf9b11920c6c46b40c78102031c0e6415b8102236a063c1b900f610ac1e18033003e009c01888bd11ce0b841758c110e3e031c09c8d4b291223dca868d79261e19745b781471a45031e0198031003e009c47382e105d6304404088db062e01ec1e483c70e1e0bf4363890311f60dcc1c688e30236031c0ad42eb8102236c03d87730ebe23dc2c5890285c3020446d807b0e361aac60882dd8ee223ea0dcc07b085600c48eb81b8856f00cc018801f004e239c03d842b07920f1c21182fd0d2e240c50a81091f6506e63d488bc82b70f0c00f83c7006206e425b40d981b21ad40a0c3c3078e14fc25b413d8d5623ea040c0a1010201ec3c7878b183223da084c1410279020603d88c50506056c48188f1010223dc15b878b02110ade03d8c110eaa0b72040c07b0f1e028203dc07b003e009c3e980808547147c419408181020f241e280a1181a19942e688f100f623142ee8995053e23ba0a0c54d0aa603ec47241078d3e041a040c8f70282020447d414180f617e4462413d8aae2302040c07b01420df40408c0c826f4b7c72f407b80f6056c47b848b11e104262ef88fa81e708fc1248ed280f723fc05080f30b4601ea083c2e105464cca03dc41b01e6108c2408381020e01ec0fb4107870203cc20d84230902041c17a842b01421e14084856f026e0ea401380af259219943c883c9078a00a41e1813d0b7e0cca09ec315014211c43a582eb027904de1e383c506dd04261c0810701420ecc15b81410f0a10b421586f70f22106c07984230cca0f241e280290272007c1e380310362026c2a38109142a1a5c8e48998821302841d981b1062a0ea423880fb0466042455e90531f6626c409b890c81f70f1c1e280fb099105062158031028606c40a042b78142041c1d983a9061e0e0407980a1020e0bd415b87850f22106c21184810cca0f241e2802907860f1c33e85bb07120e841b78332874310ac211819b0add0e26050810707520ecc85c436f89920b4445b433394ee29ec2ec8a72856f02840798665020e1e4418a83a907022af415b431587920f0c34c869b0d4216ec55042b7814203cc083878507920f1401484710f220adc175c1371272154c490413785d602843a581ad113621ac09b80a10e96154c2aa858512f214a40d8895a85d72b342a98a8e856f108c01380b10142041c3c2879101e611c43a583c9078a00a41c0813d91f604f44948939093e248209ec13d035b0bac368413d913621ac2c18137950e2a6c31989cc820f02840798471079204e41c083c7004e072c09b87990d920e44083854d24961cf40cd92c90d2e1a6418a80a10e960adc09e88fb0da2226c435858311d5041e1c080f308e2028409b879903961274472866507920f0c8c592670cfa1b6c2dd81ad056e04f4083869b0d422a8209ec2eb05ca28ca083c2b701421d2c08386d111f5041e07781cb093a02843a583810786007c1e388951136217486b886b020e030c27b84b70a3a28ac09e85850e1208cc510833313690ade48c8931122a243c18f836e835b076479a413781e6028409c8381085a10ac1e483c70d8e1e0409b86f7136504de0e581cd071204dc18a82fb0836108c240842b081e13640fd856905a206b2079c0a10e9600cc00f80270062138c39b83a101e6169c3cc84e509b2239c47188e50aa60ada0d6c02708461a140d681d901610ade29282b710ce1602079c4e307920f140148139003e009c47888df181a01fc29c84d701e618cc46744d791e21cdc1e183c7004e108c1e288c109ae03d447283db0ab6405229cc6c70a750e8605083c9078a00a43c8853d01421e4c3c882f509c60f241e2802902720f0c019801f004e00c4208856500da23c447d88e711720bac45788931136252c86b831d0c66230446783a1162a239224fc0a10e960f241e1849f115a225c99985d91226249435d85c0893f0c744828633093e243a271c0a109c614e22b2c3c3078a01ec20845398a72240c05083c3078a1e043c188070aca104403d806d0066007c013803111f6236c47388cf11720b9c1b788af062e0cc444d88d321ae0bbc15480c302091596050878107920f14014853d91e2237c29dc5e511f514e61c08423004e02c40ec8f351205138e3c28902893f0764ae7449d81420f1c1e280fb0992163ca564381878a0f241c0802911e202841cb88f70917177c2eb88fb14a623ba1cbc41b0786007c333827f11920274514438181420dfc47d8081181a19ac4dc4081803e009c040437f8d9e0f241e285cd1339020662a808086fb168ca8641d182a207421abc32f16a50ade3a882b6849f01e4127434b84224a321a3c17f27b90cfe1e38b888677089c8444339877a1b8a19bc40d26310ca61fb911e864710ec8d141b78eba06da0b7c03d02dd0c763a8837c8617118caa4430788ce4a72150c43920150a4e355885e85070e143bf4281884a1fda0ffc03d2a05075622e94be83a31fbc18541c1807a53da0dec40d23ed06de31e8c92830b577c852416f844654920afc8cb21f9056e1e483c5005104f6215841b12390426084893f0656269a084c33b06522512076c37f05da0cfc1dd40e985ca0f241e280ed03aa074447880291189031e1e183c70d7a12da050cc11078604240e0816f028a02840af80c701d206140ff81b71f8204f456886ff1e7a1384304413d8212) (q (ReplayFast.packedGroup 6 0xf249348df887934f1c4f58111002a113c20d404583024f1c2118f9d0cc24b2c42389a91d8201140ba8df115460f2404c44239f3a11c41ec841103ee2bc40f58dd4830306049e38fbc830327ac0c0825b008a113c9b790af0706110c20dc2651f8106064f5844f27a63e9c7ce865510fa110c8bd88410b6a25741328f9b0c1a060410790c887af144c19643c9841e45fa14bc151052d0f1e224844320490f161c08dd487870c0459243a18e3a326c92c439d8a1211b419643998ea62d1a1cbc72328650e362238729030e16c21c4c2ed05510e0e00a8f9a87033b0403c8f9c86ff006c91a437d918617d45da42fd80ae0bf21b9cae511022b5a07ec40d023a457c4f8401f803e03f20ebc01f03ad0dbe00f91b88667007c373432f803e1bc2196c01f086900d600f8034847720fc9b2415d88820f4c584861f166904a63f8895d150a04a441982070416148c11d815c8637197444c431390820c163db87f10d390bf612484a085df084411f919c840b194410242eba5a24692132c65507e60992173d2111092509a102c24324e904ce1808507031a472c3e187dd0fe2081409942e1908220fc3f8907323f50b76420883f0fe241cc909800b29950b6e3838612840b003c10242cf860202dca5e42b78dea0c4a157d31729610a7e43f94a6852f141418087f506710a460a48b9684ef054c88b426982b2433a0a1c4fd028613ea133c24925ad099623c81e5908225744ba41e18f6e210455f41b9803e02ec0248034836b05849fd415b8d7a0bbc15741438d7227f20a0c645060904f61ad90c68213007c0f081e50069041e35684af26c503ee36b90ea81d34b344958b7481bf2c7c96340d9893620f2063c463086e0ff41f495b707cd02862019314810307ac7d2407b8cae09c2019c03911523902018c6cd09e500b616182cf077500a6997817705e5009e1d9879e803f02840138277003e01ec3c683d6804f007c03d878911f5007e04088db0066007c013803111ce00a403d82eb0ee204f2014c02900f6037c29f88e307920f1c60887190e1a031c46982db01b20c6446b82970d62434c34b88c112061b3436388e5005a23ea06cc07b00521c3438c87210786036206fc02900f610ac20d83c3117a150c35a82e118221c8438680c711a60cbc06ccd59056d031e03d80290e1a1c6439083c9078e0a5434b82c30fb6031c25680d78d8e55fa063c42b0836035c0da402980f6007c20d8029013a026c1af8081085600cc1e38027084600c41e288db11ce031c06c86210a2a0c5447d874b0ef61afc06f88d302120a4499986eb0d6246a444986c3118215bc46790c111c64fdc07488e51172136c44840df8052031c06c807b0836007c04d809d062a1dec481808111b60d7c28a88fb0e9618840198031004e239c35b80d701be1ccc45c88e30db60c6c9fa40d9806600c400f802711ce020446d841b013a026c03d950d11ee1dcc608951f01b2234c06b86a900fa303206cc08111b623dc3b98c1100f6007c20d809d01360d7c08380d90d5603ea083c07b003e106c04e809b06be050418c81071f5d03ee04088db00f60f241e183c71a963e6c34b83190dd6235a063c08111b601ec00f841b0052027404d835f0c5e03ec99786ab0a2a234c1c1950d11ee031c46b4029810201ec1e483c70052096c46d80fb0d8e1aac1708c110f0e543447b840b0d2e2d7c38786eb11ae031c99688d281f700cc018801f004e239c04088db04b601ec47d87711822036446982950d6e0bf43ce839706fd036604088db11f60b9c3b8807b2666227440f90550732230446b86b1117a0cbc1ce40c786323ebc3218fb48053020446d808105ba3044014951f2a1a031c03d80d906be03ec7cd8faf11ee041e32e8fb500ee2d7a07dc07b018e036404082dd182200a4a8f80fb020e2d7c03d835f11ae23dc37583830f4e1aac47785eb11f5050603d88d711ee46a413288ce820f0a5c46b40fb81020b7460880292a3e01ec18c80fb16be0a5446940fb805223dc03d80d90632234c3548267118a17bc47740d981020b7460880292a3e01ec1e483c3078e09a46a5870f16be036435b8383037103d61808f7081b300a413483c701020b74608951f00f60f241e18d4b0e1e3e6c5af8c1d01b21aac14f838301ea269a06cc269078e0204608951f00f60f241e18d4b0e1e3e6c5af879d05fa1acc06c80f5137a17ac4db40f5865a04dc4f6860713d103664f7832d137d00a616e8c11018e01ec1e483c50f0e1dec0ad80fb0052041c040807b08560f1c013842302121ac40e5856f01b203d447d89031182238c0a188e4821300cc00f80270062239c47d890311ae042446987312665041e03d835d055503ee19982dd00f6031c07d835d00f61adc6088787027243441b782c316be050207dc2dd0666304403d87870272041c07d86b30e2e05020a1c2e700590506351897a820f30441e483c70e3e1c3c35186cb19a103ee06382dd020e050400f8c1100f61dec3c383c3004e0f140c483a101f60e0c332898481f7031c0c4842b0062129c0a180fb09ed050600f8031196d041e608807b0f0e1ad40a080c3020d0dbe1e48bfc820f23ec08388d2866701ec063835f147d037e06f814086370dcc449894b02121cea16ec0810636236c16e88ea863701ec35582e0862b0d7c46342e185d623aa134c8c904d2) (ReplayFast.packedGroup 6 0x1d3c1b68cc3036e1d8464a42ed86d20d9c17690dc8dc70fac26683ee8dbb1bd418746d18da22f3a36dc1630ae11b561c892728da32fbc3a98bf08d9f01948d646cd87e208f4a9346bd83ee07ac1fc86bc8d8725bcad746bf96761d8459e46bd87fe2bc235dc17728611ae60ab95648d6315dcafb46af9ef640548898f388d5343cc741469fa42e3b9a34ecf9f04223eb234dce57042e3eb234cc121081a17ccb12919f00ba016c0fa84c917a51a167df8bb11e3919de75f821d1d7918263308c1e8c0f08b431345fd8aee140443c93648bf33fc4ad38f2c8be7010c20684a5069117be09092a08bd71ca414545e9a8ea527a158c44105621af42dc92f88bcf1c0c43992648bbf00f479042eb85d60024001918e8baf11148fc45cd82a2391a28ac147029a3c4214ac03d2a4102f62cd93a5211e046c256871d0179035e2cd8445095a4e94847811b0e86035c388871d052a142c14e84fd0a2a10420dac197036916fe0bd8fae8b1f053c7b2458b82f6473a2c2c29d09f112de346867d096d160629e8d808a2f023428b832c8acb53ec7cd455b866a2f1a2a1c53f1bb104ee011813a8a7f07ac7d0453d83d63942195cdbf029e329214fc14f1b7d082e182829e825308843db8093000a1fc44ae8a8504160cac09443a382fe0e8c0e344898cba0884244453b894a0f4229cceaf02aa3bfa1ebc21325750476258811d01c90d0e30083d6821304241a140918cc22cea022c09107e6011422785c70c9249a45d5926f1b02015c4238e1d110e01e4a538e508a53551c74c45038a0620ca253c441151110b671290f31c3d0f8610b8fb28793111425695c107910f16282893a81230fcc93788410f6e2eac0008091028a113c026926907c201141de842d0a52129cac9914b078a07a46df89e71b550f1612d83e1078914a61de844f008a0fcc1f0926917560004937842d0c92226442087b70b8e14a429c853b088214f42698b1d1ba114f66cc8ec722de452c750453b9bbe134c7654539889e19245d580010b8e2c747ce45298442573475e84d31ba110b693788410f6e02440a286491132166c216825b0a5214e487984a92836377c6df814727d634740a68f1a8a73096c1e24529a9520f1427f8a6c885b166c294842d21e612a46e88ddf1a3a08746e9442d878a17f47e087ed085914a611083c521e6374228ad20b22f513ce5ca922289c7096c205954689af16d44c444a79d8e01e46ed411384b608d4089415f82be051a11dd1fd0475122e77491c7205111de35280a6885b51ac8d8442ba2da5242211c3b304590e262be92c50dba210218dc6ff0972253c2ad849b0eea1b3c27c42fd84420c6a100c389039901ae420895d150901161f9806b07c201144f18ec080d7579c022c04500d642c47b040458402011417e806b255a111c0be844f077a00540a4830126b22b6427f90bd12d90bf603590b108590b9e2cd83ac808b0f840358201008a113c1de8ea127563c94283883326ed080603590b100d60f640be90e508e2104417e820108460b9a100c20108563e6c4bb8fea885b08047ce442b85fa11c403590e507b210440be842382922b7217ec20100d6011479392571e310b9e95692571f6909960f58daa840301ac22783bd02fa08041329633091509967b0804504ca568478e4265889e0804035817d21ca111c1de865d08f221044ae883f150a523c37c897d1bf5080603590b104ca01ac87282011b7e07ac01d87ac84cb01ac8588fc108e201ac87283d90822096c0fb89c9040201ac0be847121ca0f64208897715ba05246e9420184b601ac87281f708e20f642088045139236aa0aec14903a901d62e382fc80d701ac100815d00ea3e8c03c82e71d8d01d60ae860500ea096c24e415d840201d4035842b1f46429410780471fb219840ae420180ea01ac10090a5041e09946ed803b0f5d0996035842c840301d4023806b040218bc7ec420180d610b40358ddb2b423e8a03acfbd00d7108c10084a700d6011c9b7844f1ed209947af406b808e4dbc047806b089e0ef4282807509ae52c4419884108ee080c7d944d7a14a083c023936f052e3ed203ac505089e0ef491e804726de01147da83011e4e44946ef803b00e9129e7b082010a0a113c1de923d1f810806211820123223d82100c4232322108c23892b507b21044114862f161200dc25380b70a0a113c1de8dd500a201d41009124894f011478e4435822a4d2a211c4351eba10d42118505093a113c1de923d1fd5108e21a84a7008e50b47cd8423214901d6028844f0fbe1f843d88827108a01d2253cf9d086b10d4253849d1ec1129e24e83bd089e14142458fc0886b198421a84a709ae00fc224809d041e057226bcf61094e4b2c42087dd224a00fca16960e894f56842538dbf008e568496588410fba02dca16939b1ba5129ead08dd48917197493544358916011425384351e56134c7514435894e011421a8f0d09a63a7a21ad2cb1082141421a415d881a0572253c0451e12011478c80451e3a58dc6d592cb10821f749c0800327363c6a24fd637045d1276b1b9434891701149e98f18886b113cac7442d808a3c8a215d2b51fb10bae02b82ea8847083c14b441ba4b6111c84793a506b60f22022d0a900890f268fc949b13024fa20c0c163237d01161f98181008a0f2420d807924563b9220dd3c7008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3efc7e884e12c461932270c0431fa20114270903b1d322e2c3308f0322e2079c109823d04da4c943fd800123891c6622a82cc8e2b19744ef44e18cba010c2698ec909c245c41188769101208f4609408183ee020457d46f587fe415c99594eb0b564572040c0811bb91bb61ff928516a24194a7544e188aa0114270464d808a3f22312c24329cd124619984cb0f2a1bb4248832c89d7166498144e1859a3a12202c645048611845da88c30bba18da192c25318cd0a3e1188b0c836f0884542823d2986272a066c21f0e0e3802037c74b09d6074c0f984410e9601bc32380cd1f5e06dc3a3918b28e2533c15e862524620c9437a94c91fe906de03786470e7204ac0f981d308821014021840d07a21384392406f82561d2c0f9844100de533c3bc81b680df191c03787248257074c0f9874b051e191c326873902560974879840583ee150c602412b8e96191c09581f3088210143a086ef159d193632381d30e7204ac2bc8fce880b1d2c663876b0ec632442028cc480df1ce43a5806f0e2a0f649c28cc089df1104a24916b2bfd13ae12e946889ab17cc90584a6819b1d2c0664405880a248c2dc949483a71ce42bd81d282571d2c09541d38c9a1d2c0e9825d168d074e3268b3b008a07cc220874b00de2d1ca67871880df1de414e84ef09c213ac38a84d518f62d746548ca727ae32ac602806f03a51c5627084eb079d06de0f984410e96245c0db874721b21ab416582bd051a07e403c919708dd1c26168899e8d7f1714a5946ada8e21d04377832c8ac711ac032873908a215ec41f8399244220dc11c85c520a2158c1f7412b9966533c12e87790e2902b60a68217060223e404b82390f7a1ed405687a120de062c0954639842646220f9cfbf03e63eea304c30510fd0e66326860886d7101ca7141f383e61d2c1b5874122fa1d1c12e90d903421dd40594313a6d23caa0f9cfbb03e63b2418983990c9a090c1298b1a86270e647d281f3862615ec228897703e618e475f83950c9a11ec42389a923e918e639c864d08a215ec121847b0c72211a0f9c3991d7a0e6418981f321ca1934228857b08f620fc83990db1ba107ce18986ad03e625dc32684510af611ec42389a91d7e0e548fa41f38e721934228857b048625dc23d8847107e20ec839913d2396112435f87771ece07cc6ed46bf9ba657247af46ad87323e7223bc04f08ed0c4e1898fbe8c4f094c5bc431387321934228857b1f3a0c4c3138e1c86271934228857b062611ea313c24308f61826423888721f117a605b81d48a57166c1e4428f8e72191c1478b4687333eec1478fbf06d71934a33428f8e96533c3a0825d21b219f438c8303051909562829094819b0a3ca6780cd04aa191c1b583990e4a041c491439983ee150c57d436ba99e191c02287250c8e110449184050b720f3c27583ff0eba2cea147c7190c8e1de41cc42558882089c1d78627160618ac2dc81b70c02095414e82bd0bd103360668719299e191c39240cd851e1de414e836b0c8e0e645a28b23080a0d4c09080e516722b8429580cd1e450dae14e862722fa1ab412a8923057a0d8ca39836a851f0a3c0fb877d0e32533c35f87090e4e150cb0a8609168a1d342958b388efb07dc3bc877d0c8e0e645a2874d15f62ce41a996150a562b823bec6270d5a248c3238398851f089c1d7862722fa1d040db86ad051d1dc66198c470be231421b4cc8b06d21df43b8875f19891df61b48c8b19221d5c646477b995e179465647438e863a323a6cb45168e1d343a88b4309c22cea36ec6dd21720234196433186622d123bcc7470e820af433e82548eeb1064aee433196560cc459146bf837e1afa2fcc4bf0dcd04262fc8109028e3d1a3aec75d205a15e48174385870a49ca195c08f06551dce32594b4874316641d0476788b22f723acc2150ecd1b9e2368758892f006c24b46c98d921b9a168c2c705a10e5e2228396878f111c1e341b9811a06e2083c40d020d0c8e2d183228edf12b4a80437588be0dd22a7c4510a9d1db622290588ed318145b247678c8a20d23b0c74b187d17b62c6877883a70b7c0e945e18c9e2cda168c2d121f5002681a8f8900123bba084c5f9029e051c78740f98bda13ec2f080f902111d762be857b20691d6e7388f77029e40223acc1a3226d1d5609084fa8e9f310c6158753188117e67418e330296391227ccfed1cca17e47f74325872a0c92248c6c90dde1a5c24a849109f1125e24b801e851f248c9eb828e803f007c2644713812a05347c243098e260c241b147198e321d3c3b4876f16911d3e5968761165d1d1660387510ec630223a1ce471d1638d49698e228e77406c2bc901c8cb31ccc2be857b06f6200c32c47339c76393c0a38f168e6315dc74d472795ca2b8c3b08ae08e3707ac57d46bf8e361afa392cb43168e1d345a2471b8e362d1c3a88b448e371db43ad8b4a8bd30ebc2f446bf8d7e2cfa1cccb2b07322d122e6c5cd1f5d1c665a28b430eca2caa192cc7d18ea0c946474717902a00d238acc150e2a32d43b78c888e2b1da43b38761190d1c3e5b58b7b16fe0c7c5be470d838a57ec0e6470995fe581c57e46fb980e2fd45f646f78966039237acc7318f20c6464046f186da3eba373c6b521c117362e68e8b02ae38d22e6c15902a63d321b6d54f0b9a3a2a1b4cc8b216a32bc3ac8c84836f) (ReplayFast.packedGroup 6 0x660bb81170b4e103425889f1003200bc27a44fb8b4e19547f385010aee1dea239c0451fc50f7e08d83db82ee073211bc0ef1f4104de20c8425068d04a60778fa9010204dc0948fa11f360f6c1ef8219008a08dc73243df84360f7c11bc5a107fe08dc23943df84360114228959b1bc90f6e2288e632b3a378a09bc12921e63e8402281290b42398c7f1821b046e101c2394129826e39442288f9b043604a47f3865523d237a47cd8129043601147f7805f0caa11448858f31007a48fc44c87bd133650042da85db0be251244c4854f083204d455c4137826e3f921e3c63f05c504de7338f9b1fea0564383821b012a1eec848941909361ef44cd81371bce08dc29f8aea851f0fdc1ef4137931216d430841298436041e2808577020d03be04080ef02520a3c8158137078e056e0c393050766056a1e3c08101de04a4147902b026e14741e38a68826f04dc390901f08a216840bf83b30f361c9c0139305203e39f426789d30cc21c841d985a128b6106480f83db23d237f21edc045202e017cafe872507d23ba40c586cc826f407c3288136851f0f6c077828f0cba13ea3bdca8b243d1dd644384048ee352646ae4763844248fa166c2cd1dc10a3e09494b907b603bc3b1865d051d1d8e1108e5485e74c743da8a70826f04dc553415b804e1c84256879705e6056a1bfc167254e071c4e0837e8eab2e4c5c88553173904f69d284ad02791c9e118905b06cd1c960b388ba8e3729047a246a992ce21c400594c0825303bc0408129204a40ac80f85a7012315dc048432584860c92353c001242504a607781291f79179691b8ee08b7f0fc446a4129810204a41ed44fb83ee1c6c6ea448f8e6a2d1200fc4fd003e13ea054d151047a1f0c054401f891e007a24fc0451f710f6e0778fba825319749b288410a0211441ed40ef81de04a424f85ad808a3f2a24fc49f0eba127c0239203025203bc040866107fe16b4a178e1a8b5b169c0fb92e317d615dc7ec449f893e43cc2d645bda81621022d6c0ef0cc204a42de449f893e03bc09480810b5a3a543309365107e41cc2bb8b8b1c4e3a742008043024245c42d38b590b7e3ed48858e3902ae17f424d80cb26c60ae463b45bf9d3a169c0908b5900da0c5c1d98c850f5648722d6cfd90cc214042bb845108f64da4420883f0f6e20dc9e58fb500da04847f085a7076632145ac87ab020a0b942b090d7103a49fa2a8c3ff0b4e326224fc49f01de04a42a886610b5a169c59d45bd83ee4b8c57d45ad9d3a386c9bf8f068aa303bc33080ef0102114424f847b108e221c1ff84a5a78653aa24fc0ef0252020422885771d2a384c248c0390cc20fe48d943cd8ef6326217ec17d0ae2083c1f883cd08f21ff417e4129893a04a2216d0572636126c1f88b2085fb4c6c874854484cb309c42080071065097e02286a882530204077826504be04a426990f3008a3a0c65c8e2084bf2e2c094806d0cba114409082fd258a20fc839842d043e394c730825f1c3910b65c5865d046230f42d392371c510bf687981290cba11442bb8bcd05f9097e1d985a7190a2d6412f87ab25d50bf65c5842d008645c40f3855904860034136923b0ff615444194129844219742288129232e134c879804508a215dc1668eee82534b146138841000e00f43db81290129099613282fd1cc110860fb8afa85fb099407780811bc2114401c83f905f90f6e47a883284cb03bc040826503ee169c32e804507b612a498282371ca629fc5d7435982ee27d2132c08101de0ffc2d3826509524c1411b8e5308e5099632e85a707fe108411082650092046c90084b109fa10641ea912f07d6008c1ac8b0c84cb19742d38265084307dc2c08bdf17d615dc1fc8d8c84cb07dc32e82652c2a2bea132c4510aee4da41328bea87b71974228804507b615dc545823a87b7380c741822123d10d961fc8da084d316840bf83b3004e46dc98240ef81de3f4a0eec213275106b6006953c8287526414c814282b7462c1b240ef8cae03bc0ad85bf03ee150c24f8bae82b703bc2a181f709c21c92077c65701dd041e0ac909304d1009e2d08721004d03e60cb962881df010c206812101de0224b11915b25825894a9d84a500ba007c8d0849109f503be07780f900be041c20684e102b6512420c813504621dc20adc4e1081a16aca9a84cf046230cc62685e518a103e610a804301de017c1ec840d0242041c258806d22ba512420c8135010608c46108c4718662d5462886a707f620bc0d640ef810243cc083849b0962056c2528121081a010c27080ef0462311c61980f90bea176c5d78c4d17a6077207cc4cf0992016c07c40ef89c2042c08380ef22b9042e11889ba81df16ac2d6808121e6126c258815b094a0484206804300da007c3aa82f3046230ec6198b551842313407782df07b61f54085415b8aea169c748815b2089041e0219109020d0f463938e8a820f2624206804307a21084090849109ea13f408385bd0d2216b400f44918b4e3f520a1c46b00ca4c54a758135099613442d5849102851d76221941322d651223a6c40d22b644fc023808900b22a5c8cf9081256e075c07b96288b7f083c10f85bf0ae11c9e1668ef682b74afc7a940db88be0b32041c0db02b6020a24bc231186500be017849689c3088472c40819f4a13847e8866101011c961188bae89c3)) (q (ReplayFast.packedGroup 6 0x12221b5c36b00121654048854d0cc2045c061806d15a6294459d436b801202441b58045242e3ff21b5c00901220dac1b7c04527a10dae048871500120cc690b80451ce9056e90b8e7081233e84048815b0011075e01f8449013a022409084a7081a58948af862303ae46844d281f483fb0fa49c6871682b7471c129803f2c463f142e3864b01e631bc2e981fd00ba1f4a048cfa11cb20244004815b028a0cc4a3785091f5e29d41b5433182b600248e3833101fe3bf2198c36f0b2a0ecc0a28331033622ea198c58f1f9d056e7ea815b012200248e385950e3e0ecc64d879b0e7a0cc490b84d51ad2443c68c43318012056c2ca83b3238e15340908ee3062e01b4121864b04a60cc20adc00902b63ebc8e392170bbe087404b87b520e63f1444f8ec482b73ebc10e809123ce002490b91c72326056a1d0c59503360484a7e400388b6015c08b8177038e062c279800323b50dbe37892510b990dae0a681531f2e49447a9433582ca0722177c95524a20bfc38d415b82b6404211bc11707b5024617780911fea43cc7f2409185de00242c892170242471c2a6806d066a024418b8253046e0ecc079864b06610cd674590f31ced0246048904321e6407a048c009238e485c7d78591024215340488ef721e63b8a048c21d0122051404a83258eea1ef2048c2430c8a02440a98626812319140368091029a0c9444f8f451f0e477481643258486191410e87c30f9225744d492c3066a09ba177c0090b22485c09091c70a9a01b4129823705de3fe473380f3064a0c5c1d9863f06610c967d7815906490bbe00491c7242e08dc12985910242153403682ef062e0ecc1b58e8f1c461914121833086d7094c07983310c8a03fc77d433198ce316c5ab858305ca21bc94a881f20c50bbe00491c704a608cc1778cbd1d1d0bbe7d7815905dd0c967fc8faf064a3cbc01e83c6864b086c90b8fed077a471c76992511ee21414a01848c85df087490b91c705dd0c4e26b8bb481232e4c0488b4e85df02543da90730f7a266ca558efb113e40c2153d0431fea40b477b845b07a108de7d4904b20663a446358efc8123292c2c1400f854e1bda004c0092c4600640048449007e027410791d102f60514ad195c9001e3ea40488f9a83ab0c0440540919096439411b8fe3077a02447fd8f31296e3dca048cfe3052e3db2007c01900121124ad191d102f6003c15882ef007e027411b84a70d3219847db8623037e0cc2007c01910960bbc0048449007e02748e8817b21ca57240078fb31f6e169c0488fb0801f439400780452025003e1078145008a0c1400793171ef5003e11f91411f923d8c00781d4860b14142808f8a85df00247d096230032002422491d102f60514ad195c905de08dc7ea42ef90963ebc7e28fd10c96171c17783f128723df479d8ee30d4a4ffa17ecec101ff090c2308213060a22943e186a68013006417e90f300861104206916f0692126c0048e611faa3f7c79495a71fb50026021840d0692126c220916f09a643cc09086050b4e31b407f846f00120c4c03b8045037a3a0c27c8e211c663a14722824325a50c4e220916f21e6388c67c8e67048606f43a1400988de010c20683490936129c2dc85b7088245bc2f990f30c0a0c4c03b8045037a1a5c8e184f902121c2c315820f012a1ed43db8009108257947e440ff881a04842d38c6d00860d2425385b90b6e17cc220950900be513c1f69387099e109c21480ff0d2e1c2c31584230f3d0c4e220916f21e611bc1898d311fda3fd47698f2f1fee06f4ae38f7086273b147e886052c76090c237844122de177c25385b90b6e17cc87981bd0d2e470c385862b041e0c4c04987b52ade3d92189d02d1e9a3e440a393fe85fb3f0c25780190626398c20381210b4e0c94222871d05fa02f4a2d84fb1cf638c470f827d286e390a192cfbb0b4e0dac73c8e7b1c3e19842bb83248627006430284af1f7601dc20381210b4e31b42188313088a1c7417e80bd0742516c27d836f094612ac8e1862b041e3fa47958ecf239a3db2189cfbb08a63fa47f386490aee442c1894431895e3eec20394e304a61a943288b1a86df1c74222840718da150427e84250862142c36993870b560dba2a7c54f17e63ffa2a7c159193914fe29f8fff029a3dfa29fc15918e113ee203928529d6419430344f5808a4062257c49f1f75057605b815c85fb11142d38347076605fc28695132ac5056e7f2889f1dc5050e3e592e8803303bc00c8fa6810308641574019803203bc7d4808102b6011c2218fa108a202242d3823709ea0bf490183ff1bd2415c99584af02863b54027865507f213ec23c8a4d06e90bf622880451fde12a4a08931b0caa0bf227ac4f51f4113ee32a83f90aa1056e0778fa9003213ec7f3815b156513ee04080ef1f523e842d385772c562cea134c0451f3d08de3ae803f0112169c0909625081a467ca9d805d2342007a094c17b0bdd00660408237025203bc7d48269003209a427d401981de0064040823708a214fcace8de88a7f13d47d4413787fe05dc9008049023612c44fa841907aa13f4011912f07d500660408237025203bc7d48019026e43cc27dce6909eb14042bb86550b4e1dea09bc0191cc504d60228e64803300648798137004e4c14239805f0269006627d80432212006402284511fde3cb42bb865526d1) (ReplayFast.packedGroup 6 0x39dc05482210012196c05c8041221202b205cc00901723b8c8e3873b20363cec7be86ff04a902e6090800902ca3b8c80d8f3b0196070a056c009015a3b8c8e3901b1efa404480e86ff029e5084aa240ada3b23b12054c0091f5e1c0410f865b000602b490b80b9017e02a477188b51e763df4ac4901c817f43349d282ab211d02e6004874b1e0102b60048faf0e02087c1ca865b00061d2c05c80cd017e3b8c79d8f7d007a02b205fc59b0242143c0b380bf249a03247d78ef91d52054c5cd8b87156e0e142648754819b3ebc004874b012205e48ee91c71d72053452a40b980123ebc3a58735019a173405c86f0819b1c046478b9b037e32c439d91c71dc502e68ec8ee280073f4c0018e59242e036c80e40a98b36101c09080090e96059c3869007010901560bb8121001e01042cd84ad2ad9000e80f8e770152000c004865b00aa1644066817f036e1be42d89529083203f405c8f3a81fb08842c8812103360bbc9528763099a1ef44d4837e819b002432d80a3036e1bfc15340cb8dfe0312054c0a91ced03262c881210336059c0e240a98012196c7d78701036d000e004865b00aa16442a6812100da030c05480030a3a04f42708b55187a15fc08240039cee015405480a300120a9c110817724a2196c2c886ff1efa4044282814f16e62e6c1aa800281534944004865b0b221d2c7d78701015247e49d2908f08321adc39686e514860694193932f06d102a6004874b0de204a202ac05501523a3c7a8803d236a40c2062c0c906aa24f45aa8b73018a3082064cb5b18a62e6c062834f18f102e632d82210ec6051c3de8b9313521dac51140a99cee31ac808405580aa00243a5901b0123010409080b880ab002480f865b015204840048055028a032202ac0090dfe02a428e81210e962b4c5a2809101fa1cd41ae8055019a2c8c0658b3881fb14743a58b450122059439a40a9801202a432d901e8153407c061851d08960484004874b00da1bfc07e948b02b60514378836d001e23cc5698b45020a1cac3e783330dca1bac407844d168e2c9c94381270151056e37f851d0e9604a65708b4502ee1cd207ec6ff0a3a1d2ca2a84b3168a1cd40b5872a819b3d3c71a8f111e8a0884175409181223cea064d01f0dfe3cec04881551ced024628e874b169e2e6c02a8b8f01921cec80e8bb31ced01564a386b52a6500260488055019a00243ae80451f9900260048055019a16540eb849c819b033402a80912c4613d2066c0090b2a0154872803f0122471cb11812124aa04a40668449013a094c10780fd1dc23b9475a82971db503f623986612b49033600491c701220154b1190e5019a04a42ca812124aa15342458ee11d6a3b6c1de844f29623b92067c3f31dc1033602a80912c4611cc048800900aa04842ca803f238e19840668243040a2c6c02695cb25921f4a066c1210012471c1f8808504862c6cae592c880ab02440048055008a485c7e64055812201543028077001203f40488045019a033c00440cd8012024402a860500ee033407ec40d0882010c1e985b7069216540908c6d20e21cf438587950f361b5c1d490eb233d0336004921701220334073c0451cad03360048091008a471c07f8ee080ab0244004805506d6015406680910012011407392171cc9039e0228fa900da048490b8f2d007a0a748798fef22961ed4837864305c63e6c1d083b301fa3dba02ac09100120df404880e70012056c022865d238e485c12f8cf11c4211541218253042a48dc4e880550a3e32ea0adc09101ce033400480450cba471c0368121242e43cc38c8ef51dde3a9c38a914b1dba1ed41d083b320de3adc07ed4c522ce24b43d58a2c81cf0244004836f0012485c04880451cea02440228009242e471c7708455059903360488009019a0c4cadc80e7008a485c7f740e78122002418980cd1f52039c02283310b2a19540ad40e7819a0024048836b019a00241e880908053045c020840d09620cdc07e915f0052039a1e8cf9b008a485c732865513bd0dae0228331a42e3fca189c0cd0012024414ec045019f485c7f140cd8122002406680cf062605dc08ec591066e0a7408e4313808a0f441b5804506260cc21e8c37d0b2a19740adc177096208c43b48c3716e6149c61e40cf819e024402280092ae602440678009008a471c90b8e890e323bd2067c091019a0024067815a86d7485c27590368663485c2758e8282b7011490b84eb2025033e004809106de033c00483310121033e0049217019a002408b859502ee0ecc0e3818b0122011492891c71dc2088422a920f13360114067814f1ef5033e110865d12a22e4c04a80df0f690336004809102b63edc06695b9019e0114aad40cf808a55cc022821f0e2a0f42066c15b001202441b580cd019d0dae0229572819f0244004815b008a033c90b8e88819f056c048800924a2045c2a6806d242e3edc10f87130f6e210432e804501863e3c0679039029a11ec0bc8a51169d0336048800902b60114ab9851d0e6a3edc32e80cc82b7024400480452ac2056c048804500120dacadc8b7702b60244022800906d60c4eadc91c7242e12c41898eee82b70244004815b06fb0114ab0415b81220114004837d02b6011410f83d18e0e471c90b8cf100aa38821bec091008a00241b587150cba56e492891c7242e1d6c76e80cf06fa))) (q (q (ReplayFast.packedGroup 6 0x3c473886491d0a23544208855107e14042bb84530a3a11c48fe912900de39143338e890bce1ae40a289e71c6503c6aa38227075e192474288d5107e20dc42388870a0215dc67a8cf108a6147423891fd077e01bc3338e8928821ce487c85c91236158411c824701e212f40c5828510a258b440682d903f101be742806f1516169c7444105a3223f2a02ad4db00aa011404780fb957e21043db869b143d015602a8105008a3d8a02ac3af008a070c08d80551a7a03ea07ec0fd008a099c76140db9cae4294af39637041e036c7b140fd81fa01147e5919100863882088d0732bc1042e8e1851681fb011408580fc80ab011402a8f4a82170114024811b096241347b181058d862afa07ecabf10821edc8a58f1e817f53ac032808b0886011c995809b0b8602fc45a40fb832e58b41d7822703864aa49ca828481ef11442bb855e81db19541fc88d5107e508472b40e588d228e42d740e18aee3f7206dc2af1f59017e1ff86c520ae4554034918480bb375402e840b00bd033e2bb88b50316459cafb87e1097221142df931480bf017c06d89e308a6033c072850501c20c047e089eb239e18bc78e80172a8e02dc9778fbf217215dc62283bd140e4d9c7dc40e19f6a473c31780170c92492c0708fb281cb278c7b040cf80be036c4f18453019d038e7bd94211f0103862bb804504763ff49b388e881b7278c2c5936f044a05ec0888017013e1064057818b2496114c06d8f831e8240a40a58577224e20fc1fc949281b7190c7b0850524964bbc69c8fbf0e1215dc4428739076e3f0a067cf6101023eaa02ec05d1ca9032e89d924f2925017602e8dd48107192494d405d80ba017e0218ec080bb01147dc81e12b5e4d047b0405583c2452a021d18310922afa014c1e1222d00260228fee800700bc8798003005e00a490b8055019658dc073400381b600bc200805f00ba00a400186750766010c2d3917100121c7caff84a70106187ca2780cf06c5036e06d805d00aa032c0018675005e00a4b1b8043027218f409084d3081a169c636846f069206f424d80451d0a3a0c08485fc81b7032c01780292c6e015409a802f09a6015406580292c6e097c0228e851c4232e47434055805e43cc0018675005219c438f802f08820ecc02180db000619c433a802f005203842ca871f0766010c09c8121081a31b426a873d0f321b5c02a40e180ba032c001863d1096011405480e10aee3f2202ec02f00ba000a070c04526d23c7a06dc05f080257fc8f180832892187c2db85a7242e45c41b1904f019f462c5489534819700bc01496371cb200bc26980ca819b1e8c3da90e681973e8407f8ec4819305241a5850703a903162bb8501085902fe07b803480bb479c338405ba14a083c3094029805e010c8848003005e00a402d8009094e187c85280e680b700a4017800300b6129c30f90a51cb1016e01794351cb200a601780030cea04e4047840d0242169c63690f3008607a4470953b0052017402d89d710ae07340c4819b033203ec00f402f9f3a00bc8728e55095e00bc87282fd08d622d405f95fd061a08b4ac1960f160902fe001817f0bde19d2017c02f2c4612ba017c0bf005e12ba05fc0bf1cf203fc77240bf80063eec05f8e1f008a39d431e92171cf64d94280883f20e606b490940bf9f760114001863d01fe3b8422980bf1d4a4da42bb869e817f01148858ee0817315f439840ad84420c9404940a9808a3f1a04cc5051c9502463c693ae80ab01fc042805d03e900be8e381210006101c942931529d6442c04292972532130426386750dae19fc2d38af8801319c4001c09121e601540488003005e1104a2485b70b7200243a58647080257fc3ae8043242e45c494881d308a60c0ca27953509960264749857d0799026679293c51fad024601780030012485c0f9406b843a3c2c04a402f805e09a402acfa1005f00bc2698430805f00243238253047e2c6a001c003232e015401785ac80ab3f4c017c003093a000c8cb8055005e09a202acfa1005f00bc004800309a643cc02a8e1d1cb611543b4838880ab000c87984d3005e00241109197008a3f1c7618455071100be27080090cb6000c2068497000643cc7e7812109c2002432d806d005e0f641fd805500d500be004874b0cb6138400190f30dfe3c04085802e80d720c43ec806d020a08c45aa402f89c2196c3a5802f1e4201560e08e58805f10340908043096205dc07180e5023a00bc2c240039f3a01ac00180552c4616b2035c00900060154048866321ca01aca1c91c707e23efc483884112ba3ef437f8a8480d7588c33190e51dca3b842be86ff089e026403584748133588c0674091a1ca588c02280a3202615f42f240559f3a3f0472a8003001201540228fb9242e3b0490c8fbf006e30b202ac71900073e847e980090cb6000c87296230242406c80886ff00aa3cec048817b26da083c0628a85039a21c42c88ac28123439480d86ff0cb61d2c24740558006439480d80090dfe048432d803f215e10740488055168902460ba901b0e963ebc39a83951736323c0a88f7d2abe03b40b44055807e05d404c812106b60d5407280e107be137c8af4003a03e000c73b80090e96088405480ad02fe0154762859b0242471c9268f3b1efa4074ac494d680ab05fc2cd8121274a423c02a83510122312476240ad8006) (ReplayFast.packedGroup 6 0x5d476f8ac90446272a0bac0f708a61814238866d07f2013c01c927526fa226411c81e7041e0a220b4c0f702d23b7c1118365283d05a607b845307f200e423c888b1132210441f810104461edc8398fb3222e50341dc85a7028a544207bc4531c4a3a4c027864301ee041674b87392a0903de321874b077203162d383f9009e33f467f847924ea20fc839940d2222063c72495e31c6e00ec9c18261142e0dd4641403182fe166c01840a5844e0ec4aa9819927ca0d8a04cc64901320312018c03117c643fcade4099813202940bf84a924060ffc5a8828b0b360412052c0431dfd02662f5845302d200e41fc8479108220fc42187b720e61ec488b81451d8e013c93692db1116029411c81e70202062c1ff8169044e11041d7817501ee02640c88287038e18741e783d30996006c00b947707d106461d791e3044e527c0c8819985724374ab4828483230ffc22083cf0c5a51e451c917482eb462c9fc871f06cd05a60218e2481ef1c7c07b40c5818a397c229957d23d103162298169007205d425489a124060ffc5a88499023a15d494d91e92aee03140a98ebe82eb05a422980391f620fe458b41699cb604f6254920307fe2d4424c859b023b16dc2dc84a9088200c4938920a820b00c487f80172b7a42fa04cc4530132478c32c881a813300e4229929b08f6051c41f883723c60dec3998f55255e3aaa037c7b704ed012602481051bc601bc09e80451bca50a40228de50c9204f44f18dc11bd64f1c0678dac80df01240828de31b0604f404c8ded023a3704282814f008a01bc6f2857702d1047609e80451bca05a409e80451bca11ac36780651b0614742bb850100de0474b174099809204146f1813d008a379404c8169a85237aa04cc0451bca478c6c184530c92026209ec0451bca04f40288dea827b366c1298249119a192411d4105820a01241344105820a01247ce4105809204a408240cf88a2033a07ec0fd20ad04d61ff81fc82530ffca71411d836a06e40ef94ae820b01240218ebc80a3102c076404980a2012402e40f78cce29f204dc3f3292501760228dd68093014402e809b0106102c02e8051013614744319341250a4d3c1608049026a04a425c88b5031608e42298105023a03dc0a2816907fe53ac2e294e7110e211c9af40f790c64d0445a818b0a3a4d3c0248135250a0b0409484b908a6041408e823924860ffca7585c529ce21fc441886101ee363c6e6821b244d047670b8dcf0d6236ea082c51d10c602fe0828a0280934d0445a818b076a218c921851d08a601242a58189023a02fc3218169027a36146e18daf0436223a09ec707027a14c20b4c51d076e386209ec859133625d208ec51d250a0b04094928507fe048ca7581cd09960472024d28507fe0124a7540bf8a3a36447da8dcf0656085c1809317082d026e05f9637017e464402f95e72486011c2218453214a083c04d814502d215dc09e86431bbd05a67d98e17055e373209ec453085a16d416a8dde817f102c09e80ed02d202fa0b5c5771bb905a61ff91e51b322ef46ef413d881635f40b48d910c8604f40768d8e82d3192409e80db1b1d056e2818190827b114c093d365107e03c68398249232a47f205fc64908a6377404cc57726d236aa037c64308a6487c003929a80ab28e407e405180ba014402a806f01070ffc05f406f80ba0154028840b00de04d41ff9315097253ac2e294290a3a4a1411c810501e222d40c59341010615dc7cc8e99078a3d6a041c8b503164d042298127007202640414105a50a4d04235808b25321464082413589624d3c09186ba825311ac032808b262a0fbc94c85c30a321a44b06832d01820f2c01a41279d323934afb8e38823b11049a2410b80720b8a078d4e7110e03c2082d60d234d03f622085b9021503e618786f30db901be032851d10c64d3c9a092ef250a0ed485c823907fe53ac024854b03120edc0378fb71f660e644ea404987fe0124258906507a901be56d8ad906320c7c1b9405580aa58dc021805500a2102c02384432bce42948c8820f0136051476586431d6214141ff80ed0c261c1c0378fb281e3211c55f40cb87fe14ea02ac0cb00a903b61ff84690d8a130c2c891551472005c03491850b9e0f4c345841d220215a40d2890b00ce04544fc40cba9b6032a072c31b0ab9038685987ea80ab0144205805481b711041ff80e480ab0154065c0431c3901561ff845300aa11048f18649018a032c0728ec8819715dc9b48ea0818b114c9dc95e080ab114c28e864900aa4ee48c18f03276e503c420853923e502ee05d83588133053c0aa8f1480ab4d9441f907323063b2a028c05507ea0ef404c80fd214a089420580510c86537caa380c480ab03f4205805100aa02e622980da8133102c07e805100aa026405c954707ea0ef432194df018b3ecc89d894112e902e673883f90172551c74240b98c86079446a409981fa102c028864300aa02e4aa383f5077a537c68190010046026205cc40b01fa014402a954701da3a12037c64308a615dca7480c480470ebc0cb81c32c5a045497780232889014603780512322551c1fa80e101950146037805501e2551c02883f5077a192406585c720021d9ca6f85750172128428287370772199c11c8e4b0f3a03e414686d703f103c61fa80cb0aee14a2037c10500aa3a1c02a83f92a8e)) (q (ReplayFast.packedGroup 6 0x33c06f80f70126381207bc14501ee4c8470140f7829e05540ae8dbe81bf002402e804500aa0884094848903de0fc42da80df1c0a15dc9ab8e0281bf015402e80090442197404a87bd13361e843da848907e204a402294f31c06486c06f40cf8012063c02e40938af606da003c453000e002402e804500aa0884094865d258a03dc420884709fe1edc4ae89a9110e183430780950a4605140998239220e4a1470140078012017402a8221025219740678841107e1edc4ae9073247e024c04a8001000e487c0a284ff0c1e148c9098d9502d23682099c00900aa088432e826d0bba539a07bc00900aa017413292c480bb03dc094805c81ef04a402a80090cba03dc0b58133032235f40da8d8d02ea2d420dbc671003106d60b5812901ee06446c78d7d001232e402a4191825204cc02a80090cba06441ff905702eb16d40ba4191825236620bac23d0d5215ca0b5c12900be332c076413d8322333a07bc1291b0203dc02a412988e20154302800904b619c432e8198824f19e416f89da80ab011409380551bad049e02a85ad024e002402a81eb0ca2114c022825b07f208fc50c89770d39049e004805508a601142488e5680ab01540da8dde80ab06d409380552b22375202ac077036a0154093813d02d5049e0948055036a01dc0dc81271bb606dc0048047285a05d49b28ddc824f015403b81b50372114c0048d9d1bf237ec328812682d700246ce80ff1b0d04a603b81b500aa06e46ed816b0012033c0df81288373036c6ea412985c23662067ce73001101560da812900aa37f4023920300aa06d40dc8e17001237f409486611c264f1c4f18dbb019e373a0dcc055036a06e202ac12900ee01540da8dd4837350a46fe4129836a00240dc825b025106fe1098d80837300246c3818f8c12063a0d6c1eb035906d6004825b0d7a06d202ac04707fe4c5426091e308820194235808b00aa0f4a0c7c4530ca2063c1eb41b78cc200220dac009036a06dc7e0800904b61a94760804f261619443e287b103d6156452e820f27fa01ba0dbc2fd1ca906d60da8fc10012096c0fb81eb00ca11ac4bb89e32c1e02bc1868aee836b002422984911ca906b601d87c08333096c0f5842083234cdc8aa804d0b8a484c9028624831f0fc425241759ba60b746cc415f83b20de20aed2511b6504ce22a84511b4502fe0b089828093142422280bf220655642568048822319d40f940bd849a4a3a024ca1d23fd00a60b19248801300a46e8802900123e72021c08908d205f451a4009808602f40238a310052012400480290092010c05e83f92c6e278c45a8f9b061a0ffc1e18f7280ab01540fe40f78c0a1bd205ec0bd008600a43768268817b00a402484531cd200e41fc86492bae2262021c029008602f402295911f3d02f601480491f45010e0148ebd017a010c01480451f3e03dc205813d1f4d03de5de80f71cd502f60148043008a56cc7cf4043809200a40218ed4805300a46ea802900ba00a402480bd008e480c6ed40158432005205ec0490052376c05e86ed1b31039e1118294817b102c01480491bb602f409e8dde81af02dc0c6812d10ca4aba05ec029177a3602041c6b321761cb2028d4bb014d00a6014804900a2020c05e8fbd21524ab49d589e31f723d847d58f1d1f7e0ef40ae40bda16244fc0a290a5044a102caf393c72a8e3f1c7b380151e463f5c1de85e881070144014840b0092020c7de846b250a092c03295ab29324d3c0be83b5022a4eea028c0290092014424f90b1015101460148049081601440738ec1088e0224956859b145645840be8171002e083c05e8fbf08d2130c94580bf0b620cbc1f784a30b961b2205ec2491ec204cc7d54051817a011c9018050817b011c9018ec707fe415c2da90a5041e545c088887080df00ec78e4051a3223f62014c04908e2102c028806f1caa00e402280d700524b9c2088abf10821edc88b9351202e1dc405e859b02be3ce2014d34f26820ed42cd81231792281413e8028820b05fc17340d788a619249db88410f6e445c0a28649008a404c431934f2046158c1db9026817f161c98f406f8092014407380d70b36041403780bf157e3a9442087b7222e051c0a981731db501be222859b00de089c394817f0a8e52741fc863d009e114c01c935d111620fc080907323c20712037c59b1f560f2455f8f1d00de2102082c3f9007204149a88ee8820b19249ae883f20e600e42298899041e11c49c181e724da08e408283af27260a1c2d0866c820b114c3248993113103eeac1951481cf010c77240d78086387a05fc59b0fda0f22028c0490816014405f80a901ce011406b859b0952347407d40d788e2551c425941b27d604141fc80d6820b01147c68f4b29f21924a3640d7808a509c78f85bd1ec503162839000817f014402486ed018a50a405f8fd8818b536c72d405180a2010c04cc0451d8501460288049013202a402280c51d861934a0d80451ec64444839883f284903160228ec301ce02a432680451f96506c022847101ae3d8c8368f1e813301242058099081603140828bbd16a2480c00b83ff095210fc22980312a56566a0b4c43f096a44548cd8548820b031470e8e5d01ef506c55f883f20e6444471e40c588a603dc1ff959d08a63894749804f0c8604143218e93075e1d2c06240f787fe195407b803902d2) (q (ReplayFast.packedGroup 6 0xa86156830282f305e425682a08847013c0ba88d1031d10860408204882f10f49f743eb87d6398a203c171255a08b4148832a8207488c83b91d502064b6a0a4c171029207ba1f6c21b07d9100636b84fc87fb10f4af643578e1e0d5c2ad42b7a99a0adc19643fb8c7a196c00c43f38cae013c1f94149888e439495690af0656052412f43f383d60fca1fcc00303690fd600182a687e708549df43ef8436272a0a4c3010a0e086422f80b7029225249ac87e300264dc21f6c65303810fae6c396031cf50236046960487c300ec71643db8a0239ea1ebc0011fd50f561f0809687a344ec81b4051812a41a4a00400188c2092464f821b000a000402843cdac2239d21e5c00305390f26327953e878b090c576421f843e2e62112c17b044a51921e1c0ff1bc503be31e864f01dd0ea6a5587072a710e86282805721ed06660368198804756b40114137a3c604da1b5c3fd06d503be12d80ee82571534095439988b21dca0c1d32903050b4628885f8857f0afc16843899eda0e1683a95928703020419542238c7e088c79b437fa6ea460a1bec665195a428463340ad9bd202b4709437b8492229a1bccdab1bba377c6eb8de102aa140443a94d110a50dd67ec86411fb50dce0ba913d02d10dbe6e880ad1bbd0db610b8249148d0dae23183eb2846005c99f43658cca43521b1c73703164f021aec243113e0d6e90295d486b316242d84093812615aa003c0070de103d600380f486a3001c2e6434f800e14521a4c0070a850cde00385de8663001ca4540f3800e03ca197c00712110cae0038fae864f001c67c4325800e3a3a18dc0071a350c660038d8a8627001c723430f800e3a42186c0071af50c260038d768607001c2c142fd800e3832179c0071fa50bbe003903085d7001c82342e9800e3d42173c0071ff10b8e0038fe485c3001c7fa42df800e354a16ec0071aa10b660038d5485ab001c74542cd800e410a15cc00720810abe0038e8c8557001c82442a7800e382a14ec0071bed0a5e0038d5e852b001c6b1428d800e407a145c00720210a26003901a850f001c80e4277800e4082134c0071dc5099e0038f3a84cb001c7a74261800e3d3212fc0071b6909560038e348497001c7a9423d800e349211dc0071e5d08de0038ff6845b001c7be4227800e3c42106c0071d7108260038f94840b001c7b241fd800e3e4a0fcc0071f2107d60038f9683df001c6e441e7800e3e1a0f2c0071ee10786003902e83bf001c7a241d7800e3f120eac0071d01074e003902c839f001c7f641c7800e35aa0e1c007206506fe0038e088373001c70741b5800e379a0c8c0071f75063e0038fd082eb001c7d0416b800e3f520b4c0071bb105760038fce82b7001c790413d800e3962099c0071a7d04a60038d408227001c73b4107800e399a07dc00719f503de0038ea881e3001c77c40eb800e3b1206fc0071a2d033e0038eec8173001c77d40a988c2092410c83010412029a052c05701d5026623485090659024e50e8568805f199453a84252511002e8728dde800f11c40038093005e002c1c0800680ef199c25d4045839e00d2017c64900ee00bc22a80450016001c7de8fb9242e442c342402f801611c4003802f27d65134005937b08aa03ea03bc00700ee002c238802f256a0292042c591253d01de03b800b1f8101de054800700160e0403b871908e2001c00180cf013202e403b80850016001c7df86552212513401b8c311f79021605c80770132033c205800b000e34e47d58fbf020e0bcc09084071f7a3d848af808502ce44145e140cf80ee023c0058a28817301140058fb88153001c238809384b6000a03bc099014a02a432a80b9000e588c005809300ee3ee205cc00b1f7d02a68728006814b002c72a409b871e328a04cc045000e002c90b8fb88127002c7de4077877a0fcca6f400b800e43cc005405d80f21d3202ac0790005002e005800700f211c400180068017015405480550132001c238800300ba002c02a809b008a001c3028077014a024c324926f26ca0fc48f2819f1e91024e3248092814b464472b409b808a001c238800323221a6c1748e568017001c238800300ba181403b84410016026c05c8d0900a5026e02a805d0016033c23880070006030c06f83af000e181403b84410c920fcc04d93d911aa03c405282031e09029619d93350e3e0292078c575000e059487a40a58c02029206fc83f1046015402e800b019e001ca02804d03d1033e0038441019e45bc75340cf800e11c40018d150c0a01dc0618053844e0ebc20684a709aa4524029811280170114005405385720c22005c64908e2001c00183af08a6017402a80cf0126002c23d8575046e3c7a005c317107e41cc42087f10f6e114c12480f116e2029c0058001001a014c106959302b5024e229860500ee001c9b4914b0aee1edc420935d07e2024a067c471000e000c8c880551cad02e68b7800680bb011402a8fcb00aa026402a805c8127067c7e4405d808a2ef405c4055a32e001e00381291ba9002639c81b6800f024c004805d008a015411081290cba001c6cf88c3176a090c2fa951c800f024c004805d00aa0884067800724062d4401b8b18800f001c004812904b6015430284711c321d2c0db40cf87fe04a40048055027a03b2049c453000e002402e80450252096c02a860508e2) (ReplayFast.packedGroup 6 0x4ed46c38e430a0a4d4c8008e74807b100c8aa400181fe012401e95c5073205b42c680010876119406d908d23f23f9a06dc39902da00f4928804900020e640b6945d009200f4ae2810f00720e2201ec001073205b4024858d08ca42340878039087600f478c881303d61f041f8825902720de406d8f1e821f00f41cc8dab00020e640b680490b1a10ec9a980492b8a00041cc816d0b1a11946fa810f1bf24234928829f1bc5043e0bc804980020e640b6810f072e01242eb81be8093043c1cc816d00020e5c12f804923c60a2212fc39902da0e5c00085d7021e247c0e9410f873205b401e82fd021e089c12f837f0f8a209caa0913b03bd0dfe1cc803d2306097a087c399007a0bf4087825e85fb0e640b4810f073205b49288204821f00e41c240018002043c1cc816d007a0e4417495b90519025604a90692585043e01e810f05fa00047ab95c520490bf61bf810f821e00041cc803d1b760bf4ae28dfc821f0004087839100720e640b69251070a08221c8c10f000257147e0410f80020e640b6803d05d257d47a0406788064cdc03484651472130c2c688bf0ad20e444858067021e27e20bcc39902f205b21ccc1db03220e640ed840d23ca0004179439983b60e5e01e815a86fb48a493141438492050c19c437ba40a54fa1b6c21b05cd05be44f87c9110e0e6204cc597013105b6000836d02da57140b78fc082db05bc1b6816d007a16940008f41086e4d4c48f8f4a82df05bc1b6803d06f6571478c836d01ae0dee0b6846106f6560c0b7836d06f255747ce4379807a3c720b7c16f02d90db60c7816d06f244443e187f1072e0df41b6832a86fb00f40ad91110f861edc3f6837c86f30de4102439786f208140b6818f00724bcc0ae437f80020b321bed51b05e50de601e815b06df578c0c842b18a0251620b6c16d02d1088e201845082db00040b6803d1b5505b60b695c51bfa37d42018451078505b601e82b102da37f4ae28dba82db0dbcae28dfb00ae0ef41118df902da48cc6e2422382361694ae283bd08c21404a10883310e221fc2028de32ace088c6f7436f80ae0ef4230803d1b7236c4204836f1b6e1404419887f080a36b42fb93490c7a36f42e3932286df00f4a0d92331b510ac61588dfb24221f1441387c9110e16941b78de30486015c1ec84610b8e192c1f185e10c7637fc2a9837c86df11441f8939e856300f4ae28daa81331ca43b74021a66e008404c42ad88064cdc00b91550986118c51c868903d2019c99d8a0f25e90706201915508c628e409c866b038107a690683e883bb103c9a44189886e102412c417388124a8a056c3972385023632090f8807b092401e40538bd6057201ec00100a600f4046828c80a7014c23090990f861edc8a587c5104e00f40468001059a35e4a0d913b04120bbc83680ed05d500f6046805308c242643e187b722960574029846121321f0c3db808d007a02b497b832a815b51bc04680530b3605cc2f5822d20da0a1a04cd155266e570c04c408d831202b4029808d230503667ed8fc710523f5a046c08d01b2014c3e187b703ba3f9c0368451055a3f020eec7c5104e02342d280d900a610dc7d1845126a600041e840ad86fe014a046c0d9254602b404681891f4907064368066815b023421c85a501b2014c228808325464d4c48f9014811b10e42d280d9007a0704a2d941b0df20234a2f84510c7a0fbc7e0408d831210e42d281c124ba128c255941b1196014c6a683d7238602347f183f7015907060c480d900a641b40008f5d08a2020c7e041bd8982142ca98418980a605be02792130f9226a40f5864b03b9059631f882881b3100c20483f1014a3ee2056c46100a6028c0d68fe3273e20ac3e5847680a7014c0ed80ad1ba9035e33485f6815b02b4029840908a203fc6e840c38af2035a029c1690006096c20580ad0186023c05180530656054c0c884ef0882080c879840d03d20ac423788e10252135487881bd0666062415b870e80a702b40c8800304b6102c061812900a502b605680d902d20644879815d0406048401e821b085a18fc1e381c1065608140b581652541036617980ad889611841b7803d03b616946738dfd086e10240b78379015a37b40aa824322961ef43da87bb110e41cc848889f24264874703804d01da11fc1858e170c7a1714280863b0aae3174297906501b1112e0ed845303b60dbc1bc8403081258446fa437982de0de21b7c1db07e211540b7c03d06de10e42cf848108c6517c31e8c6326224d246ef8461010637ec6ff8df50e7205bc2e3844b0c6a05fc43f952d12ba430a041c59f18c64d2421c84a914da20f42a0817f010511561f8837908a700f41b74379a6920de47098df91c2a169421b93430bee57d49a9844d0c7a384439c816f1c0637cc1de85c7075e54dc31a8dcb111205943e5955703910de66ef84552692169422980c3086e4d4c1bc4455a6924c4421b8fc108a70fb46ff44518cd2501a227c5e329a5112e19581db1bdd021e043832a821b0564086443f8a0e0c0410b90a7025d10c60aa814f044d0536175808103f904c6146963706490016002914080d70534098812d063e062c899806a87e7084c01c845d0a0246ec8d8801320f10f7674983f31cd1080e00183dd040510b610d91cd031d0fce22f83f2853f0a7c887442983b6000a156d51b1bf1))))) (q (q (q (ReplayFast.packedGroup 6 0x439485493551baa01be03794f11f7101de03b80491fb257647e04077814601d695a925700ed015e31f87668093029c02b80e101b63f0405280ed07fa012402384090bee429489f95e90c7a083c0a28b9901860fdc03a40c3814a03b49da903b1e963e3418280c31fe64d2481f40db80ae029407683fd009210f431f8157008e58dc20483d30bee429489f95e90b6a083c0a280db0c1a21c4411913b060a184c37f87071f6e19ac7cd41579f72237480040e180ae029407685a50a3a028c03b805b03ee094c1e28f9c80af029407685a500ae375402dc4090309015e07080a501da0ff402d8dd700ae3ed4b1b8dfc80af171c02b83bd0a02117c05280ed0c7e43dc914912b07e221fc12186350e72055c11293491f6d055e6f196371f35016e0708501014a03b41fe93b502f2381c6d9863f0e0e055c6fa840900b505e622f80a501da4ed402b81a51b7605e40a2913f1b61069602b845f014a03b40ab81791bfa011caf495eb1b9d05e62e385010c7e1c1ca68922910a6209443f853126c20f8a070c0a501da16940248dfb008e58dc20485f7214a44fcaf48fb3030a18f4107814524860b6c70b407792ee16948c882290cd242348c094630d6645f4397807701c2552a0b1c7391601029607681db009211840e0804f02c6000473d8501014a20cc3e190ac814b058c00080ed03d207bc20181a5014a4d2473f40a582c600040248e7b014a03b43a586ff0e7215e42d2817883df058c0008e7483d301240e0816300020f6c80041c18002058c6c341a5809202940b1800107d502960b180a5000239f20b1c049014a00040b18d911d3203b42d280a52b8a000471c803b081210dc9a98e87034a53c473641a5a6923a742bc83f71665058e0248162833710249a4416381da589c0b1850108c2000497e819b034a454c73241a58336000497e81630a0248a43e190010002484c6c1419b8002058c0768409086e066c6c493492842364c42988710c162ee44a7419b8a0240040008e5682f32a6412e8a9282c700046c7816302063a120b1d62701d9036e904913c814b000405280491cb9029607680a50852000405180db0486058c33281f70b02094c3258bba82c703b42d280a50852153400081630002398206dc0ed0b4a0294214854d0002036c7d481638e7215e40fb858117e21de412e94cf17da2fbc3b28bce81b7029421480011b0603b42d2816308c2028c3a5871f01b607dc2c0825304920ef489d8bb7177e0a8c412416382f2029400080ed02c6036c280837c82f3058c00081791cc10606480913c82f30004052842901da0c8c97e92130f8a209c6c080012276395a0b1c1630c9e1ce4052842902f200040a18d8482f303b42d2864f0af21ce4280846100021c0c3bb88b31162215483988370a621ae4296913d0aba05146bf849b0972046c99884f682c702940008e5081b73ea41918e64814f076c07640a581da19a421d8001014e16340c4825908fe0fc40528e74814f05e4124846101da00040538e8502c6171c0ee8e9b0c8e036a053c00102f2092423080ed0cd210ec23f94151b1e013c05387c9110e39ec1918e9b06d61714ac34179830205e40768669000220842fb8e74830303b433481db01da00042fb8d8682f3088c076416d87ee249a0b1c00125fa11846c78e85271644ea09bc32b0b4e04da076c0ed021f000409e40ed821e03b4092c2f323220642087c461032258dcaf38421065503b6087836f01d9043e0878049031d043e0ba84610a0204843e1810f024a58641044125821e15340ba81210f8e2184230818d056206da087c175021e0486121913d2396000c0f7410f82ea03b4994832b0f861fc41a5820481eb08445cc40ed82ea000c076832b04222e640b440ed81ea03b40ba8243021e0ba4104804925a60baa087c17b045615c40c840f581da0bcc11586db032103b600181690092108a06dc249240e4842055c24906b64842014c19b02c600a437480db0716328a033c4650b22100c26193db18c644042b481a50381012602495f50092019c07a80ab00020c9c07681d502070fdcb0840f5815658dcaf3832b08c21082055c00101560c9c076891f03a902ae2a68047015608d407682f3232250b44f581cf04760b7416f832b22760fdc01d882510561f743d987cb01ea049408140f583ca03d489240ab9732083c2b8817b04220caa033c049040605a2024c5910002019c0898d3708c201241e5829d2c4604840cf828b24aa0fc41de805722464904116404980ce0124000811308920a3420e84190b22013c31f816d0316066c116810f0516130c2b48737049211849c780aa8287013c0a1416d8ade440439b87670515050e12193a080530ee4014410f8a0a050a033c049087a000421d8e7d03b6361c07f8cef083a10642c8851d021e39d426188bf03d215a40d2868b00ce0ab2087c63f000240043b385050e6e390c0cd8ca281ff00041f88403079901262c880010092064423281db01fe361c718804f021e39f40bc83f1080639d431f90f702da1d9a0bcd311032105b627f85050e6e15bc0cd8e42821f00040ed8d87007611842328591211a398c32594f1227a06b473a87c907e21afc8aa40ff8322076c9d883fd07e2036c07f8f610a0a40047dc40ff9b8a0e846fa40db82c64aac0c0404980020124857811280930004928859103b6) (ReplayFast.packedGroup 6 0x7a64ba85052449070630283fa837f0c5c109822d065e514c9f187b480d741bc28394e1002201aa088c11104ed04b60088415025900060008676836b00046d241ad80020c6a0c9c001032506960008ef2833f0004774418d80023b620c3c0011b350616000826883070004688418180023ab20bcc0011d6505ce0008eb482e300046cb416f80023ada0b6c0010419055e0008eb08293000475d414380023a9a0a0c0011b3d04fe0008ebc826b0004760412980023662090c0011d41043e0008ea481ef000407b410380023b7207fc0011db503d60008eea81e700046ce40f180023bc2077c0011dad03b600080f081d700046d140e180023b9a06fc0011e05036e0008ed081b3000477040cf80023bd2063c0011b29030e0008e1c8173000476540ab80023b32054c0011d85029e0008da68147000476440998002333a04ac00101bd024600080ce810b0004685407d800202e2034d4d10515015602a804e80bf041c10a832480b7197c32982e6809f0004075404980ca11ac09a403f80025344770403d84420252014c4670346164c988947b20c22abc12894d309b60212010d10d00b2477c01f81af049e01f2005c0011d8d0026233843d0909000601e802900020084004800b0092013c6fc8e1100be0d74701404f80422e640108215001500f600080210012002c024803d0572485c1ae81d2807b008401480010012002c024960125020d7481a4029809e000601e80290012000472e90f30052008400081732b660c640c081d4807b000401480091cf6044c010800b03b6361c0a085c5007a13b2014c02900b601a401485090b0e0cac0c38a6d032101a6014802104b60244034961f0795024607a802080d3016c014c0090122063a010c02100d200240c7402180d200a40108009012357647df4069805201a402d802080d30084014961f03210086010800100d2075400482af0016044c1018103063101a601080010052002415795b30225008600480011cba00a421c9555004200a40b9800b0002361c2e3805706c605b2010c001005210e401081731ce900a6014804f8092000416a80091d2657d473c402980d20024024809105c20ae42c88029013206fc027804903f20cac054800a8133012404882e100120ae4205800b033e485c1f8961103a5024600480491fae57d40248fbc80d3012405582251f450026000800900d204f2004c009276a01240ae90a9001101a603480090092000404895c51cf24fac00440918012012400093eb05a901a69da8008803716741a392a1260a139c631400980d200241fe8091003642c400581031f71024600d806921ca42c46ea401b80360024034809100923e8c0ed83fd1bb63f1c1fb81ac80370024024801b269210247de401b803601a4004854d00161814024837507fa036200dc00903b601246ed400980d2024400480ab0036026485884068133153400582e3014e011c39c864124061d9c0e7401ba1ca002c0a481b48013096c00586050a9a006c004800b04b6278444487cb0241006e034854d0016181405180990ce6006c00c8429001618142a680ef0e72050c0b44099813201a2055c04902b9006e005845f0c0a01241fc82e11f52013c223859b24ba516c25580ab0036263c8f0813e80374f3400d94ff281902ae005864106f5029e0058605036d028e2a680690e96002c30281b7013301240b8815c80d3043c03480990002002c051800102de395a051c0ab1cc901a604c809100161814051947d0cde10a400080691b06398c254941b260a38fc1488f9a80d3002c214800100d217140a08d8080d3090c0058605014651f43378429027218f420184631472165c18583e725b2005c026806924064e844eb87372792002c0008d87043e39ba051c54d00160124000842907ba363204cc00b0092000404c81db1b1a028c74181651d2e066c73c40a38132118c0248001268639e204cc0990cd64d242fb80ff001502660ed800b0c0a000404c80431b0d026604c80a326aa002c00080a582ca39d2051c00b0c0a010a04cc00b0c0a00040218e7e81230004716809102b6576478e409180923c8a041c42f0bfe180430b950a80ef45840be85970c3e188c20b9399090d01bea5187110c361db442790fe80871024041402f92ee0caa010c4030041002e0248001001600bc0218e5b02e63952021c00b005e01240218fd900b714242c6843d08ca4c448d7817d25160d6426684e70122024a021c465009216348d7805b02723ef4044850902fa285451a402f80160bcc0998129000204f4051804902ba010c0eb8587071a0cac284925702fa05d40798a7502d6193c1ca821125a9002e02480010146002c09e82f3031e05742cd925702fa43940ba816906e61f24443802f02b601bc102850f14ea0f240b5406f888e0a4405b832b174e1ca411582ff0a8e0bb4a40402f8306106a005c0010016397c72e80490002396c051806f1ca200bc04c852a80df00040ed8d81009e012472d8597087611449aa83f11cae448c41587cb244601240008e5b0316063471e816724ba139c0e2402f8002076c6c083e104b600040248e5b0b2e33ac29e8bc10f5a0fc472b8e5516a2031c260811c8017012403b802f1f4e3f64aec93b507fa01bc005402f805e169402d402f80923ef487280a51f4a37441fe817d1f3e00bcb0e8fa8814b)) (q (ReplayFast.packedGroup 6 0xb14347874902720b1c15d937903f60044033805704c631a43188c6480cf2fac5f4863117e1004609c85a50026002434486e126f200446808ce5102635ba008c01326f21a5416486890dc2132409c85a500120b14347874908ba0b1c15d825b03f604e432588fd03d6332c0088cde80af32b4659863318cd004e12d82c5058e095c347874902720aec0ed80990d1207ec32581eb180a2fec3198bba8007000c2ba908d00264d2433583b9090a10dc0cf81dd080603cc06c900100ae140439b80e10bda1e72009c0030aea423400980c3020602e2009c003002615e404a934301c2019c06c40958006004c0018575211a4d0c0ed819f01e600e410d80ee80274d0c07a40038006119c2318013014e031c33481db0bee03642808094818f119c03a80c308c6076c06380db07e60502063c1db08ce208409440a781d6000c23384630026029c28080cf01860344076810929a21ed40ed80f3030e57141109131018d04260ed814081db004c280800308c6119c069d00107e6036a068c18d03b60fcc0da40cf88c6119c08181a5031a076c19481b4814f140406880cf03b6400405340d18a024d240ee8409019b036404ad00101e5004e001846701fa028a008c5c70415000e0018011002601f40a580c28027004400180fd0832113404a8013055e0a1c4f19637029a0caa04ac325215e278c1748209016e04c41958195024a0b9a009c0130321024680081d4802711ac226801303aa278cb1b838103cd004e2808055200205a2008c05502d200e400180fd083211340b78109012a06b4076807d0122140410d818507fe480407b8155226203343de87b90f76004c1e08011077e266c3d087cd2122081c12382450292149437e870501a6049c06841498a662ee4308410980aa05a40b78039000603f4075844d0aea11ac17781e10386086c1f98501039e055c1dc80110406147402a81690072023c2ba863f078e0cac1ef802303be05240f381090f72444c4e787cd031614948a6416f800603f401c90010a3e148428082eb043618fc4e74157843603343d181590f6a0cac1d783df029344c404b823d004610c2001c0fd009e11ac0a4800302d2055c11b8821039d055e0a4800302d2013c235805d0c72000c0b4832903a90526027846b01fa03ac0a4816f02d20aac41081c2829305bc0b4805d009e11ac07e842708320cec195813d0072085c0ac809701e31efc0c781d70a020ce2075c0fd01d503be37f86412a46273c438852129a103ae2bc80eb050e03ac2bc80ed08d6078407782af13c642940248331041e313c17540ef81d615e407780ed08d60784800815a81df15e4075815b007203b423581e106120cc42908813227608dc41280230f6e0f52075c57902ae1094233846301e2076c07581c7018605cc2828149227206041f680ef01bd055e2bc80fd02ae119c0bc80c3038f01d40a580de82f303f42bc815708ce076c075846301e200e40b9851f0a4205e406f8641256505e60ed80eb01df05e440980ee82f319a42fb80e082e7119c0ed80eb08c6400407841578af203f40c580ed032e11ac0fe833103c2055c157815b0072565419c415b87ea05bc153415781da11ac0f083bd08321134857826522f2459a07ec46d08ca013a065c74f185e1d7c62c4089860207a200dc17f0872006c33740879a0e340c67b8165199901760c8804980ea1124024846728561024ada90a48093011c03a844901120174065846b29320ffc900829901fa012202ec9eb232201740ba815b007653c40eb405d80ea01740b4402192ee0082017c1c729e20b62010c021065642940178075065600842338449074900be30f942a804301d42248605011200bc33e868b0c02055c4bb832b1f66119c199832d0dde05cc3168cbf0452021c7db802103ee159439c8bf902f2113c2f18923250a175460485d917fd05e65ea8c0b0ed616945f84173a2fa00ba0abc46d068500be017815711420caa0abc02f00ea119ca1d8075005e119c52f802f00ea228423383651f6e055c51895f914b24584540859f02fa005c0fb92670c4228442b28545089e13944a14157a75601d2017c075089200bc0ab945d122200a20abc97700ea00bc0ab842702e63ec40108fb3084e05e40fb856500ea109c48884170b4a3edc30c86170af2419c3688017089e02c20bcc669082d05ce9338749071e02ca0b8c1eb15ed055e017844900ea119c044832d02ae0cfc4bb81731f6205e42418171001105e67d986810cca1e947db80210e8207dc2b285790b4a1bec49186d082e71124044807508ce0cb433482808043008403a41578892022403a8467065a25dc0ab85a5090a199403a844913c600a428d417188fa0a020abc07508ce11241148669211a18a431585a3064101d6027807502ad05be03c804e82af04fc02781db07fa04a419480a88297013c081c10306c204d2081c1350206055c0a596370705052e1218707214a083c0a581ed0c1d052e12181d110e1040e121823b020605c40b9963702f252ac438882322760ff40b74103849e08ec094824302961414800825302060ea424d95db0491040e1fe810284a758dc09a424fa76a090c282823b018e40041fe814284930ff406c4243826a5764005423b83b6013a11ac691268d088e00891fc843f055408d810e841b084c1b64203a932071a0f7c08b0739) (ReplayFast.packedGroup 6 0xa415f8079076a06c44cf800d010d00fe000804708ce02cc942802900ea19ac31e8285041e022c3f28225001a0c540d98145012200043028079018e1d847df8b3f0af200fa048c0131f6e3d8404490268087000403c80c7008e01d433580428117000403c80c7008e01d43359285008700a402140858b4a011a03ec00108ce02f203ac001008e025402385a5090e100c03a404580161a3434580c1008901d60008047087a57e4000801300f2031c73a8e43213e39e2030ce5d1cc2059472b4051800212dc11a90c50c06026a027c15104320222023c013040a0004011813d008e28c49b7832b05e600a40098191227e42940a2820f02ba0cc438383010fea21ec42d8611126614ca023c0470321008e02e813c8027013c000802300c2004c018916306a201e49a080290656085c02840618002008c5d4404f809e0002028c0c70072025c3da882301e244ec0e9404f809e004c03c80c70052278c9a082af061e58740ea40238052000400980510612008a028c0010026013c03c80c700460004101961d0619013e000804f0b32065c0b390de809f00040098051009e199c01481970772169c0e480e102c20cac0308fc080a30144027c00104b6102c0cb83b90b4e58b4a8f81cb009e0452028c029000201441d8914280a3578c009832b00a201860008031002618f403c80c72682018413082d503a6466407340618002004c03c80c700c2140408582ae80c300049a0801300f2031c048800100f2042c06340518002199c0098079018e0b34175850126824004177404f800201e412683a72c15010e73d80a51cfd00fe8098165204500de05380008063278c000402b8002119c05780b3002e09d483340138b4a000400884670056004c15f8311006234e416b40318002065c2d288aa8057000403081a7015d004e0008467049a06a4059400d800210f495c8273013d002e04580008007088462f4001809e000c00593eb0001000e0ed80028003013c00081db0006002a000c02b001a04d402784090952425c00b92f10b6a5764061941b0022167c21c80a90242118c0de8031028e004c0008051017100ae0068135009e43ccaec80c70186204c09f400d801a04d4021804e801b04d406b804e8007028c01580750186031c01c845d00060464110864513be272c3de87b50f721c1437e86ff110e47f43d886c1078200341df8085007210cc40b81eb230e09c4038824105ca0e6a001c0c700ea030c0158501007204fc01f807d0156000c08680cd01fe100caae9349006d02ae280914b2b8a10dc2d293532002050a03ec185222e05540ac814f01ee0cac05d816c807f04fc02780c300fa1ed4280803f080602ac9a480f481571eec84887b5106e1ef441d845d0a0221d432085790e720ac410f80e480fb14043da94d12b8a01f4b13814280fb030c3dd909102aa21d40cd80aa805703640638075018601f4051804f087607dc0698463064600ac1f98fa88057153401586ad01be04fa069c50101a5036607480c70146013c28084090806400406c40e980fa114402740df83d6058a051c029014501f6063807d0052037a03ec50100fa40040d2407d833e589c03e4075829601d405c40e1832e0cd2063c169018e375204dc08b08ce0cb2002c45d0a020014aa6406781f206a41c380b280af015cb0d4037821e0fb407a4029805200dc2329343026900de027802989c60384a3d8593006e068c033809b005103860d1846d01c2138c8308f3528f5038601b84e30cea0384271817481c3138c8e38349034616442b684c5098603b40a280e101d60b2c07984db09ba03a2079c145034616440e240eb89c6019a070c1a30b22537427180eb238e11b41a280e102460bd462440ed873e068c2c8856d098a45dc28981ab29ba138c8e380eb006e11b42a680f301da0d1485180e081e7193c0b540ed97462fac5b38c0501da300c4168bc501e60c0c15088691796225c1a69333057a236460040f38eae1d7c6008bd10d561ffa076c751063a41ec1814037806e03ae205825b058a019e0d1846d00cd03860af82d6806f038427180ed098603ac2ca874b238e068c2a680f3006e0d240fb841125ce2f845d08bd917ae0c0c4348867112e1fa461c82b3056a064a01bc4e301da130c07591c7006e110c0b480ef03ad00de07584e3238e0d2407980ed09860b4425c81a30b2a5374236808b020601245c0927902d20f3c01b83f1020e1eb40ea410783ae10ac3f941038206136c9a541038ce207dc1e7938516e903ce07681a30b2a537423684dd269503b60d1859529ba11b4076934a81df05d4409813c81db068c2ca856d0e7e11b4a6e9061022903ae0d1859529ba11b4a3d934b01da585c1c780eb0ad903b62ca81a329ba4b84236843481d7136c63140e181c213440d1859529ba11b49a540e189c6492c2ca81a30ada1cfc9d9947a81b70b9c0838fa90072191ca7a40738072287c3de87b913521ec41378dc700e5017e106805e81a31d2c3238675175d033e02a81b8818f04a4053c467268502662338416812b119c9f7406781662f941284057a39e18bc0d99144802712a408e83ce802304e400884650b1a12142058139002206240c182c705760a6c12d81fb0d0610ec3498139002206242dd841d10c6175409c8bdb0bf61364373401188160b1c12d82c504a21a24009825b0b4a))) (q (q (ReplayFast.packedGroup 6 0x27e075820f013e02f4852828c817b085403c409f80aa0854075820f00aa10f404f821102f63ed203ec10b017901b6036807c80b30164063410b881e031a084c117018d01be03780c680830104063400b888a002a028c03700a1041e0df805481ff05c402a40fd82a207a2041c41f0105014e01b805281eb0d5c5b0402f819600ba049c0fd012503be0cc805481cf271402a406780ce03d2070c23f00f1036e11f805480ef01dc02e40cd84260152060c04b074502de83e8054803354bc00c40b1810a1eb2057c81300a902ae194805480ff011c86a405980b201fa002c00500f102a6014815a814f006419b40a581fa285204cc01904cd025e00c825481130064125408583d6015202fc4030199016e61290d900e9002e249800a8037006c07f405580aa00dc03c405580b602141de80af00aa029401480df01b2029c31e80990b8e017c06380c10472446202fc029014e02bc02a80a501b20264283805b2002021202dc0af00aa4d54052405580aa010c02d405580aa016e0428029014e140405781db2002031a02ac029014e117405780e70132019411c804700e6062c28085a507fa0c2c9ed80a90b8a18f40a7912b025a047c31b401982120384014801903ae03bc084810b0086012402f8055018e016c07781070212042c0c895e300be015406380ab016e025c0a78089026e036a02dc9c5047202c200cc63d00b60062085c0ef02790426070819123c6075a01ac0430212170c01a4109808601243714107820e03840eb410793420642077c1910886038490081d681c3064402a80c7278e03ba000c0e10001019e0338000800b00140e0402f800a00ba035c06b0001041637080008137026c000401b800a006a077c00501dd025604a8000820707bc00040ff800a2aca06dc00501b5034600280d081f30014088405b800a016a02fc00500bd03de00281b680df0014214400b801601ba07ac00b056d03ce00283ca803f002c00f4019800a0062016c00500590286050800081e3244400040edaaf60002075c0050d4503a61b8800081cf0c1c00040e5a906000206fd5f900010366a43800081af46b400040d3ab560002066c00529c60002065d49900010316a4b80008187511c00040c1a6f2000205ed2b1000102ee9428000817322d400040b18162000205ac0b50001018e0318000816f001417340b3800a19d2057c00505c502ae00282e08153001473140a7800a3fa2052c0051fcd028e005832c813300147b64097800a0792048c0050775022e0028232810f00141174085800a3f8a02cc059000101f600281f680f300140ba4035801600d203ac0b3000101ce057800080cb28440004061832e000202bc19d0001012e0d08000809311ac000404788ce0002021c065000100fe002866e8057303c0004015800a012424e40138002018c0ec8a10801b002c3564009800a08c2003c0010442444c0c58a3d015e02cc063804d047201ca002c001000e001423393432af200240478a28800f00040028467268600240478013000e003429f93eb04f9003600080090026001c0a38145000a119c15f93430b4a01f412d840b2aba34841d640078002002403c80c70072025c3da8823000e001423382bf2686169403e825b0816004c22e913b0ee2267c455818b1ec241bc096948c800f00040028467268600a47df4005800e000412d840b001a4d3c03292ef29320ed40028013005211ac15f8105002a22d40c59285031e057401582fb04f246340c7845d02d6436439c86470af22b143e8402b8002438c1d5816b0c7a1ce42bc8884800f00040098029001a11ac15f806525de526412d840b000a041400a88b503164a1411c800905e608140ae814f000201e406380090072086c87387bd0f6a1e848379214800b000400688b503164a1411c80290012004c1958005069e00ac10b82cf04090016000832b001a4a1411c825b08164d3c1da80290012023c0098bc9000e000403c80c7001200e4009821711f2025c0fe81f90f7a00143d0914e805700240098265044e0d3c21f401586620ae428381f8801b0004014801300f2031c102818f018a075a004c001008e004c03c80c70012003400a843b0cd2586c0158e4b282e165c742909f1d2500ae000804712b200560068009002a00a474c400d80120054023800d00523f72006c93700010026000804708ce00fc02b8001007e011c00a846700860214004800d005605140c5804b0002011c9da801500f2031c79380b723de1f7c413913b1f95012e0098f68808b02640004043807e011c21e8043282e000445a846703660032021c03f008e10f49a9403f800200540238467007e4d0c73e403f8002318402340158002011c23393430002011c03e860504b600a423380750c7a19ac3a3803f04f609d402187e5044a00340158735028a06cc02283830e02005406540458c0a3edc61a80908087011c03a866b1cfe010c02286ff0e0239bc0bf8e78808b018401f823900ea18f4022404380c200fc11c80750c7a010c022d5850c1e21c441c808c808700040238075008622d40ce825b08164d3c032803f04ea09ec23382bf0df21c047378001002601e4a4f8367054a4f94025804480c300a473d403f8002011c03a866b005201e40638a11250a005c043803f04fe419c03040878002011c23380b3250a19ac03e825b0816) (ReplayFast.packedGroup 6 0x445c3de89a90052021432b80b704da08e405d86ae801f001400591170f721ec401c80470202003c0d78073009a0214038400f800a16a4024400b800a00dc043800b001b001c7e1400b81e20052004c0030172015c023804301a602ec2d480f1002200dc0148403020a02849ed81e306ee130408a86d7076e00fc1f280dd01aa00d2002c0090046001c002400980de18e403c40078056001c01b8055013e00241088020801301541098e54800f00ac3a5801d0b4a0024005800706aa013a005c0470065001e004874b0056001c08d800b002e05dc00789230b4a004c0064017801200743a5802b008e03a42d28007001602442d982f7001b02143a286fa8013001c01585a5003a1d2c1ef80088017042c0174007803a00ac3a585a50016001c004c04f003e00f2003c003001600ac2d28029003a00dc023874b007600042e8800900820d7c0038ae70ebe2b7a003c02b002216940e681c900962e14363811500c6019411c84f1090e18f402a806f171a001c01640098056002c2d2801d007600a4023874b007a003421d80088017000c015806f0b4a007401b8017004a0d0401d800b0ba20122019c02900b5009600e874b0056011c07485a5012216cc02782f7003e58c403785a5010a1d1200fc029008e003421d843d0115005e001802b008e03a41c9805500de1694014801d006e1d2c0a28353036206ec04885b3009e02e4039807505ee005c012804d0472007c1f880512046404c22b80850cbe09ac01987f91cf2208c21e828f001a020420986fa80a300ac2d28029008e1d2c074801d06a6024417b804f0b6601bc02885791f661c0c042805b180d0146001802b0b4a00a402381b103761d2c074801d06a6024417b80b90582013c2d9805500de00dc02884f7096e574cb1840518e96132434695d303d61bea027c003118e1cd421d80ec80834f7c36a8074807b00f45988b2f0ea22ca201ec03d169a1dac5a0403d8ea61d7c59f403b84560052017c10900820162016c02b005200dc39c8e7a803b00ac023874b0052007402d8b12803b1cdc00e85a50055002e030813b001500ae037874b0c8e02cc077400b818a01842128072800f00e484d400380aa000c0058015000d000e01b800b1f8200ac01b800b013e00a4001806f143e1ef4443823f011a3efa015c0370016005472a401d96162c4c3ab875f0ea22c3c58382931621001e005809f000601bc0f5806d00120342001c003006e002c002c02901ed000e0c880d9000a10e42238002800b4fac003801d0321000e005828d045a00a41438507000a0a5c04c829500de015428e8113023208840a381ff1836000c01e87b507820efc36f86a100d201ac451401d803a01bc02a800b2c2601fc061863d1f820fc40158e310076014a003c055001640ac13b93eb0b36011c06f80c30c7a0fc400a800680570464110804e804f088403d401d80160052003c0291fbe3e1473f80071e85002e013800b0b2e1664059400b803a1b1c343867b05a60b0c365806f00aa4fcc00580370b8205c2005c00b010e00e4017401d803a0514222802d00fa002c04380c307e20334005808700aa009c31e804f1c8100760158445005a01f401b801d27d63cfc009805080571114016807d0016021c015850f028e0126009808515a900b6015850f0016021c0378039005a0124195805d01b6041a02ec027095207c40594049805a1ca42b38190805b00ac29b85352a52002c043806f004e0cac31e8079043a0384073402b804e04e404184450136002c04380a3005612a402480888057009c92980b2803b009c09c8445020614242c380a50105002e02e88a1088a011c03380270cca42a401081390b2e4d5403e8055005601b40f5807722c205f4515862100be007407a802d0015021e022806e81032fc42aa8ba4808b011409e405380a600dc0588e7480a702c40ea402781be00a401380810a3a024c7ef8053010d024e01480810bd607ca013c0810e5211140498029004e4c141a385a109d214343cd80c10e91024e1d9808181be020402e8029055e0a1c2cd80928103166c06f8081088a01e402e832b012a025ca2d80c9062502560c88093810211142548541292a029c286850b00de00bc099920a811303cc057828a810f153407c408181be1c7403c805d06560204067830f011255d40a98e410f7a26a404280af0c96070c1368043009208e401480d7016a3f7cac481f4810301e42cd812b010e02a419583950e461c74323808112461b640428bd0810f017438e8445064e03ec15781030a12024c25f80ac8103166c38e871101020da40148740810301e4195821d0b3604ac14188ed0052188c0f98b51015e0782027c7bd0f7226a43d88085009d017e15482f10401014603780850b4a2bd4023843b005203c40068b012bda00ac04a80e50aa6155c5798ae909b2015c07f84c90c2a125404d401380260be4803403fa53200fc11a8400809f09b44ff8239009a0192022c05f003702ac72b401380264fca00ac01b002a0642018c3010e0e03f419e8080803702f421e8037008e00a401890af00de0ff402285a501ca015431e83f1010e07ac036801700e6062c00d8fbd009e05ec0288b630df22a14438906f01c6459c78e401b80360112027c029006e013c3ac8ffc809f25d402780e310e1021e21e809d175a021a05ec0371f81)) (q (ReplayFast.packedGroup 3 0xe4c0008019000a00dc0788fc1000600a4002803701e20e4c2d48001017e002c007818b028a05dc02a8213222e1ef44cd87b520de00440098f7f1ffe141c097831f2585004e0028037072616a400080bf001605140bb8055222e1ef44cd801329563dd2009c029000a00dc07883930b52000405f800b001e062c0a2817700aa084c88b87b50022088c9b540118006015481190291f0200c47d9400f8236072a000c003000a16a400580370726004403080010396153c0074011800600142d480f10016023c01b83930ba2445c3da906f001e072c0c593ad0006001402a800b044200dc04783930b52174400781cb0316) (q (ReplayFast.packedGroup 2 0x540048001000d00260658008800b000c30280148007003c005801100060012004c0090009000600080268017002c00640078016001c73f40118b460012007c007000a002c6b3902b001e002480b400f8016003c0478a29016d003e00a8044801700dc0024003887619940764001800e001401b8fc300de) (ReplayFast.packedGroup 0 0x6f000a000400d863900a9000602a80030c0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31143 : (runProg 6 (evenMask 217) (s31143,get4 s31143 0) p31143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h55 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R Z7692 u34 34),(R u1 Z3 1)⟩,⟨(R u21 Z1047 21),Z4480,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1848,Z5412,Z1848,Z1848⟩,⟨(R u101 Z2734 101),Z6848,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3821,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1242,Z4650,Z1242,Z1242⟩,⟨(R Z2059 u72 72),Z5703,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2933 121),Z7001,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,(R (R Z4046 u8 8) u72 72),Z565,Z565⟩,⟨(R u21 Z1455 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2278 37),Z6082,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3173,Z7162,Z3173,Z3173⟩⟩,⟨⟨Z714,Z4266,Z714,Z714⟩,⟨(R u91 Z1584 91),Z5127,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6717 u18 18) u82 82),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3295,(R Z7357 u34 34),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7747 u34 34),(R u65 Z24 65)⟩,⟨Z1111,Z4528,Z1111,Z1111⟩,⟨(R u101 Z1893 101),Z5439,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2794,Z6892,Z2794,Z2794⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1330,Z4684,Z1330,Z1330⟩,⟨(R (R Z2141 u34 34) u44 44),Z5779,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z7039 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4096,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1505,(R (R Z4833 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2333,(R Z6196 u34 34),Z2333,Z2333⟩,⟨Z3200,(R (R Z7207 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z758 80),Z4318,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1632 u16 16),Z5198,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u80 Z2477 80),Z6742,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3326,(R (R Z7504 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7803,(R u65 Z63 65)⟩,⟨(R u55 Z1157 55),Z4562,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1937 101),Z5492,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u55 Z2861 55),Z6921,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z455,(R (R Z3984 u8 8) u72 72),Z455,Z455⟩,⟨(R u91 Z1381 91),Z4716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),Z5865,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7085 u18 18) u34 34) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z669,Z4138,Z669,Z669⟩,⟨Z1528,(R (R Z4888 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2376,(R (R Z6372 u18 18) u82 82),Z2376,Z2376⟩,⟨(R Z3258 u119 119),(R Z7254 u34 34),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u80 Z822 80),Z4362,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5339,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2591 u82 82) u116 116),Z6767,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3382,(R (R (R Z7528 u18 18) u34 34) u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3754,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z4600,Z1206,Z1206⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5546,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u52 Z2878 52),(R (R Z6958 u18 18) u82 82),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z506,(R (R Z4014 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1398 27),(R (R Z4764 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2261 108),Z5998,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3117 57),(R Z7128 u34 34),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4202,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1547,Z5077,Z1547,Z1547⟩,⟨Z2406,(R Z6538 u34 34),Z2406,Z2406⟩,⟨Z3275,(R (R (R Z7310 u18 18) u34 34) u82 82),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z977 91),Z4438,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5379,Z1788,Z1788⟩,⟨(R u52 Z2653 52),(R (R Z6805 u18 18) u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3446,(R (R Z7565 u18 18) u82 82),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7699,(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4488,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u108 Z1855 108),Z5416,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2771,Z6857,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3825,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1250 u72 72),Z4658,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2063 u72 72),Z5736,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2938 121),Z7008,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4060,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1477,(R (R Z4803 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u101 Z2304 101),Z6104,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3181,(R (R Z7174 u18 18) u82 82),Z3181,Z3181⟩⟩,⟨⟨Z722,Z4278,Z722,Z722⟩,⟨(R u91 Z1591 91),Z5145,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,Z6722,Z2463,Z2463⟩,⟨Z3302,Z7364,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7760 u34 34),(R u65 Z28 65)⟩,⟨Z1137,Z4536,Z1137,Z1137⟩,⟨(R u101 Z1897 101),Z5452,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2802,Z6900,Z2802,Z2802⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3880,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1354 u82 82),Z4692,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2154 108),Z5813,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2956 57),Z7045,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,⟨Z1509,(R (R Z4852 u8 8) u72 72),Z1509,Z1509⟩,⟨Z2345,(R Z6254 u34 34),Z2345,Z2345⟩,⟨Z3204,(R (R Z7214 u18 18) u82 82),Z3204,Z3204⟩⟩,⟨⟨Z764,Z4326,Z764,Z764⟩,⟨(R u80 Z1642 80),Z5320,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2481 80),Z6748,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3339,(R (R Z7511 u18 18) u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7811,(R u65 Z70 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4572,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1941 101),Z5496,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u55 (R u52 Z2865 52) 55),Z6926,(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨Z474,(R (R Z3992 u8 8) u72 72),Z474,Z474⟩,⟨(R u91 Z1385 91),Z4722,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,Z5872,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7090 u18 18) u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z677,Z4150,Z677,Z677⟩,⟨Z1534,(R (R Z4901 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2380,(R (R Z6398 u18 18) u82 82),Z2380,Z2380⟩,⟨(R Z3263 u119 119),Z7260,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4390,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5352,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u55 (R u52 Z2601 52) 55),Z6771,(R u55 (R u52 Z2601 52) 55),(R u55 (R u52 Z2601 52) 55)⟩,⟨Z3388,(R (R Z7534 u18 18) u82 82),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,Z4614,Z1216,Z1216⟩,⟨(R u101 Z1995 101),Z5571,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2901,Z6976,Z2901,Z2901⟩⟩,⟨⟨Z510,(R (R Z4023 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1402 27),(R (R Z4768 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2265 108),Z6026,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R Z7134 u34 34),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z702,Z4218,Z702,Z702⟩,⟨Z1551,Z5086,Z1551,Z1551⟩,⟨Z2429,Z6570,Z2429,Z2429⟩,⟨Z3279,(R (R Z7317 u18 18) u82 82),Z3279,Z3279⟩⟩,⟨⟨(R u52 Z999 52),Z4448,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1813,Z5398,Z1813,Z1813⟩,⟨(R u52 Z2657 52),Z6823,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3460,(R Z7647 u34 34),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R Z7733 u34 34),(R u1 Z16 1)⟩,⟨(R u21 Z1097 21),Z4510,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1867 u116 116),Z5426,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2778 u38 38) u53 53),Z6869,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3854,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4666,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),Z5749,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),Z7015,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z593,Z4070,Z593,Z593⟩,⟨Z1496,(R (R Z4811 u8 8) u72 72),Z1496,Z1496⟩,⟨(R u101 Z2313 101),(R Z6130 u34 34),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3192,Z7180,Z3192,Z3192⟩⟩,⟨⟨(R Z747 u16 16),Z4288,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1598 91),Z5168,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6728,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3308,Z7371,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3660,Z7773,(R u65 Z32 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4542,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1902 101),Z5468,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u55 Z2811 55),(R Z6907 u34 34),(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R Z349 u72 72),Z3887,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1358 u82 82),Z4704,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2158 108),Z5848,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2976 121),(R (R Z7054 u18 18) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4112,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1513,(R (R Z4858 u8 8) u72 72),Z1513,Z1513⟩,⟨(R Z2353 u38 38),(R (R Z6354 u18 18) u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3208,Z7232,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z806 80),Z4340,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1647,Z5324,Z1647,Z1647⟩,⟨(R u121 Z2529 121),(R Z6754 u34 34),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,(R (R Z7516 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4578,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u37 Z1960 37),Z5503,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u55 Z2869 55),(R (R Z6947 u18 18) u82 82),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z481,(R (R Z3998 u8 8) u72 72),Z481,Z481⟩,⟨(R u91 Z1390 91),Z4732,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2253 108),Z5962,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3075 u44 44),Z7109,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z681,Z4175,Z681,Z681⟩,⟨Z1539,Z4955,Z1539,Z1539⟩,⟨Z2386,Z6461,Z2386,Z2386⟩,⟨Z3267,Z7269,Z3267,Z3267⟩⟩,⟨⟨(R u27 Z941 27),Z4407,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1760,Z5369,Z1760,Z1760⟩,⟨(R Z2644 u116 116),(R (R Z6794 u18 18) u82 82),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3433,(R (R Z7541 u18 18) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3810,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1227 u8 8),Z4622,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2011,Z5578,Z2011,Z2011⟩,⟨(R (R Z2908 u116 116) u119 119),Z6983,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4032 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2269 108),Z6065,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),Z7140,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z706,Z4240,Z706,Z706⟩,⟨(R u27 Z1559 27),Z5097,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z6598,Z2433,Z2433⟩,⟨Z3283,Z7335,Z3283,Z3283⟩⟩,⟨⟨Z1032,Z4462,Z1032,Z1032⟩,⟨Z1818,Z5402,Z1818,Z1818⟩,⟨(R u52 Z2661 52),Z6830,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3519,Z7655,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7740 u34 34),(R u65 Z20 65)⟩,⟨(R u21 Z1104 21),Z4518,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1889 101),Z5432,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2783,Z6877,Z2783,Z2783⟩⟩,⟨⟨(R Z294 u72 72),Z3861,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4671,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z5770,Z2112,Z2112⟩,⟨Z2946,Z7028,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z603 80),Z4080,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1501,(R (R Z4821 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z6138,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3196,(R (R Z7203 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z753 80),Z4304,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1628,Z5183,Z1628,Z1628⟩,⟨(R u108 Z2473 108),(R (R Z6734 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3313,Z7389,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,Z7786,(R u1 Z36 1)⟩,⟨Z1148,Z4550,Z1148,Z1148⟩,⟨(R u101 Z1933 101),Z5479,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6914,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3976 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),Z4711,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z5853,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7060,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,Z4120,Z648,Z648⟩,⟨Z1519,(R (R Z4872 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2367,(R (R (R Z6364 u18 18) u34 34) u82 82),Z2367,Z2367⟩,⟨(R u55 Z3219 55),(R Z7248 u34 34),(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨(R u80 Z813 80),Z4352,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1652 80),Z5335,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2584,Z6759,Z2584,Z2584⟩,⟨Z3375,(R (R (R Z7522 u18 18) u34 34) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4586,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5508,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2873,(R (R Z6951 u18 18) u82 82),Z2873,Z2873⟩⟩,⟨⟨Z498,(R (R Z4006 u8 8) u72 72),Z498,Z498⟩,⟨Z1394,(R (R Z4756 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2257 108),Z5982,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3100 u116 116),Z7115,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z691,Z4186,Z691,Z691⟩,⟨Z1543,Z5038,Z1543,Z1543⟩,⟨Z2398,(R Z6494 u34 34),Z2398,Z2398⟩,⟨Z3271,Z7282,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z5375,Z1765,Z1765⟩,⟨(R u52 Z2649 52),(R (R Z6798 u18 18) u82 82),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3439,(R (R Z7554 u18 18) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z183,Z3816,Z183,Z183⟩,⟨Z1234,Z4636,Z1234,Z1234⟩,⟨(R (R Z2034 u8 8) u38 38),Z5648,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2929 57),(R Z6995 u34 34),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4038 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),Z6070,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,Z7147,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z710 80),Z4252,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1570 27),Z5111,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,Z6618,Z2438,Z2438⟩,⟨Z3291,Z7347,Z3291,Z3291⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4470,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u52 Z1837 52),Z5407,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2665 52),(R Z6842 u34 34),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3545,Z7664,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z7694 u34 34),(R u1 Z5 1)⟩,⟨(R u21 Z1053 21),Z4482,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z1849 108),Z5413,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6850,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z191,Z3822,Z191,Z191⟩,⟨Z1245,Z4652,Z1245,Z1245⟩,⟨(R Z2060 u72 72),Z5710,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2934 121),Z7003,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z567,(R (R Z4048 u8 8) u72 72),Z567,Z567⟩,⟨(R u21 Z1461 21),(R (R Z4799 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2284 37),Z6084,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3174,Z7164,Z3174,Z3174⟩⟩,⟨⟨Z715,Z4270,Z715,Z715⟩,⟨(R u91 Z1585 91),Z5136,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6719,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3298,(R Z7359 u34 34),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7754 u34 34),(R u65 Z25 65)⟩,⟨Z1115,Z4530,Z1115,Z1115⟩,⟨(R u101 Z1894 101),Z5441,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,Z6893,Z2797,Z2797⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R Z1331 u18 18),Z4686,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2144 108),Z5780,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),Z7041,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4098,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1506,(R (R Z4834 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2339,Z6202,Z2339,Z2339⟩,⟨Z3201,(R (R Z7209 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z759 80),Z4320,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1635 80),Z5204,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u108 Z2478 108),Z6743,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3327,(R (R Z7506 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z7805,(R u65 Z65 65)⟩,⟨(R u55 Z1158 55),Z4566,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1938 101),Z5493,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u55 Z2862 55),(R Z6922 u34 34),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z459,(R (R Z3986 u8 8) u72 72),Z459,Z459⟩,⟨(R u91 Z1382 91),Z4718,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2201 108),Z5869,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7086 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,Z4142,Z670,Z670⟩,⟨Z1529,(R (R Z4898 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2377,(R (R Z6378 u18 18) u82 82),Z2377,Z2377⟩,⟨(R Z3259 u119 119),(R Z7256 u34 34),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4364,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5341,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6768,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3384,(R (R (R Z7530 u18 18) u34 34) u82 82),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1208,Z4602,Z1208,Z1208⟩,⟨(R u101 Z1985 101),Z5548,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2879,(R Z6972 u34 34),Z2879,Z2879⟩⟩,⟨⟨Z507,(R (R Z4016 u8 8) u72 72),Z507,Z507⟩,⟨(R u27 Z1399 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2262 108),Z6006,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R Z7129 u34 34),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4204,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1548,Z5079,Z1548,Z1548⟩,⟨Z2407,(R Z6539 u34 34),Z2407,Z2407⟩,⟨Z3276,(R (R Z7311 u18 18) u82 82),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z980 91),Z4442,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,Z5383,Z1791,Z1791⟩,⟨(R u52 Z2654 52),(R Z6819 u34 34),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3447,(R Z7643 u34 34),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,Z7700,(R u1 Z10 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4500,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1857,Z5417,Z1857,Z1857⟩,⟨(R (R Z2774 u38 38) u53 53),Z6858,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3830,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1251 u72 72),Z4659,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u57 Z2067 57),Z5737,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z7010,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4062,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1483,(R (R Z4806 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u101 Z2307 101),(R (R Z6113 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3186,Z7177,Z3186,Z3186⟩⟩,⟨⟨Z724,Z4280,Z724,Z724⟩,⟨(R u91 Z1592 91),Z5146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u80 Z2465 80),Z6723,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3303,Z7365,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7767 u34 34),(R u65 Z29 65)⟩,⟨Z1141,Z4538,Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z5457,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2803,Z6901,Z2803,Z2803⟩⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1355 u82 82),Z4696,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2155 108),Z5834,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2973 121),Z7047,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4106,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1510,(R (R Z4855 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2348,Z6258,Z2348,Z2348⟩,⟨Z3205,(R Z7228 u34 34),Z3205,Z3205⟩⟩,⟨⟨Z765,Z4328,Z765,Z765⟩,⟨Z1643,Z5321,Z1643,Z1643⟩,⟨(R u121 Z2516 121),(R (R Z6750 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3341,(R (R (R Z7512 u18 18) u34 34) u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3708,Z7816,(R Z87 u82 82)⟩,⟨Z1180,Z4574,Z1180,Z1180⟩,⟨Z1957,Z5498,Z1957,Z1957⟩,⟨(R u55 (R u52 Z2866 52) 55),Z6927,(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨Z475,(R (R Z3994 u8 8) u72 72),Z475,Z475⟩,⟨(R u91 Z1387 91),Z4724,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2250 108),Z5954,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7092 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z678,Z4162,Z678,Z678⟩,⟨Z1535,(R (R Z4902 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2381,(R Z6454 u34 34),Z2381,Z2381⟩,⟨Z3264,Z7262,Z3264,Z3264⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4394,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1751,Z5359,Z1751,Z1751⟩,⟨Z2636,Z6773,Z2636,Z2636⟩,⟨Z3390,(R (R Z7536 u18 18) u82 82),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z1223,Z4616,Z1223,Z1223⟩,⟨(R u101 Z1997 101),Z5572,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2905,Z6977,Z2905,Z2905⟩⟩,⟨⟨Z511,(R (R Z4024 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1404 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2266 108),(R (R Z6046 u18 18) u82 82),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R Z7136 u34 34),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z703,Z4220,Z703,Z703⟩,⟨Z1552,Z5089,Z1552,Z1552⟩,⟨Z2430,Z6572,Z2430,Z2430⟩,⟨Z3280,(R (R Z7319 u18 18) u82 82),Z3280,Z3280⟩⟩,⟨⟨(R u52 Z1008 52),Z4450,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1814,Z5399,Z1814,Z1814⟩,⟨(R u52 Z2658 52),Z6824,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3463,(R Z7649 u34 34),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3598,(R Z7735 u34 34),(R u1 Z17 1)⟩,⟨(R u21 Z1098 21),Z4512,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1879 37),Z5427,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2779 u38 38),Z6871,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3858,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4667,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),Z5750,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),Z7022,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4072,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1498 u85 85),(R (R Z4812 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2316 101),Z6134,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,Z7182,Z3193,Z3193⟩⟩,⟨⟨(R Z749 u16 16),Z4292,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1606,Z5174,Z1606,Z1606⟩,⟨(R u80 Z2470 80),Z6730,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3310,Z7372,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,Z7775,(R u65 Z33 65)⟩,⟨(R Z1145 u85 85),Z4544,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1903 101),Z5469,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u55 Z2824 55),Z6908,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z350 u72 72),Z3888,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1363 27),Z4706,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2159 108),Z5849,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2977 121),Z7057,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4114,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1515,(R (R Z4861 u8 8) u72 72),Z1515,Z1515⟩,⟨(R Z2354 u38 38),(R (R Z6358 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3209,(R Z7238 u34 34),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z807 80),Z4342,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1648 80),Z5325,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2537,Z6755,Z2537,Z2537⟩,⟨Z3359,(R (R Z7517 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4580,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5504,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u52 Z2870 52),(R (R Z6948 u18 18) u82 82),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z484,(R (R Z4000 u8 8) u72 72),Z484,Z484⟩,⟨(R u91 Z1391 91),(R (R Z4747 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2254 108),Z5963,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3090 108),Z7110,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z688,Z4180,Z688,Z688⟩,⟨Z1540,Z4959,Z1540,Z1540⟩,⟨Z2388,Z6463,Z2388,Z2388⟩,⟨Z3268,Z7271,Z3268,Z3268⟩⟩,⟨⟨(R u27 Z945 27),Z4408,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1761,Z5370,Z1761,Z1761⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z6795 u18 18) u82 82),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3434,(R (R Z7543 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3811,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1228,Z4628,Z1228,Z1228⟩,⟨Z2028,Z5594,Z2028,Z2028⟩,⟨(R Z2909 u119 119),Z6986,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4034 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R (R Z4791 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2270 108),Z6066,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3149 121),Z7142,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨(R u27 Z1560 27),Z5098,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z6606,Z2434,Z2434⟩,⟨Z3284,Z7337,Z3284,Z3284⟩⟩,⟨⟨(R Z1036 u82 82),Z4464,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u52 Z1824 52),Z5403,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2662 52),Z6833,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3522,Z7657,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7742 u34 34),(R u65 Z21 65)⟩,⟨(R u21 Z1105 21),Z4520,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1890 101),Z5434,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,Z6882,Z2788,Z2788⟩⟩,⟨⟨(R Z295 u72 72),Z3863,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4672,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z5774,Z2117,Z2117⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4082,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1502,(R (R Z4822 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2325,Z6139,Z2325,Z2325⟩,⟨Z3197,(R (R Z7204 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z754 80),Z4306,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1629 u16 16),Z5188,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6736,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3314,(R (R Z7501 u18 18) u82 82),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,Z7788,(R u1 Z37 1)⟩,⟨(R u21 Z1150 21),Z4552,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1934 101),Z5484,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2831 55),Z6916,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3978 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1378 91),Z4712,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),Z5854,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7063,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z665,Z4126,Z665,Z665⟩,⟨Z1520,(R (R Z4885 u8 8) u72 72),Z1520,Z1520⟩,⟨Z2368,(R (R Z6366 u18 18) u82 82),Z2368,Z2368⟩,⟨Z3234,(R Z7249 u34 34),Z3234,Z3234⟩⟩,⟨⟨(R u80 Z815 80),Z4354,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1654,Z5336,Z1654,Z1654⟩,⟨(R Z2588 u116 116),Z6761,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3376,(R (R (R Z7523 u18 18) u34 34) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z4590,Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z5538,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2874,(R (R Z6953 u18 18) u82 82),Z2874,Z2874⟩⟩,⟨⟨Z501,(R (R Z4008 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1395 27),(R (R Z4757 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2258 108),Z5986,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,(R Z7118 u34 34),Z3105,Z3105⟩⟩,⟨⟨(R Z692 u16 16),Z4188,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1544,Z5052,Z1544,Z1544⟩,⟨Z2401,Z6498,Z2401,Z2401⟩,⟨Z3272,Z7284,Z3272,Z3272⟩⟩,⟨⟨(R u91 Z970 91),Z4426,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,Z5376,Z1773,Z1773⟩,⟨(R u52 Z2650 52),(R (R Z6800 u18 18) u82 82),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3441,(R (R Z7556 u18 18) u82 82),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z187,Z3817,Z187,Z187⟩,⟨Z1236,Z4640,Z1236,Z1236⟩,⟨(R (R Z2035 u8 8) u38 38),Z5649,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),(R Z6996 u34 34),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4040 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),Z6072,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3160,Z7149,Z3160,Z3160⟩⟩,⟨⟨(R u80 Z711 80),Z4256,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1571 27),Z5115,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2443,Z6628,Z2443,Z2443⟩,⟨Z3292,(R Z7353 u34 34),Z3292,Z3292⟩⟩,⟨⟨(R Z1040 u116 116),Z4472,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1840 u34 34) u44 44),Z5408,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u52 Z2666 52),(R Z6843 u34 34),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3546,Z7673,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R Z7696 u34 34),(R u1 Z6 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4486,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1851,Z5414,Z1851,Z1851⟩,⟨Z2753,Z6851,Z2753,Z2753⟩⟩,⟨⟨(R Z192 u72 72),Z3823,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1248 u72 72),Z4654,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2061 u72 72),Z5734,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2935 121),Z7004,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4056,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1470,(R (R Z4801 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u37 Z2285 37),Z6090,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3175,Z7166,Z3175,Z3175⟩⟩,⟨⟨Z716,Z4272,Z716,Z716⟩,⟨(R u91 Z1586 91),Z5141,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6720,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3299,(R Z7361 u34 34),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7756 u34 34),(R u65 Z26 65)⟩,⟨Z1135,Z4532,Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z5443,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,Z6895,Z2800,Z2800⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3874,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1345,Z4688,Z1345,Z1345⟩,⟨(R u108 Z2145 108),Z5783,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),(R Z7043 u34 34),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨Z1507,(R (R Z4839 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2341,Z6204,Z2341,Z2341⟩,⟨Z3202,(R (R Z7210 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z760 80),Z4322,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1640 80),Z5207,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6745,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3331,(R (R Z7507 u18 18) u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,Z7807,(R u65 Z66 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z4568,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1939 101),Z5494,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u55 Z2863 55),Z6923,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z471,(R (R Z3988 u8 8) u72 72),Z471,Z471⟩,⟨(R u91 Z1383 91),Z4719,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),Z5870,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7087 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,⟨Z1530,(R (R Z4899 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2378,(R (R Z6382 u18 18) u82 82),Z2378,Z2378⟩,⟨Z3260,Z7257,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4366,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5348,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,(R Z6769 u34 34),Z2594,Z2594⟩,⟨Z3385,(R (R Z7531 u18 18) u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,Z4608,Z1210,Z1210⟩,⟨(R u101 Z1986 101),Z5567,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2899,Z6973,Z2899,Z2899⟩⟩,⟨⟨Z508,(R (R Z4020 u8 8) u72 72),Z508,Z508⟩,⟨(R u27 Z1400 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2263 108),Z6010,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),(R Z7131 u34 34),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4212,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1549,Z5081,Z1549,Z1549⟩,⟨Z2418,(R Z6558 u34 34),Z2418,Z2418⟩,⟨Z3277,(R (R Z7312 u18 18) u82 82),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z982 91),Z4444,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z5388,Z1799,Z1799⟩,⟨(R u52 Z2655 52),Z6820,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3449,(R Z7644 u34 34),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,Z7702,(R u1 Z11 1)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4504,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u108 Z1859 108),Z5419,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2776 u38 38) u53 53),Z6860,(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3833,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1252 u72 72),Z4660,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u57 Z2076 57),Z5747,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),Z7011,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4064,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),(R (R Z4809 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z6114 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,(R Z7178 u34 34),Z3187,Z3187⟩⟩,⟨⟨Z739,Z4284,Z739,Z739⟩,⟨(R u91 Z1596 91),Z5147,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2466 108),Z6725,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3304,Z7367,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,Z7770,(R u65 Z30 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4539,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),Z5459,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R (R Z6903 u18 18) u82 82),Z2804,Z2804⟩⟩,⟨⟨(R Z347 u72 72),Z3883,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1356,Z4700,Z1356,Z1356⟩,⟨(R u108 Z2156 108),Z5843,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2974 121),Z7048,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4107,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1511,(R (R Z4856 u8 8) u72 72),Z1511,Z1511⟩,⟨(R Z2350 u38 38),Z6262,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3206,Z7229,Z3206,Z3206⟩⟩,⟨⟨Z776,Z4332,Z776,Z776⟩,⟨(R u80 Z1644 80),Z5322,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2523 121),Z6752,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3351,(R (R Z7513 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z1182,Z4575,Z1182,Z1182⟩,⟨Z1958,Z5499,Z1958,Z1958⟩,⟨(R u55 Z2867 55),Z6929,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z478,(R (R Z3995 u8 8) u72 72),Z478,Z478⟩,⟨(R u91 Z1388 91),Z4728,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2251 108),Z5956,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7094 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z679,Z4164,Z679,Z679⟩,⟨Z1536,(R (R Z4903 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2382,(R Z6456 u34 34),Z2382,Z2382⟩,⟨Z3265,Z7266,Z3265,Z3265⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4396,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1752,Z5362,Z1752,Z1752⟩,⟨(R (R Z2641 u116 116) u119 119),Z6774,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3415,(R (R Z7538 u18 18) u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R Z1224 u8 8),Z4618,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1999 101),Z5574,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2906 u116 116) u119 119),Z6979,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4026 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),Z6054,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),Z7137,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z704,Z4226,Z704,Z704⟩,⟨(R u27 Z1554 27),Z5090,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z6578,Z2431,Z2431⟩,⟨Z3281,(R Z7333 u34 34),Z3281,Z3281⟩⟩,⟨⟨(R u52 Z1009 52),Z4456,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1815,Z5400,Z1815,Z1815⟩,⟨(R u52 Z2659 52),Z6826,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3465,Z7652,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R Z7736 u34 34),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1099 21),Z4514,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),Z5428,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2780,Z6873,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3859,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4668,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),Z5751,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),Z7024,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4076,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R Z1499 u85 85),(R (R Z4816 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2317 101),Z6136,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,Z7185,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z751 80),Z4296,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1621,Z5175,Z1621,Z1621⟩,⟨(R u80 Z2471 80),Z6731,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3311,Z7374,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7782,(R u65 Z34 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4546,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1904 101),Z5474,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6909,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z352,Z3891,Z352,Z352⟩,⟨(R u27 Z1365 27),Z4708,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2161,Z5850,Z2161,Z2161⟩,⟨(R u121 Z2978 121),(R Z7058 u34 34),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,⟨Z1516,(R (R Z4864 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2362,(R (R Z6360 u18 18) u82 82),Z2362,Z2362⟩,⟨Z3210,Z7239,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z809 80),Z4344,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1649 80),Z5326,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2541,Z6756,Z2541,Z2541⟩,⟨Z3372,(R (R Z7519 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4582,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),Z5505,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z2871 52),(R (R (R Z6949 u18 18) u34 34) u82 82),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z492,(R (R Z4002 u8 8) u72 72),Z492,Z492⟩,⟨(R u91 Z1392 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2255 108),Z5966,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3094 108),Z7112,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z689,Z4182,Z689,Z689⟩,⟨Z1541,Z4962,Z1541,Z1541⟩,⟨Z2389,Z6464,Z2389,Z2389⟩,⟨Z3269,Z7278,Z3269,Z3269⟩⟩,⟨⟨(R u27 Z954 27),Z4414,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,Z5372,Z1762,Z1762⟩,⟨(R Z2646 u119 119),(R (R (R Z6796 u18 18) u34 34) u82 82),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3436,(R (R Z7545 u18 18) u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3813,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1231,Z4630,Z1231,Z1231⟩,⟨(R Z2032 u38 38),Z5604,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z2910 u116 116) u119 119),(R Z6992 u34 34),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4035 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),Z6067,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),Z7144,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4246,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u27 Z1565 27),Z5099,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,Z6610,Z2435,Z2435⟩,⟨Z3285,(R Z7343 u34 34),Z3285,Z3285⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4466,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1825,Z5404,Z1825,Z1825⟩,⟨(R u52 Z2663 52),(R Z6839 u34 34),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3524,Z7661,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7743 u34 34),(R u65 Z22 65)⟩,⟨Z1109,Z4522,Z1109,Z1109⟩,⟨(R u101 Z1891 101),Z5436,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R (R Z6887 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R Z296 u72 72),Z3864,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1307,Z4676,Z1307,Z1307⟩,⟨(R (R Z2138 u34 34) u44 44),Z5775,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 Z2949 57),Z7035,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4090,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1503,(R (R Z4823 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2329,(R (R Z6178 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3198,(R (R (R Z7205 u18 18) u34 34) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z755 80),Z4308,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1630 u16 16),Z5189,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2475,(R Z6738 u34 34),Z2475,Z2475⟩,⟨Z3315,(R (R (R Z7502 u18 18) u34 34) u82 82),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7790,(R u1 Z40 1)⟩,⟨(R u21 Z1151 21),Z4554,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1935 101),Z5490,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2859,(R (R Z6918 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3980 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),Z4714,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2194 u44 44),Z5857,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7083 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z666,Z4130,Z666,Z666⟩,⟨Z1524,(R (R Z4886 u8 8) u72 72),Z1524,Z1524⟩,⟨Z2371,(R (R Z6368 u18 18) u82 82),Z2371,Z2371⟩,⟨Z3240,(R Z7251 u34 34),Z3240,Z3240⟩⟩,⟨⟨(R u80 Z816 80),Z4356,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5337,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6763,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3378,(R (R (R Z7525 u18 18) u34 34) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3750,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,Z4594,Z1202,Z1202⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5544,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2875,(R (R Z6954 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨Z503,(R (R Z4010 u8 8) u72 72),Z503,Z503⟩,⟨(R u27 Z1396 27),(R (R Z4758 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2259 108),(R Z5990 u34 34),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),Z7119,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4190,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1545,Z5053,Z1545,Z1545⟩,⟨Z2403,(R Z6536 u34 34),Z2403,Z2403⟩,⟨Z3273,(R (R Z7308 u18 18) u82 82),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z971 91),Z4428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z5377,Z1786,Z1786⟩,⟨(R u52 Z2651 52),(R (R Z6801 u18 18) u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3443,(R (R Z7558 u18 18) u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3818,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1238,Z4642,Z1238,Z1238⟩,⟨Z2054,Z5659,Z2054,Z2054⟩,⟨(R u121 Z2931 121),(R Z6998 u34 34),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4042 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),Z6077,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3166,Z7151,Z3166,Z3166⟩⟩,⟨⟨(R u80 Z712 80),Z4262,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1572 27),Z5116,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2449,Z6713,Z2449,Z2449⟩,⟨Z3293,(R Z7354 u34 34),Z3293,Z3293⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4474,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1845,Z5409,Z1845,Z1845⟩,⟨(R u52 Z2667 52),(R Z6845 u34 34),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3550,(R Z7688 u34 34),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7697,(R u1 Z7 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z4487,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u108 Z1853 108),Z5415,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2766,Z6853,Z2766,Z2766⟩⟩,⟨⟨(R Z193 u72 72),Z3824,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1249,Z4656,Z1249,Z1249⟩,⟨(R Z2062 u72 72),Z5735,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2936 121),Z7006,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4058,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1476,(R (R Z4802 u8 8) u72 72),Z1476,Z1476⟩,⟨(R u37 Z2291 37),Z6100,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7171,Z3178,Z3178⟩⟩,⟨⟨Z717,Z4276,Z717,Z717⟩,⟨(R u91 Z1590 91),Z5144,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2462 108),(R Z6721 u34 34),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3301,Z7362,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7758 u34 34),(R u65 Z27 65)⟩,⟨Z1136,Z4534,Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z5449,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,Z6898,Z2801,Z2801⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3875,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1352,Z4690,Z1352,Z1352⟩,⟨Z2150,Z5785,Z2150,Z2150⟩,⟨(R u57 Z2955 57),Z7044,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,⟨Z1508,(R (R Z4845 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2342,(R (R Z6238 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3203,(R (R Z7212 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z761,Z4324,Z761,Z761⟩,⟨Z1641,Z5317,Z1641,Z1641⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6747,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3337,(R (R Z7509 u18 18) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,Z7809,(R u65 Z68 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z4570,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1940 101),Z5495,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u55 (R u52 Z2864 52) 55),Z6924,(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨Z472,(R (R Z3990 u8 8) u72 72),Z472,Z472⟩,⟨(R u91 Z1384 91),Z4720,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),Z5871,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7089 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z676,Z4148,Z676,Z676⟩,⟨Z1533,(R (R Z4900 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2379,(R (R Z6390 u18 18) u82 82),Z2379,Z2379⟩,⟨(R Z3262 u119 119),Z7259,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u80 Z826 80),Z4368,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5350,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u55 (R u52 Z2600 52) 55),Z6770,(R u55 (R u52 Z2600 52) 55),(R u55 (R u52 Z2600 52) 55)⟩,⟨Z3386,(R (R Z7533 u18 18) u82 82),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1212,Z4612,Z1212,Z1212⟩,⟨(R u101 Z1988 101),Z5568,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2900,Z6974,Z2900,Z2900⟩⟩,⟨⟨Z509,(R (R Z4022 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1401 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2264 108),Z6018,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R Z7132 u34 34),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4214,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1550,Z5084,Z1550,Z1550⟩,⟨Z2427,(R Z6560 u34 34),Z2427,Z2427⟩,⟨Z3278,(R (R Z7314 u18 18) u82 82),Z3278,Z3278⟩⟩,⟨⟨Z989,Z4446,Z989,Z989⟩,⟨Z1812,Z5393,Z1812,Z1812⟩,⟨(R u52 Z2656 52),Z6821,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3456,(R Z7646 u34 34),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7704,(R u1 Z15 1)⟩,⟨Z1095,Z4506,Z1095,Z1095⟩,⟨(R u108 Z1862 108),Z5421,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2777 u38 38) u53 53),Z6862,(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R Z1253 u72 72),Z4664,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2093 121),Z5748,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7013,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4068,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1495 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2311 101),Z6122,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,Z7179,Z3188,Z3188⟩⟩,⟨⟨Z742,Z4286,Z742,Z742⟩,⟨(R u91 Z1597 91),Z5161,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2467 108),Z6726,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3305,Z7369,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,Z7771,(R u65 Z31 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4540,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),Z5462,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2805,Z6906,Z2805,Z2805⟩⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1357 u82 82),Z4702,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2157 108),Z5847,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2975 121),Z7050,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4108,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1512,(R (R Z4857 u8 8) u72 72),Z1512,Z1512⟩,⟨(R Z2351 u38 38),Z6284,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3207,Z7230,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z804 80),Z4336,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1646 80),Z5323,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2525 121),Z6753,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R (R Z7514 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u85 85),Z4576,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1959 37),Z5500,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 Z2868 55),Z6931,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z480,(R (R Z3996 u8 8) u72 72),Z480,Z480⟩,⟨(R u91 Z1389 91),Z4730,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2252 108),Z5958,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3052,(R Z7108 u34 34),Z3052,Z3052⟩⟩,⟨⟨Z680,Z4174,Z680,Z680⟩,⟨Z1537,Z4917,Z1537,Z1537⟩,⟨Z2385,Z6458,Z2385,Z2385⟩,⟨Z3266,Z7267,Z3266,Z3266⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4398,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1759,Z5366,Z1759,Z1759⟩,⟨(R (R Z2642 u116 116) u119 119),Z6776,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3432,(R (R Z7540 u18 18) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,⟨(R Z1225 u8 8),Z4620,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2009 u119 119),Z5577,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R (R Z2907 u116 116) u119 119),(R Z6982 u34 34),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4028 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2268 108),(R Z6062 u34 34),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),Z7139,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z705,Z4234,Z705,Z705⟩,⟨(R u27 Z1558 27),Z5096,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z6582,Z2432,Z2432⟩,⟨Z3282,Z7334,Z3282,Z3282⟩⟩,⟨⟨Z1021,Z4460,Z1021,Z1021⟩,⟨Z1817,Z5401,Z1817,Z1817⟩,⟨(R u52 Z2660 52),(R Z6829 u34 34),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3517,Z7654,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7738 u34 34),(R u65 Z19 65)⟩,⟨(R u21 Z1103 21),Z4515,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5431,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2781,Z6875,Z2781,Z2781⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3860,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4670,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z5752,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7026,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4078,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1500,(R (R Z4819 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z6137,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3195,Z7187,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z752 80),Z4300,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1627 u16 16),Z5177,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u108 Z2472 108),Z6732,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3312,Z7376,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7784,Z35⟩,⟨(R Z1147 u82 82),Z4548,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1932 101),Z5477,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6911,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3974 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1372 27),Z4710,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2168,Z5851,Z2168,Z2168⟩,⟨(R u121 Z2979 121),Z7059,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4118,Z647,Z647⟩,⟨Z1517,(R (R Z4871 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2365,(R (R (R Z6362 u18 18) u34 34) u82 82),Z2365,Z2365⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z810 80),Z4348,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1651 80),Z5333,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2573,Z6758,Z2573,Z2573⟩,⟨Z3373,(R (R Z7521 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1199 u119 119),Z4584,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1969 37),Z5507,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u52 Z2872 52),(R (R Z6950 u18 18) u82 82),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z497,(R (R Z4004 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1393 91),(R (R Z4755 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2256 108),(R (R Z5974 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3097 108),Z7113,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z690,Z4184,Z690,Z690⟩,⟨Z1542,Z4975,Z1542,Z1542⟩,⟨Z2392,Z6482,Z2392,Z2392⟩,⟨Z3270,Z7280,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z964 91),Z4422,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1763,Z5373,Z1763,Z1763⟩,⟨(R u52 Z2648 52),(R (R Z6797 u18 18) u82 82),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3437,(R (R Z7552 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z177,Z3814,Z177,Z177⟩,⟨Z1232,Z4632,Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),Z5634,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2911 u116 116),(R Z6993 u34 34),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4036 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),Z6068,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,Z7146,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z709 80),Z4250,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1566 27),Z5100,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2437,Z6612,Z2437,Z2437⟩,⟨Z3288,Z7344,Z3288,Z3288⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4468,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u52 Z1828 52),Z5405,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2664 52),(R Z6840 u34 34),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3525,Z7662,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7745 u34 34),(R u65 Z23 65)⟩,⟨Z1110,Z4526,Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z5438,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,(R Z6891 u34 34),Z2792,Z2792⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1329 u18 18),Z4680,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2140 u44 44),Z5776,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),Z7037,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4094,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1504,(R (R Z4825 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2332,(R Z6194 u34 34),Z2332,Z2332⟩,⟨Z3199,(R (R Z7206 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z757 80),Z4310,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1631 u16 16),Z5191,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u80 Z2476 80),Z6739,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3316,(R (R Z7503 u18 18) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,Z7795,(R u65 Z62 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4558,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1936 101),Z5491,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u55 (R u52 Z2860 52) 55),Z6920,(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3982 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z4715,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2197 108),Z5863,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7084 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z668,Z4132,Z668,Z668⟩,⟨Z1527,(R (R Z4887 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2374,(R (R Z6370 u18 18) u82 82),Z2374,Z2374⟩,⟨Z3247,(R Z7252 u34 34),Z3247,Z3247⟩⟩,⟨⟨(R u80 Z819 80),Z4360,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5338,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z6765 u18 18) u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3380,(R (R (R Z7526 u18 18) u34 34) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3752,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,Z4598,Z1203,Z1203⟩,⟨(R u37 Z1973 37),Z5545,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u52 Z2877 52),(R (R Z6956 u18 18) u82 82),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z504,(R (R Z4012 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1397 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2260 108),Z5994,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),Z7122,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4196,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1546,Z5058,Z1546,Z1546⟩,⟨Z2404,(R Z6537 u34 34),Z2404,Z2404⟩,⟨Z3274,(R (R Z7309 u18 18) u82 82),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z973 91),Z4430,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z5378,Z1787,Z1787⟩,⟨(R u52 Z2652 52),(R (R Z6803 u18 18) u82 82),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3445,(R (R Z7560 u18 18) u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3820,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1240,Z4646,Z1240,Z1240⟩,⟨Z2058,Z5698,Z2058,Z2058⟩,⟨(R u121 Z2932 121),(R Z7000 u34 34),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,(R (R Z4044 u8 8) u72 72),Z560,Z560⟩,⟨Z1447,(R (R Z4797 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2276,Z6079,Z2276,Z2276⟩,⟨Z3172,Z7160,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z713 80),Z4264,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1580 91),Z5125,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6714,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3294,(R Z7356 u34 34),Z3294,Z3294⟩⟩,⟨⟨(R u21 Z1044 21),Z4478,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1846 108),Z5411,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2732 101),(R Z6847 u34 34),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3551,(R Z7691 u34 34),Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31143 ok31143)
