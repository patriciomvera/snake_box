import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s25427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978478823964700) (lf 57349) (lf 57349)) (node (lf 61026184060967) (lf 98415686189068) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248573974) (lf 1062927584633421838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284712) (lf 1153043558988234832) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 963877534721294388) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 1062947929356861476) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 738675005847797786) (lf 53332690051105) (lf 53332690051105)) (lf 17249067233)) (node (node (lf 2214830107) (lf 954857689203769368) (lf 2214830107) (lf 2214830107)) (node (lf 12819226783) (lf 8117234002149041668108) (lf 12819226783) (lf 12819226783)) (node (lf 57731273269289) (lf 129749620490272) (lf 57731273269289) (lf 57731273269289)) (lf 3473719)) (node (node (lf 10773348921001831055364) (lf 1026915283644481566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925327) (lf 6493920524759159963662) (lf 1925327) (lf 1925327)) (node (lf 17248919785) (lf 8560181059691454447664) (lf 17248919785) (lf 17248919785)) (lf 3309933))) (node (node (node (lf 4630618117) (lf 1135014319085289502) (lf 4630618117) (lf 4630618117)) (node (lf 3288719401) (lf 98415820406798) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 693635711039127572) (lf 14832853203) (lf 14832853203)) (node (lf 8389615725) (lf 8707908158857985982556) (lf 8389615725) (lf 8389615725))) (node (node (lf 117108525703317) (lf 1144021520219095098) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 12013142084) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 1062934181703188506) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 86322065875085) (lf 8264898035527627112476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 999876089398689804) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 1071978764487606304) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 1368103) (lf 9372080988917983051816) (lf 1368103) (lf 1368103)) (node (lf 7315496973) (lf 792711602964267022) (lf 7315496973) (lf 7315496973)) (node (lf 2007267) (lf 8781650074967428808752) (lf 2007267) (lf 2007267)) (lf 3449251))) (node (node (node (lf 94568470126730) (lf 107214062059566) (lf 94568470126730) (lf 94568470126730)) (node (lf 483379) (lf 96760446189600) (lf 483379) (lf 483379)) (node (lf 105181121531399715324264476) (lf 90169885884436) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 1139548161054703836)) (node (node (lf 14429642899) (lf 1135017070347386952) (lf 14429642899) (lf 14429642899)) (node (lf 137451504287898) (lf 135805658841168) (lf 137451504287898) (lf 137451504287898)) (node (lf 107598678076773038304034852) (lf 1071946878649925664) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424537)) (node (node (lf 87421577519247) (lf 8412499009715336232988) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 8707655913298387664908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 891802891542118436) (lf 1941613) (lf 1941613)) (lf 3391829)) (node (node (lf 10920940896786378440740) (lf 1008923975818674262) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14966972615) (lf 8191093037137563779086) (lf 14966972615) (lf 14966972615)) (node (lf 8121131093) (lf 17180917828) (lf 8121131093) (lf 8121131093)) (lf 878304192119652376))) (node (node (node (lf 5435940877) (lf 878300895061114926) (lf 5435940877) (lf 5435940877)) (node (lf 1098977826827436180) (lf 129754385448992) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690001951) (lf 1062930883168305172) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 10404369013426501156891) (lf 1026943873429831776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592303) (lf 6493893502061884063756) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 127550328700960) (lf 131407277777095) (lf 131407277777095)) (lf 3457321)) (node (node (lf 53330676293663) (lf 8412670146501176623132) (lf 53330676293663) (lf 53330676293663)) (node (lf 745549) (lf 1071933684510752780) (lf 745549) (lf 745549)) (node (lf 69826438291503) (lf 8191345250811324891172) (lf 69826438291503) (lf 69826438291503)) (lf 3375461)) (node (node (lf 163831125229602) (lf 9298122889031309770816) (lf 163831125229602) (lf 163831125229602)) (node (lf 8043744303020015894674) (lf 9530015758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 8781650087062056714310) (lf 16443416757) (lf 16443416757)) (lf 878297595318222876)))) (node (node (node (node (lf 286739) (lf 1144021518205829148) (lf 286739) (lf 286739)) (node (lf 105015240155279) (lf 1112497969007476748) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 122055320911886) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 1071986461069115472) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46731190542357) (lf 1116999922052169780) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361316282518) (lf 135801497845808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 792718202181648410) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751809)) (node (node (lf 1946378253) (lf 6862900449926877265948) (lf 1946378253) (lf 1946378253)) (node (lf 4362477601) (lf 84671790792716) (lf 4362477601) (lf 4362477601)) (node (lf 66527500509225) (lf 14898937888) (lf 66527500509225) (lf 66527500509225)) (lf 3244349)) (node (node (lf 99517413499043) (lf 9371846796239801221150) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 8117234003248553295886) (lf 1794187) (lf 1794187)) (node (lf 140753462198504) (lf 1044931877553176624) (lf 140753462198504) (lf 140753462198504)) (lf 3285391))) (node (node (node (lf 4764852231) (lf 878300894658461736) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526761) (lf 891811142040076302) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070875) (lf 738671705165398036) (lf 14967070875) (lf 14967070875)) (lf 8389501021)) (node (node (lf 954848893111279762) (lf 1008913531800387648) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953526425) (lf 108863664291910) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 129752707727386) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195149)) (node (node (lf 86321998758028) (lf 9297915703657241051164) (lf 86321998758028) (lf 86321998758028)) (node (lf 1728707) (lf 1152998479010988044) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 1071986461069115424) (lf 136904835670185) (lf 136904835670185)) (lf 3457353)) (node (node (lf 11342766243) (lf 864790096044884020) (lf 11342766243) (lf 11342766243)) (node (lf 129757137707148) (lf 9529720846) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023635) (lf 13288128580) (lf 2023635) (lf 2023635)) (lf 3187075))) (node (node (node (lf 1171471) (lf 107215270019136) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 16576446496) (lf 1532083) (lf 1532083)) (node (lf 123709890863261) (lf 792714903646765076) (lf 123709890863261) (lf 123709890863261)) (lf 115457138711704186634747998)) (node (node (lf 10330428900450345598996) (lf 1008922877850550356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857181) (lf 16577708126) (lf 3959857181) (lf 3959857181)) (node (lf 9003074085041039229092) (lf 96762392346656) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315)) (node (node (lf 122608365592719) (lf 9297969746852769595420) (lf 122608365592719) (lf 122608365592719)) (node (lf 1035945575462789314) (lf 9395798028) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13429788191944845590604) (lf 11006509092) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490135)) (node (node (lf 11342766245) (lf 1035953270164340836) (lf 11342766245) (lf 11342766245)) (node (lf 14966972559) (lf 9445471634152094990350) (lf 14966972559) (lf 14966972559)) (node (lf 7852564565) (lf 13288210502) (lf 7852564565) (lf 7852564565)) (lf 963877532842246168))) (node (node (node (lf 3288604685) (lf 954870335063883822) (lf 3288604685) (lf 3288604685)) (node (lf 516119) (lf 140754065293344) (lf 516119) (lf 516119)) (node (lf 140202833862871) (lf 129752305074196) (lf 140202833862871) (lf 140202833862871)) (lf 70927023611969)) (node (node (lf 102815008792731) (lf 1144037463741677664) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 78074720927756) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 108857020432416) (lf 131407143297191) (lf 131407143297191)) (lf 3195179)) (node (node (lf 6509830169) (lf 8412724189696705167388) (lf 6509830169) (lf 6509830169)) (node (lf 876623) (lf 127552744914956) (lf 876623) (lf 876623)) (node (lf 16040943791) (lf 8707863092075386617892) (lf 16040943791) (lf 16040943791)) (lf 3359079)) (node (node (lf 97318390243469) (lf 9371954905720602493000) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200348022960848916) (lf 1071934784022282254) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 974951) (lf 14898937936) (lf 974951) (lf 974951)) (lf 878304192388087836)))) (node (node (node (node (lf 1335435) (lf 878304192522305566) (lf 1335435) (lf 1335435)) (node (lf 855780697969049742) (lf 12013633548) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794139) (lf 8191345238716696985614) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 127558113624156) (lf 8523833403) (lf 8523833403))) (node (node (lf 83418980732527781374738436) (lf 900827140340645946) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 1112510066051481648) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976316379168) (lf 10335322138) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 17249018081)) (node (node (lf 2214830101) (lf 8412426952121298173980) (lf 2214830101) (lf 2214830101)) (node (lf 141300197744817) (lf 8707556834106585333772) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257865) (lf 17180917792) (lf 15638257865) (lf 15638257865)) (lf 3440961)) (node (node (lf 125905692598437) (lf 1035922483570327592) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436448837) (lf 693632410088325134) (lf 5436448837) (lf 5436448837)) (node (lf 140753462165680) (lf 122057602613296) (lf 140753462165680) (lf 140753462165680)) (lf 3359091))) (node (node (node (lf 1638568) (lf 954870334661230632) (lf 1638568) (lf 1638568)) (node (lf 11879702697) (lf 1112511163281424398) (lf 11879702697) (lf 11879702697)) (node (lf 53332555817045) (lf 81369229426708) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719085)) (node (node (lf 2080579607) (lf 1135014321366990912) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 1466448) (lf 16711622809) (lf 16711622809)) (node (lf 59930430971941) (lf 90164517175328) (lf 59930430971941) (lf 59930430971941)) (lf 3211535)) (node (node (lf 1302559) (lf 864785696924631068) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 8560027917512914272268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8255283307) (lf 7305703376888051138596) (lf 8255283307) (lf 8255283307)) (lf 3260747)) (node (node (lf 15503515811) (lf 1116994973712973882) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1071934784021987342) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 127550328799300) (lf 2056371) (lf 2056371)) (lf 3383707))) (node (node (node (lf 9961593105864873598982) (lf 123158389948512) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3557072917) (lf 16576544800) (lf 3557072917) (lf 3557072917)) (node (lf 8265136760400524181660) (lf 891794094777991188) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887647)) (node (node (lf 1261038684137005076) (lf 1135023667417153620) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8389140533) (lf 16577839214) (lf 8389140533) (lf 8389140533)) (node (lf 1099008067021611172) (lf 1044931877552914464) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3359007)) (node (node (lf 999903581552459918) (lf 9297996768450533867548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 891789697402585100) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484325) (lf 1062939679261327396) (lf 16980484325) (lf 16980484325)) (lf 3277149)) (node (node (lf 11879653541) (lf 1135043457082949752) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 96766553096206) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 1062958370958999622) (lf 16712114405) (lf 16712114405)) (lf 1116999920173121560))) (node (node (node (lf 1225005489071439884) (lf 1035935128356700206) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1564857) (lf 98417297195044) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 84667764310042) (lf 140202699579551) (lf 140202699579551)) (lf 70926620958785)) (node (node (lf 6862900449933387776138) (lf 1144039662764933220) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 8707502790911056789516) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 1044943972181000224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063703106) (lf 8707863078881247084556) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 140203773452463) (lf 990888681219326000) (lf 140203773452463) (lf 140203773452463)) (lf 3539303)) (node (node (lf 96768634421388) (lf 9150620998433449492552) (lf 96768634421388) (lf 96768634421388)) (node (lf 134705007206549) (lf 8191246159524894654478) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023655) (lf 17180917840) (lf 2023655) (lf 2023655)) (lf 900827138327379996)))) (node (node (node (node (lf 1597603) (lf 1008913529518686238) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 1112511163147206668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586587) (lf 8781695092272004923406) (lf 6107586587) (lf 6107586587)) (node (lf 16846250171) (lf 129757942218856) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321931657363) (lf 1026927929907249210) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825541145) (lf 1112518862144634928) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668572) (lf 10335420442) (lf 140752589668572) (lf 140752589668572)) (lf 3162371)) (node (node (lf 1946329101) (lf 774711505353768988) (lf 1946329101) (lf 1946329101)) (node (lf 140750441922744) (lf 891789696731185164) (lf 140750441922744) (lf 140750441922744)) (node (lf 16712016101) (lf 1071977664975962144) (lf 16712016101) (lf 16712016101)) (lf 3195205)) (node (node (lf 1026915284316102818) (lf 9371846801737359360040) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315497029) (lf 84671925010446) (lf 7315497029) (lf 7315497029)) (node (lf 811091) (lf 140749300564016) (lf 811091) (lf 811091)) (lf 3252619))) (node (node (node (lf 1171595) (lf 1035935127954047016) (lf 1171595) (lf 1171595)) (node (lf 12953460909) (lf 1112485875318915098) (lf 12953460909) (lf 12953460909)) (node (lf 68725718556701) (lf 1044916484389994516) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345131228)) (node (node (lf 10268893331) (lf 1008916280780783688) (lf 10268893331) (lf 10268893331)) (node (lf 4228341787) (lf 135804584968272) (lf 4228341787) (lf 4228341787)) (node (lf 64328208785445) (lf 990882084149297184) (lf 64328208785445) (lf 64328208785445)) (lf 3227925)) (node (node (lf 52229017165839) (lf 1035922482765021212) (lf 52229017165839) (lf 52229017165839)) (node (lf 56630687899719) (lf 7305703363693911605260) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 8191147092427720228900) (lf 15906726115) (lf 15906726115)) (lf 3211601)) (node (node (lf 57727649128485) (lf 1135012670757371968) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302181903) (lf 7305649321597894688782) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 14898937924) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 878287699444989976))) (node (node (node (lf 113261375774858) (lf 136352529481848) (lf 113261375774858) (lf 113261375774858)) (node (lf 828761849185206420) (lf 122052099334176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298167940976408625308) (lf 8560181044298291658772) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881518900173848766)) (node (node (lf 1269787) (lf 1035945575126450262) (lf 1269787) (lf 1269787)) (node (lf 1423205656265441308) (lf 5460875833932270125068) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 61029808365639) (lf 5369266208) (lf 61029808365639) (lf 61029808365639)) (lf 3227941)) (node (node (lf 35736342749209) (lf 9298023790048298139676) (lf 35736342749209) (lf 35736342749209)) (node (lf 1477237857751474246) (lf 990868890010124300) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 15906480301) (lf 122056797306916) (lf 15906480301) (lf 15906480301)) (lf 3440993)) (node (node (lf 12416589993) (lf 9371846808334429126708) (lf 12416589993) (lf 12416589993)) (node (lf 14430150867) (lf 8707655914397899292686) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 127556637229126) (lf 16980549845) (lf 16980549845)) (lf 756690508633669660))) (node (node (node (lf 10134659219) (lf 878304193998700596) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 990890335318802468) (lf 1564851) (lf 1564851)) (node (lf 9371954918370892693662) (lf 1044919782924877850) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002337)) (node (node (lf 8043618172539877081226) (lf 1135043458626453624) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114341567) (lf 666609712812425228) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498697) (lf 655392) (lf 57731273498697) (lf 57731273498697)) (lf 3473717)) (node (node (lf 1017911383462019235) (lf 864785697058848798) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925325) (lf 8781713105571002810380) (lf 1925325) (lf 1925325)) (node (lf 16040960177) (lf 891809488611885104) (lf 16040960177) (lf 16040960177)) (lf 3178861)) (node (node (lf 1062946280693858444) (lf 8486511196778003169364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269653364884) (lf 9530114062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 1153042459476590672) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 155653) (lf 1116999920441557020) (lf 155653) (lf 155653)) (node (lf 4228243471) (lf 135799081533452) (lf 4228243471) (lf 4228243471)) (node (lf 122609976631495) (lf 1071934784022380558) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360888) (lf 1062977062656868432) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368215) (lf 1112518861339328548) (lf 1368215) (lf 1368215)) (node (lf 70925010329681) (lf 90170288537626) (lf 70925010329681) (lf 70925010329681)) (lf 17249067201)) (node (node (lf 51129505521691) (lf 9371846792941266337816) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325167) (lf 693631310576697356) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 130849266335776) (lf 66527500738633) (lf 66527500738633)) (lf 3506487)) (node (node (lf 10773348927598900822020) (lf 1144008873956327454) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1794243) (lf 666610814739972110) (lf 1794243) (lf 1794243)) (node (lf 15906709681) (lf 8707755012281399296048) (lf 15906709681) (lf 15906709681)) (lf 3342701))) (node (node (node (lf 2483200005) (lf 1144021518340046878) (lf 2483200005) (lf 2483200005)) (node (lf 4362477615) (lf 806234502782550030) (lf 4362477615) (lf 4362477615)) (node (lf 16846135515) (lf 693635711844433940) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 8707908159957497610334) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117110136316053) (lf 900827140743299136) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 557107) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 1071941381092147226) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 121506572230805) (lf 8412471988117571960860) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 1044912086343483404) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1062977062656868384) (lf 16712016073) (lf 16712016073)) (lf 3162439)) (node (node (lf 3154452519) (lf 954858790057574446) (lf 3154452519) (lf 3154452519)) (node (lf 15906611405) (lf 78069889237006) (lf 15906611405) (lf 15906611405)) (node (lf 2007251) (lf 8707908134668730171440) (lf 2007251) (lf 2007251)) (lf 3473785))) (node (node (node (lf 112160656171146) (lf 107214464712756) (lf 112160656171146) (lf 112160656171146)) (node (lf 417827) (lf 96765009592352) (lf 417827) (lf 417827)) (node (lf 139103053766869) (lf 8117306064141126238228) (lf 139103053766869) (lf 139103053766869)) (lf 1153060609204256988)) (node (node (lf 14429708439) (lf 1144024265844047944) (lf 14429708439) (lf 14429708439)) (node (lf 4362559541) (lf 140749501890640) (lf 4362559541) (lf 4362559541)) (node (lf 130307497681061) (lf 1153011673150554144) (lf 130307497681061) (lf 130307497681061)) (lf 3490073)) (node (node (lf 105014032031887) (lf 9150368772665060474908) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 8781442889593360089100) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590604) (lf 8117459195324550135844) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473749)) (node (node (lf 10920940896786848227366) (lf 1144031964640034902) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16040714439) (lf 8560027918612425900046) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 1062970465587003460) (lf 8121131061) (lf 8121131061)) (lf 878307490654584856))) (node (node (node (lf 3288604687) (lf 878304193596047406) (lf 3288604687) (lf 3288604687)) (node (lf 466983) (lf 135805658841120) (lf 466983) (lf 466983)) (node (lf 69825498701855) (lf 1071938082557263892) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 10404369013426366930962) (lf 1035951072684589152) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362592287) (lf 639588117464072204) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 129749620391968) (lf 131407277777063) (lf 131407277777063)) (lf 3506473)) (node (node (lf 4362346525) (lf 9150539909450900865052) (lf 4362346525) (lf 4362346525)) (node (lf 876621) (lf 1152998479011381260) (lf 876621) (lf 876621)) (node (lf 13503516619794991923246) (lf 8560280132286187012132) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391845)) (node (node (lf 163834346455074) (lf 9371954901322555981888) (lf 163834346455074) (lf 163834346455074)) (node (lf 1744981) (lf 990869989521653774) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 8707908146763358076998) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 810733704162213916)))) (node (node (node (node (lf 548883) (lf 878294296917508126) (lf 548883) (lf 548883)) (node (lf 131403519221903) (lf 98415686582284) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108003719927611542) (lf 127552879132686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 1153051255569743952) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 1135014320561684532) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 11811577904) (lf 4362543157) (lf 4362543157)) (node (lf 70925010214945) (lf 96767358402586) (lf 70925010214945) (lf 70925010214945)) (lf 17249050849)) (node (node (lf 51129237069837) (lf 7822131141761518780444) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575985) (lf 8117261023746805940236) (lf 8657575985) (lf 8657575985)) (node (lf 13282128667113555558440) (lf 15570108448) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277117)) (node (node (lf 125905692565667) (lf 8265096195010743402526) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925259) (lf 8191020979543525720078) (lf 1925259) (lf 1925259)) (node (lf 1153052362330144944) (lf 1062946276331094064) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 3309935))) (node (node (node (lf 13490266265) (lf 878304193193394216) (lf 13490266265) (lf 13490266265)) (node (lf 106114751783085) (lf 1112497969141694478) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569883) (lf 792714901499150356) (lf 14698569883) (lf 14698569883)) (lf 141304224768237)) (node (node (lf 954862087250813074) (lf 1026927930309902400) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711688377) (lf 135802974240838) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 140747824168986) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 120956816408724) (lf 783720903631814684) (lf 120956816408724) (lf 120956816408724)) (node (lf 1859779) (lf 738667309266403340) (lf 1859779) (lf 1859779)) (node (lf 9150634525732254580904) (lf 1153051255569743904) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162443)) (node (node (lf 11745435815) (lf 1135006073687605300) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 990869989521358862) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 655428) (lf 2023603) (lf 2023603)) (lf 3219847))) (node (node (node (lf 3154370575) (lf 109964250415176) (lf 3154370575) (lf 3154370575)) (node (lf 1466531) (lf 108863664209952) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 96766955749396) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711704186634747966)) (node (node (lf 1261025489527685140) (lf 1026937276360065108) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8389091381) (lf 15838576691) (lf 8389091381) (lf 8389091381)) (node (lf 1062977070778040484) (lf 11811553312) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277083)) (node (node (lf 855771350710796430) (lf 7084387479601361141788) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575865442498) (lf 999876089398984716) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726117) (lf 990882084149657636) (lf 15906726117) (lf 15906726117)) (lf 3490139)) (node (node (lf 11879653543) (lf 1117018063457157220) (lf 11879653543) (lf 11879653543)) (node (lf 16040714383) (lf 792711604306575374) (lf 16040714383) (lf 16040714383)) (node (lf 7852564533) (lf 990900775847329862) (lf 7852564533) (lf 7852564533)) (lf 1008913529116033048))) (node (node (node (lf 5436088333) (lf 963877534318641198) (lf 5436088333) (lf 5436088333)) (node (lf 319511) (lf 135800692441124) (lf 319511) (lf 319511)) (node (lf 123710025162911) (lf 792718200034033690) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590881)) (node (node (lf 120407194837147) (lf 1035953271707844708) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 8117206980551277395980) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 13288128544) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244331)) (node (node (lf 53330676293657) (lf 9150593952646429409308) (lf 53330676293657) (lf 53330676293657)) (node (lf 745539) (lf 129751768203276) (lf 745539) (lf 745539)) (node (lf 17114718439) (lf 891809487940780080) (lf 17114718439) (lf 17114718439)) (lf 3408231)) (node (node (lf 130304007577765) (lf 8486529204579442917448) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879316) (lf 1152999578522910734) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974935) (lf 15570108496) (lf 974935) (lf 974935)) (lf 864776899690758172)))) (node (node (node (node (lf 1597579) (lf 878307491057238046) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410598) (lf 9396215820) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 8560280120191559106574) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 129757136912476) (lf 17114833147) (lf 17114833147))) (node (node (lf 83418980840614172431630340) (lf 954870335869190202) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543145) (lf 1112511165563125808) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 999883785980379162) (lf 141302345490653) (lf 141302345490653)) (lf 17249018049)) (node (node (lf 51129505521685) (lf 9150296715071022415900) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197695665) (lf 738667307118886924) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257833) (lf 999920069864292384) (lf 15638257833) (lf 15638257833)) (lf 3522881)) (node (node (lf 125906229469349) (lf 8412616109902717845544) (lf 125906229469349) (lf 125906229469349)) (node (lf 6241787981) (lf 6493947546356924235790) (lf 6241787981) (lf 6241787981)) (node (lf 140753327947952) (lf 127555160834096) (lf 140753327947952) (lf 140753327947952)) (lf 3391859))) (node (node (node (lf 13423149208) (lf 963877533915988008) (lf 13423149208) (lf 13423149208)) (node (lf 12953460911) (lf 1062947927880466446) (lf 12953460911) (lf 12953460911)) (node (lf 68725718605909) (lf 9932374036) (lf 68725718605909) (lf 68725718605909)) (lf 141304224719069)) (node (node (lf 5838675991) (lf 1144021520621748288) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 2023504) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 891802890870751264) (lf 57731139018789) (lf 57731139018789)) (lf 3440913)) (node (node (lf 18144022454287) (lf 954857689472204828) (lf 18144022454287) (lf 18144022454287)) (node (lf 97926681079912863791333380) (lf 8707601870102859120652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893035) (lf 792723699739787300) (lf 893035) (lf 893035)) (lf 3293515)) (node (node (lf 15503581351) (lf 1135009372222488634) (lf 15503581351) (lf 15503581351)) (node (lf 5436465167) (lf 1152999578522615822) (lf 5436465167) (lf 5436465167)) (node (lf 1859795) (lf 130849266335812) (lf 1859795) (lf 1859795)) (lf 3441023))) (node (node (node (lf 113811198828687) (lf 125357413204068) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568007182266614972436) (lf 2023456) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9298167940976811344028) (lf 9932668948) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445881521099734106334)) (node (node (lf 10268893333) (lf 1144030866671910996) (lf 10268893333) (lf 10268893333)) (node (lf 8389140509) (lf 1112518865097424988) (lf 8389140509) (lf 8389140509)) (node (lf 1892455) (lf 1062946276330831904) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 999903581552427150) (lf 9371783744745506291740) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729796874311) (lf 108861046964236) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676941) (lf 1071946878650286116) (lf 15906676941) (lf 15906676941)) (lf 3293533)) (node (node (lf 128104984289445) (lf 1144050656337707128) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 8117360104038119899150) (lf 5839167571) (lf 5839167571)) (node (lf 16712114389) (lf 1071965570347958342) (lf 16712114389) (lf 16712114389)) (lf 1135014318682636312))) (node (node (node (lf 1204243) (lf 1116999921649516590) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 135800692539428) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194702) (lf 10335027226) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14167680482238421270592)) (node (node (lf 8043492070650799079562) (lf 1117019164512288870) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 8781289767206029213708) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 1062958370958917664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801)) (node (node (lf 303139) (lf 9298185919634883772444) (lf 303139) (lf 303139)) (node (lf 1695949) (lf 8781650055176219508748) (lf 1695949) (lf 1695949)) (node (lf 9372022478413690945710) (lf 999895880608284720) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178857)) (node (node (lf 129754184655012) (lf 9371981927318366765128) (lf 129754184655012) (lf 129754184655012)) (node (lf 134155184283858) (lf 8560181040999756775438) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023639) (lf 999920069864292432) (lf 2023639) (lf 2023639)) (lf 954870333855924252)))) (node (node (node (node (lf 106663500726410) (lf 1026927928028200990) (lf 106663500726410) (lf 106663500726410)) (node (lf 1071961176664227982) (lf 1044933529236733964) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255135771) (lf 8781713106670514438158) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 130857722298476) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190675) (lf 1035935129162006586) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 1112519961656279088) (lf 8120639529) (lf 8120639529)) (node (lf 17181712606) (lf 990876586591518746) (lf 17181712606) (lf 17181712606)) (lf 3227907)) (node (node (lf 51129237020685) (lf 6420223628153316507676) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922736) (lf 76971182915596) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241481) (lf 1153042459476590624) (lf 15638241481) (lf 15638241481)) (lf 3227973)) (node (node (lf 1026919682362613922) (lf 8265096200508301541416) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5167947789) (lf 8559982882616152113166) (lf 5167947789) (lf 5167947789)) (node (lf 111830139851395718072385586) (lf 8191345257408394657840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375481))) (node (node (node (lf 1269899) (lf 1116999921246863400) (lf 1269899) (lf 1269899)) (node (lf 12953460905) (lf 98416626106394) (lf 12953460905) (lf 12953460905)) (node (lf 105180088500219139439820828) (lf 1062930883167911956) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1153060609606975724)) (node (node (lf 10671562903) (lf 1026930679290298440) (lf 10671562903) (lf 10671562903)) (node (lf 104466155454618) (lf 127555362160720) (lf 104466155454618) (lf 104466155454618)) (node (lf 107598678076773038304280644) (lf 999889283538255904) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077)) (node (node (lf 52228882915343) (lf 1116987276057837596) (lf 52228882915343) (lf 52228882915343)) (node (lf 56630687948871) (lf 792710505600253964) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 8707655926492527198244) (lf 16846266603) (lf 16846266603)) (lf 3244369)) (node (node (lf 57728185999397) (lf 1144019870012129344) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449862223) (lf 738668409583337486) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 15570108484) (lf 2007157) (lf 2007157)) (lf 878288798956634136))) (node (node (node (lf 927837191354310794) (lf 138550008963196) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1098979476296319140) (lf 135804584968224) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 9932767252) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 32437673631771) (lf 1117010368419266646) (lf 32437673631771) (lf 32437673631771)) (node (lf 1423205656265392156) (lf 5682236762817187397644) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 108203214782563847118798918) (lf 557088) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 53328528793625) (lf 8486403079600620503068) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012103) (lf 999876089399083020) (lf 15638012103) (lf 15638012103)) (node (lf 139104127590573) (lf 127554355527716) (lf 139104127590573) (lf 139104127590573)) (lf 3490145)) (node (node (lf 15637815465) (lf 9371846811632964010042) (lf 15637815465) (lf 15637815465)) (node (lf 14698602707) (lf 8781442890692871716878) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 130855172161606) (lf 16980549813) (lf 16980549813)) (lf 878294296783290396))) (node (node (node (lf 10403094675) (lf 878307492533633076) (lf 10403094675) (lf 10403094675)) (node (lf 1466535) (lf 1112510065246175268) (lf 1466535) (lf 1466535)) (node (lf 9371950412022486253726) (lf 1062934181702795290) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002305)) (node (node (lf 1286173) (lf 1144050657881211000) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 666609715228344332) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 120952453726240) (lf 57731273498665) (lf 57731273498665)) (lf 3506485)) (node (node (lf 1351717) (lf 900814494077878302) (lf 1351717) (lf 1351717)) (node (lf 1679499) (lf 5682263785514463297550) (lf 1679499) (lf 1679499)) (node (lf 17248936169) (lf 108863462883376) (lf 17248936169) (lf 17248936169)) (lf 3195245)) (node (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 990869989521752078) (lf 134155184283796) (lf 134155184283796)) (node (lf 13872528070710259515448) (lf 1044957166320730192) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1026927927893983260))))) (node (node (node (node (node (lf 286725) (lf 1134992877333479452) (lf 286725) (lf 286725)) (node (lf 7449468943) (lf 1112485874379390988) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 1152999578523009038) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 1071984262045827152) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 1026927929504596020) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 891811144321777712) (lf 2023591) (lf 2023591)) (node (lf 53332689952801) (lf 792718201376342042) (lf 53332689952801) (lf 53332689952801)) (lf 17249050873)) (node (node (lf 1946378261) (lf 6198817663272125448220) (lf 1946378261) (lf 1946378261)) (node (lf 17114325151) (lf 693631312992616460) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 140746078945312) (lf 66527500738601) (lf 66527500738601)) (lf 3522871)) (node (node (lf 95119098552483) (lf 8412526032412612132894) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925315) (lf 666610815545278478) (lf 1925315) (lf 1925315)) (node (lf 17248919729) (lf 11811815472) (lf 17248919729) (lf 17248919729)) (lf 3211631))) (node (node (node (lf 4630683653) (lf 107213927809064) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 792711603165724686) (lf 4362477609) (lf 4362477609)) (node (lf 14832853147) (lf 8117261028144852451348) (lf 14832853147) (lf 14832853147)) (node (lf 8658067565) (lf 8781713156148537688168) (lf 8658067565) (lf 8658067565))) (node (node (lf 117110136348821) (lf 954870336271843392) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 1466436) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 1153006175592775706) (lf 15772475619) (lf 15772475619)) (lf 3383707)) (node (node (lf 121506572230797) (lf 8486258964412544385052) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1062926485121400844) (lf 581699) (lf 581699)) (node (lf 16712016041) (lf 1071984262045827104) (lf 16712016041) (lf 16712016041)) (lf 3227975)) (node (node (lf 6912548903) (lf 1026916384095633454) (lf 6912548903) (lf 6912548903)) (node (lf 14832738445) (lf 891790796242812942) (lf 14832738445) (lf 14832738445)) (node (lf 2007219) (lf 8781695110963702595632) (lf 2007219) (lf 2007219)) (lf 3506553))) (node (node (node (lf 112161729912970) (lf 102266125246522) (lf 112161729912970) (lf 112161729912970)) (node (lf 417811) (lf 135801497583648) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 8707601874500905631764) (lf 139103322218709) (lf 139103322218709)) (lf 2089087)) (node (node (lf 963857191877664914) (lf 1144024269602144328) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362559517) (lf 140754065293392) (lf 4362559517) (lf 4362559517)) (node (lf 134706081079461) (lf 96761587040288) (lf 134706081079461) (lf 134706081079461)) (lf 3522841)) (node (node (lf 122606218076303) (lf 6862999529118679597084) (lf 122606218076303) (lf 122606218076303)) (node (lf 963883583378350274) (lf 891789696731480076) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1639370194860933196) (lf 8560181053094384680996) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3490133)) (node (node (lf 10920940896786848227364) (lf 1026943871886327904) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13893165199) (lf 8707601871202370748430) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 1153043558988234820) (lf 8389566565) (lf 8389566565)) (lf 900827138058944536))) (node (node (node (lf 5436088335) (lf 878307492130979886) (lf 5436088335) (lf 5436088335)) (node (lf 466967) (lf 140746078707744) (lf 466967) (lf 466967)) (node (lf 69825364451415) (lf 1153002877057892372) (lf 69825364451415) (lf 69825364451415)) (lf 70927023808609)) (node (node (lf 10404369013426501148690) (lf 1117015865977405536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523358271) (lf 7305550241306580729868) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 130849266237472) (lf 128108608413863) (lf 128108608413863)) (lf 3522857)) (node (node (lf 6509830173) (lf 8265105201110486532124) (lf 6509830173) (lf 6509830173)) (node (lf 647235) (lf 120955675049996) (lf 647235) (lf 647235)) (node (lf 13503584176538449985582) (lf 8707854084876131860516) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457381)) (node (node (lf 163834346553390) (lf 9298194946625347829824) (lf 163834346553390) (lf 163834346553390)) (node (lf 51132995510293) (lf 1044913185855406094) (lf 51132995510293) (lf 51132995510293)) (node (lf 991351) (lf 8781695123058330501190) (lf 991351) (lf 991351)) (lf 878300893853155356)))) (node (node (node (node (lf 548899) (lf 878297595452440606) (lf 548899) (lf 548899)) (node (lf 131403384938639) (lf 135799081926668) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 129751902421006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523849851) (lf 1153052355081388112) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801187861) (lf 1144021519816441908) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 12013928496) (lf 3825639465) (lf 3825639465)) (node (lf 12987084341976450695200) (lf 8117360110635189665818) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249050817)) (node (node (lf 6241361947) (lf 7895918118056491204636) (lf 6241361947) (lf 6241361947)) (node (lf 8657575969) (lf 8191048000041778364428) (lf 8657575969) (lf 8657575969)) (node (lf 15638257893) (lf 15838576672) (lf 15638257893) (lf 15638257893)) (lf 3350935)) (node (node (lf 125906229436579) (lf 9298167906335885885470) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058124478226382986) (lf 8559955861018387841038) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 130857723297968) (lf 1071953475720052784) (lf 130857723297968) (lf 130857723297968)) (lf 3342703))) (node (node (node (lf 1376408) (lf 878307491728326696) (lf 1376408) (lf 1376408)) (node (lf 11879702701) (lf 98415820800014) (lf 11879702701) (lf 11879702701)) (node (lf 16846119067) (lf 81368424120340) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 954862087519248530) (lf 1035935129564659776) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416524441) (lf 1062958375723958342) (lf 12416524441) (lf 12416524441)) (node (lf 55531981545509) (lf 8707908122574102265882) (lf 55531981545509) (lf 55531981545509)) (lf 3293453)) (node (node (lf 120956816408716) (lf 810742501396086812) (lf 120956816408716) (lf 120956816408716)) (node (lf 55531042054213) (lf 738667310071709708) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 1153052355081388064) (lf 1925227) (lf 1925227)) (lf 3195211)) (node (node (lf 15503532199) (lf 864793394579767354) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 999877188910317582) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 120952453726276) (lf 2056419) (lf 2056419)) (lf 3416479))) (node (node (node (lf 5301854223) (lf 116561320181844) (lf 5301854223) (lf 5301854223)) (node (lf 1466515) (lf 135802974158880) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 8117360107336654782484) (lf 139103053717661) (lf 139103053717661)) (lf 115457138711704186634616894)) (node (node (lf 10330428900450345598996) (lf 1035944475614822484) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389091357) (lf 15839158380) (lf 8389091357) (lf 8389091357)) (node (lf 1099005867797004452) (lf 990888681219162144) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3293467)) (node (node (lf 999886538786652302) (lf 8264979100320919928860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 1044912086343778316) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 999889283538616356) (lf 16980484331) (lf 16980484331)) (lf 3178845)) (node (node (lf 15637749927) (lf 1144039661221429348) (lf 15637749927) (lf 15637749927)) (node (lf 6510223433) (lf 7305703364793423233038) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 999907975236288582) (lf 7852433461) (lf 7852433461)) (lf 1026927927625547800))) (node (node (node (lf 5436219405) (lf 1008913530592428078) (lf 5436219405) (lf 5436219405)) (node (lf 93696104730989123072213014) (lf 891811143516471332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 84666959003674) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 102815008776339) (lf 1117018065000661092) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 8190993956846249820172) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 990900775847247904) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260715)) (node (node (lf 6510092321) (lf 9371954881531346681884) (lf 6510092321) (lf 6510092321)) (node (lf 876611) (lf 130851279847436) (lf 876611) (lf 876611)) (node (lf 16040911023) (lf 96762392510512) (lf 16040911023) (lf 16040911023)) (lf 3424615)) (node (node (lf 130304007577741) (lf 9150611991234194735176) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509764628) (lf 891790796914212878) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2040055) (lf 15838576720) (lf 2040055) (lf 2040055)) (lf 878307490923020316)))) (node (node (node (node (lf 1335443) (lf 900827138461597726) (lf 1335443) (lf 1335443)) (node (lf 1071953480082833550) (lf 16577036300) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241869851) (lf 8560289127390813863950) (lf 6241869851) (lf 6241869851)) (node (lf 16980598971) (lf 140752253354076) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371454885892) (lf 963877535123947578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 1044933531652653104) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668572) (lf 1044919782925172762) (lf 140752589668572) (lf 140752589668572)) (lf 17248821441)) (node (node (lf 2214830093) (lf 9297870667660967264284) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272048) (lf 792710503452639244) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904835915977) (lf 1044956066809085984) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 125906229502117) (lf 8486403086197690269736) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315529805) (lf 693632412504244238) (lf 7315529805) (lf 7315529805)) (node (lf 958563) (lf 129754184122416) (lf 958563) (lf 958563)) (lf 3424627))) (node (node (node (lf 13423149208) (lf 1008913530189774888) (lf 13423149208) (lf 13423149208)) (node (lf 106114751766697) (lf 806234503587856410) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057749) (lf 990873288056242196) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653533)) (node (node (lf 5838659603) (lf 954873085252239432) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 120958292295760) (lf 516155) (lf 516155)) (node (lf 64328745918533) (lf 90165322481696) (lf 64328745918533) (lf 64328745918533)) (lf 3490065)) (node (node (lf 52229017165851) (lf 1008900885000749084) (lf 52229017165851) (lf 52229017165851)) (node (lf 97926681115943859833552900) (lf 8781388846397831544844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 909419) (lf 96768029491236) (lf 909419) (lf 909419)) (lf 3342667)) (node (node (lf 1035923583082487970) (lf 900825490133680192) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6375989319) (lf 6493992582353198022670) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 140746078945348) (lf 1859763) (lf 1859763)) (lf 3506559))) (node (node (node (lf 95668115988618) (lf 126456924831846) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 120952453488672) (lf 101716973625493) (lf 101716973625493)) (node (lf 9298167940976811278492) (lf 990873288056537108) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445881521099734106302)) (node (node (lf 12416393365) (lf 1008923977362178134) (lf 12416393365) (lf 12416393365)) (node (lf 8389042205) (lf 1062977067421630568) (lf 8389042205) (lf 8389042205)) (node (lf 61029942616135) (lf 1071953475719790624) (lf 61029942616135) (lf 61029942616135)) (lf 3326241)) (node (node (lf 2214846493) (lf 7896071240443822080028) (lf 2214846493) (lf 2214846493)) (node (lf 57729796874309) (lf 8560181039900245147660) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 1153011673150914596) (lf 15906676909) (lf 15906676909)) (lf 3342685)) (node (node (lf 12416524453) (lf 1144052855360962684) (lf 12416524453) (lf 12416524453)) (node (lf 6107603027) (lf 8191147080333092323342) (lf 6107603027) (lf 6107603027)) (node (lf 16712114357) (lf 1153030364848586822) (lf 16712114357) (lf 16712114357)) (lf 1144021517937393688))) (node (node (node (lf 1812111379) (lf 1135014320159031342) (lf 1812111379) (lf 1812111379)) (node (lf 1515671) (lf 12013830180) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194654) (lf 990876586591125530) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304359002361)) (node (node (lf 8043618172539944263818) (lf 1135033563021803622) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 9445372553860781031436) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 1071965570347876384) (lf 1908841) (lf 1908841)) (lf 3211569)) (node (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 1679555) (lf 8707908114877520871436) (lf 1679555) (lf 1679555)) (node (lf 16040960233) (lf 1044931877553078320) (lf 16040960233) (lf 16040960233)) (lf 3228009)) (node (node (lf 129754184654988) (lf 9372062992111659581512) (lf 129754184654988) (lf 129754184654988)) (node (lf 120960574963860) (lf 8781541969884674048014) (lf 120960574963860) (lf 120960574963860)) (node (lf 2039929) (lf 1044956066809086032) (lf 2039929) (lf 2039929)) (lf 963877533110681628)))) (node (node (node (node (lf 1409392645) (lf 1035935127282958366) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 1112516660705427468) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 9445795893325266255886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034554964132026) (lf 140753327095916) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99516339626131) (lf 1116999922454822970) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639513) (lf 135802974158916) (lf 8120639513) (lf 8120639513)) (node (lf 17181712604) (lf 999883785980477466) (lf 17181712604) (lf 17181712604)) (lf 3293443)) (node (node (lf 6241361941) (lf 7379454319987958022172) (lf 6241361941) (lf 6241361941)) (node (lf 1153027620231119024) (lf 9395503116) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241449) (lf 1044957166320730144) (lf 15638241449) (lf 15638241449)) (lf 3260741)) (node (node (lf 1026919682631049378) (lf 9298167911833444024360) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7315628109) (lf 9445426598155821203470) (lf 7315628109) (lf 7315628109)) (node (lf 2023669) (lf 8781641067768174051376) (lf 2023669) (lf 2023669)) (lf 3408249))) (node (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 864788446912544936) (lf 16577151002) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105181121531399715726917660) (lf 1071938082556870676) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 1153060609606975708)) (node (node (lf 14429659287) (lf 1035937878545055816) (lf 14429659287) (lf 14429659287)) (node (lf 137451705688242) (lf 135805256138832) (lf 137451705688242) (lf 137451705688242)) (node (lf 107598382910851810972958756) (lf 1044925280483049504) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3293461)) (node (node (lf 86440483642843358226989070) (lf 1135001674567352348) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 98531217821735768226848834) (lf 96766418878476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943843) (lf 8781442902787499622436) (lf 16040943843) (lf 16040943843)) (lf 3293521)) (node (node (lf 89464347826477860678582308) (lf 1144024268058640456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989263) (lf 90169483231246) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 15838576708) (lf 8389599349) (lf 8389599349)) (lf 878294296514854936))) (node (node (node (lf 2214715405) (lf 138551552737404) (lf 2214715405) (lf 2214715405)) (node (lf 1098979476296319124) (lf 127555362160672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701915) (lf 999880487445594132) (lf 69825498701915) (lf 69825498701915)) (lf 2105473)) (node (node (lf 10404224882845128286226) (lf 1135024766928781398) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564735) (lf 639588115048153100) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 120952453627936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326245)) (node (node (lf 4362346527) (lf 9150485866255372320796) (lf 4362346527) (lf 4362346527)) (node (lf 15570903238) (lf 1044912086343876620) (lf 15570903238) (lf 15570903238)) (node (lf 9298226494919463764140) (lf 129753378816036) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3514795)) (node (node (lf 15637881001) (lf 9150611983537613340730) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 891790796243107854) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 8707854103567829532742) (lf 16443547861) (lf 16443547861)) (lf 94568470110236))) (node (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 1564839) (lf 1044933530847346724) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 1071941381091754010) (lf 1843297) (lf 1843297)) (lf 17249067257)) (node (node (lf 18143888236565) (lf 1144052856904466556) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 666609716033650700) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755017) (lf 122052099571744) (lf 66527500755017) (lf 66527500755017)) (lf 3359031)) (node (node (lf 55528894308389) (lf 963864888861179934) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695939) (lf 666610812324053006) (lf 1695939) (lf 1695939)) (node (lf 16040927409) (lf 8117459201921619902512) (lf 16040927409) (lf 16040927409)) (lf 3244397)) (node (node (lf 3288719375) (lf 9298276031209849946212) (lf 3288719375) (lf 3288719375)) (node (lf 52232641470535) (lf 999877188910710798) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466164280) (lf 1062971565098647632) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 286727) (lf 1135014318951071772) (lf 286727) (lf 286727)) (node (lf 97318524477583) (lf 98415686483980) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 120955809267726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 1153049056546455632) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29139004497941) (lf 1035935128759353396) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023575) (lf 1112497971423395888) (lf 2023575) (lf 2023575)) (node (lf 53332555735073) (lf 7305703371390492999706) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751841)) (node (node (lf 51129237069845) (lf 774706007795548188) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 693631313797922828) (lf 1581121) (lf 1581121)) (node (lf 57731139051561) (lf 14764703776) (lf 57731139051561) (lf 57731139051561)) (lf 3178813)) (node (node (lf 99517145063587) (lf 8264979101420431556638) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925339) (lf 81373390077966) (lf 1925339) (lf 1925339)) (node (lf 17248886961) (lf 990888681219424304) (lf 17248886961) (lf 17248886961)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 878297596123529256) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381430824) (lf 98415820701710) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967070931) (lf 8559982885914686996500) (lf 14967070931) (lf 14967070931)) (lf 8658067549)) (node (node (lf 810733705035423890) (lf 963877535526600768) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526441) (lf 2023492) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 122056126218266) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 121506572181645) (lf 9150341751067296202780) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1071933684510359564) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 1153049056546455584) (lf 15638012073) (lf 15638012073)) (lf 3293511)) (node (node (lf 6912598055) (lf 837768498280611892) (lf 6912598055) (lf 6912598055)) (node (lf 15906480269) (lf 78070694543374) (lf 15906480269) (lf 15906480269)) (node (lf 2056439) (lf 108857020432452) (lf 2056439) (lf 2056439)) (lf 3539321))) (node (node (node (lf 918828892453707914) (lf 107214867365946) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482931) (lf 12013043744) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 792714902841458708) (lf 123709890928797) (lf 123709890928797)) (lf 70927023726687)) (node (node (lf 1253401) (lf 963886881576763476) (lf 1253401) (lf 1253401)) (node (lf 8389140539) (lf 14764703795) (lf 8389140539) (lf 8389140539)) (node (lf 1099008067021611234) (lf 891809487940616224) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3162395)) (node (node (lf 122606218043535) (lf 7084360458003596869660) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035941177416278210) (lf 76971183210508) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1639378441399517260) (lf 8781541981979301953572) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3359063)) (node (node (lf 97318121824421) (lf 1144037462198173792) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040845519) (lf 8781388847497343172622) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 1071984262045827140) (lf 8389566549) (lf 8389566549)) (lf 954870333587488792))) (node (node (node (lf 5436219407) (lf 900827139535339566) (lf 5436219407) (lf 5436219407)) (node (lf 516135) (lf 140746079264800) (lf 516135) (lf 516135)) (node (lf 69825364418591) (lf 120956211920916) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808577)) (node (node (lf 87421711769747) (lf 1135030264486920288) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 639588118269378572) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 140746078847008) (lf 131407143526599) (lf 131407143526599)) (lf 3162411)) (node (node (lf 4362346521) (lf 9371909845535072895004) (lf 4362346521) (lf 4362346521)) (node (lf 745551) (lf 122055186694156) (lf 745551) (lf 745551)) (node (lf 16040943847) (lf 8560289139485441769508) (lf 16040943847) (lf 16040943847)) (lf 3539301)) (node (node (lf 163834346553378) (lf 9371900862525073948744) (lf 163834346553378) (lf 163834346553378)) (node (lf 12544308438262509879364) (lf 1062927584633323534) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040503) (lf 14764703824) (lf 1040503) (lf 1040503)) (lf 837755301926486044)))) (node (node (node (node (lf 9518817198302440767492) (lf 878300893987373086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 131404458745999) (lf 9395658764) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 130851414065166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833435) (lf 122060555403356) (lf 8523833435) (lf 8523833435))) (node (node (lf 83417800140907063963435012) (lf 878307492936286266) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 990890336124108848) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450596896) (lf 8781442897289941483546) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304224555201)) (node (node (lf 18143888187405) (lf 8264852999531353325596) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 8559982881516640485388) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712016103) (lf 15972810784) (lf 16712016103) (lf 16712016103)) (lf 3375425)) (node (node (lf 99517413531813) (lf 1026915284315570216) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 8707529813608332689422) (lf 1679437) (lf 1679437)) (node (lf 140753462198448) (lf 120958090969136) (lf 140753462198448) (lf 140753462198448)) (lf 3482023))) (node (node (node (lf 1638552) (lf 900827139132686376) (lf 1638552) (lf 1638552)) (node (lf 106114751783081) (lf 135799216144398) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 891794094777696276) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 1237015) (lf 1116999922857476160) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 1112518863621029958) (lf 16711622825) (lf 16711622825)) (node (lf 59930430971973) (lf 792723697592205344) (lf 59930430971973) (lf 59930430971973)) (lf 3326221)) (node (node (lf 120956816359564) (lf 837764099160358940) (lf 120956816359564) (lf 120956816359564)) (node (lf 97926681115943860034904130) (lf 90169349013516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976939) (lf 792723698934480932) (lf 7449976939) (lf 7449976939)) (lf 3244363)) (node (node (lf 11745419427) (lf 1026922981165400122) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 1044913185855111182) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 122052099571780) (lf 2056403) (lf 2056403)) (lf 3359103))) (node (node (node (lf 5301985295) (lf 117660831809622) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 12013142048) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 8781442893991406600212) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 115457138711701987074490430)) (node (node (lf 1261038684137005078) (lf 1117009268907638868) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362510365) (lf 16577822828) (lf 4362510365) (lf 4362510365)) (node (lf 1099008066820260004) (lf 999895880608120864) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326235)) (node (node (lf 999903581552459926) (lf 9150422815860589019164) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 1071933684510654476) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 1044925280483409956) (lf 139104127639725) (lf 139104127639725)) (lf 3195229)) (node (node (lf 101716705222821) (lf 1135033561478299750) (lf 101716705222821) (lf 101716705222821)) (node (lf 12396644407632502292552) (lf 792711605111881742) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980582645) (lf 1044943972181082182) (lf 16980582645) (lf 16980582645)) (lf 1035935126880305176))) (node (node (node (lf 5436219425) (lf 1026927929101942830) (lf 5436219425) (lf 5436219425)) (node (lf 1515699) (lf 1112497970618089508) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 891797393312579610) (lf 122610245099679) (lf 122610245099679)) (lf 70926889394241)) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 8559928838321111941132) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 999907975236206624) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309867)) (node (node (lf 87046201075363972919820312) (lf 8486529180390187106332) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 876635) (lf 140746884644876) (lf 876635) (lf 876635)) (node (lf 17114718383) (lf 11811717168) (lf 17114718383) (lf 17114718383)) (lf 3457383)) (node (node (lf 130303739076749) (lf 9371972920119112007752) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 108861181181966) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089207) (lf 15972810832) (lf 2089207) (lf 2089207)) (lf 900805696709787676)))) (node (node (node (node (lf 1597587) (lf 954870333990141982) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410574) (lf 1112510063635562508) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376087579) (lf 8707908115977032499214) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 129757271130206) (lf 17114816699) (lf 17114816699))) (node (node (lf 83418980840616371656237060) (lf 1008913531397734458) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120705081) (lf 1112516663121346608) (lf 8120705081) (lf 8120705081)) (node (lf 15101313244) (lf 891797393983979546) (lf 15101313244) (lf 15101313244)) (lf 9482770506747171569856)) (node (node (lf 6241394717) (lf 9371657643955939688476) (lf 6241394717) (lf 6241394717)) (node (lf 1153027620231119024) (lf 76970377609228) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915945) (lf 1062970465587003424) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)) (node (node (lf 810742502202319010) (lf 9150485872852442087464) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6241755205) (lf 693632413309550606) (lf 6241755205) (lf 6241755205)) (node (lf 958547) (lf 130853695766576) (lf 958547) (lf 958547)) (lf 3506547))) (node (node (node (lf 1155211) (lf 1026927928699289640) (lf 1155211) (lf 1155211)) (node (lf 11879686313) (lf 1112479278249050138) (lf 11879686313) (lf 11879686313)) (node (lf 53332555767837) (lf 999880487445200916) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527069)) (node (node (lf 5838725143) (lf 963880284506996808) (lf 5838725143) (lf 5838725143)) (node (lf 483355) (lf 122057803939920) (lf 483355) (lf 483355)) (node (lf 59930162274341) (lf 11006148640) (lf 59930162274341) (lf 59930162274341)) (lf 3391763)) (node (node (lf 34636831121423) (lf 1026915283510263836) (lf 34636831121423) (lf 34636831121423)) (node (lf 1630279) (lf 792710504794947596) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8117360116132747804708) (lf 16040960235) (lf 16040960235)) (lf 3178833)) (node (node (lf 1384489) (lf 1116998272247857216) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 738668408778031118) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 14764703812) (lf 1728691) (lf 1728691)) (lf 3211649))) (node (node (node (lf 113260302033034) (lf 136350985707640) (lf 113260302033034) (lf 113260302033034)) (node (lf 134702322458773) (lf 135804450734112) (lf 134702322458773) (lf 134702322458773)) (node (lf 9298154428528259072156) (lf 891794095449096212) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445881521099733975230)) (node (node (lf 101165338640532) (lf 1026938375871692886) (lf 101165338640532) (lf 101165338640532)) (node (lf 1423172670513905692) (lf 1112518865902731368) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 57731273252903) (lf 108856349327392) (lf 57731273252903) (lf 57731273252903)) (lf 3178789)) (node (node (lf 2214846489) (lf 8486367050803601473564) (lf 2214846489) (lf 2214846489)) (node (lf 1477237857281687620) (lf 9395896332) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16980484269) (lf 120957285662756) (lf 16980484269) (lf 16980484269)) (lf 3318163)) (node (node (lf 15637749925) (lf 9371846805035894243374) (lf 15637749925) (lf 15637749925)) (node (lf 5839151123) (lf 8560081961807954444302) (lf 5839151123) (lf 5839151123)) (node (lf 16980549861) (lf 120959567364166) (lf 16980549861) (lf 16980549861)) (lf 878288799225069596))) (node (node (node (lf 82814444134824463330082835) (lf 1144021519413788718) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2023609) (lf 16577232932) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 999883785980084250) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17249067261)) (node (node (lf 8043618171440365453450) (lf 1144040762276560998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 5682263784414951669772) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 1153030364848504864) (lf 66527500755045) (lf 66527500755045)) (lf 3391797)) (node (node (lf 15235063971) (lf 9298275991627431346204) (lf 15235063971) (lf 15235063971)) (node (lf 1794253) (lf 8781695091172493295628) (lf 1794253) (lf 1794253)) (node (lf 17248936173) (lf 1071953475719954480) (lf 17248936173) (lf 17248936173)) (lf 3309929)) (node (node (lf 129753983254668) (lf 9372081006510169096264) (lf 129753983254668) (lf 129753983254668)) (node (lf 134154714497172) (lf 9445624756539425865742) (lf 134154714497172) (lf 134154714497172)) (node (lf 13872528070710259515496) (lf 1062970465587003472) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1008892087766876188)))) (node (node (node (node (lf 2483134469) (lf 1116999920575774750) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622121) (lf 1071955127001006092) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 6051225691885624573972) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 8707863122861712195676) (lf 2072701) (lf 2072701))) (node (node (lf 99516339658901) (lf 1135014320964337722) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 5369266227) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1044919782925271066) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 6241361933) (lf 7822176177757792567324) (lf 6241361933) (lf 6241361933)) (node (lf 140750441873584) (lf 990868890009731084) (lf 140750441873584) (lf 140750441873584)) (node (lf 136904835899593) (lf 1062971565098647584) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 1026919682631073957) (lf 9298275998224501112872) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6241755149) (lf 738668406630514702) (lf 6241755149) (lf 6241755149)) (node (lf 2056437) (lf 8560289146082511536176) (lf 2056437) (lf 2056437)) (lf 3424633))) (node (node (node (lf 1207006483456303108) (lf 1144021519011135528) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 434227) (lf 98417296834592) (lf 434227) (lf 434227)) (node (lf 105181121517887267174711324) (lf 738671707312914452) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 1153060609606910172)) (node (node (lf 10671546515) (lf 1117002671837872200) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 135805524607056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678058756990325784612) (lf 1062939679260966944) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375385)) (node (node (lf 86441664369572064459407374) (lf 1144008873822109724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98530627489893313900199942) (lf 8117360102938608271372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846282987) (lf 11006410788) (lf 16846282987) (lf 16846282987)) (lf 3342673)) (node (node (lf 10920940892388331929636) (lf 1135023665873649748) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731087) (lf 8117306060842591354894) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 15972810820) (lf 8121131109) (lf 8121131109)) (lf 107213927677976))) (node (node (node (lf 3288457229) (lf 139651064365182) (lf 3288457229) (lf 3288457229)) (node (lf 9002839869819446395028) (lf 135805256138784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701911) (lf 1044916484390387732) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 10404368998033204142098) (lf 1144031966183538774) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592315) (lf 6051171644292049518604) (lf 4362592315) (lf 4362592315)) (node (lf 108203214755541699262988326) (lf 122052099473440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375401)) (node (node (lf 6509830175) (lf 9371846795140289593372) (lf 6509830175) (lf 6509830175)) (node (lf 647245) (lf 1062926485121794060) (lf 647245) (lf 647245)) (node (lf 1957999) (lf 130852890460196) (lf 1957999) (lf 1957999)) (lf 3539297)) (node (node (lf 8560118009301034123428) (lf 9371846814931498893376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698569875) (lf 78070694838286) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 8707863110767084290118) (lf 16443547829) (lf 16443547829)) (lf 107213927710748))) (node (node (node (lf 10403111059) (lf 954870335466537012) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 1112516662316040228) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 6493992588950267789338) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969537)) (node (node (lf 18143888236557) (lf 774704908015468568) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 81373255860236) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 127550328799264) (lf 66527500754985) (lf 66527500754985)) (lf 3408183)) (node (node (lf 10773132748219717271556) (lf 1008900885134966814) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794255) (lf 6051198666989325418510) (lf 1794255) (lf 1794255)) (node (lf 17248936113) (lf 8191246178216592326704) (lf 17248936113) (lf 17248936113)) (lf 3260781)) (node (node (lf 7449485359) (lf 806222408020246540) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 1044913185855504398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 1071978764487606352) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1035935127148740636))))))
set_option maxRecDepth 524288 in
private def p25427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ac1094c6f8be6030c20546b98f321ae23acc79f0eb1315e3638ba58f521c5a58cc0d704e6084a1decc6f0c3e08741d58b19006e2e946e88f4d0c4a0e9462b8dcd077a2fb467483091e2e399c0218045060204940a78e6903e6325c76cc275017602fc15b8315005a223c0c24c579baa0e941d5841f0926113c22a80fb024e049462b8c971db23c6678b8e67026207ec79586cd0eae1bbc7994ed98926107c55583ab17da0efc6e98f1d0ca23b625d2cc6f174a01bc679862919d92e9658c83a5075e0ec41d9803d18de187c1d5806f19e62e9467a8cef1e3218940a3853f19ed1b5638686d49e9f3c74328844f1db33b642394ed78a7a0e3229fc41f0926194422784730be63b5a29ec53f0a7a16e27a6cdd10c52372a7a5c03900b53d2679982b71e8f1bb436580e096333cb4036806f16313d166f08dd3077637326f0c3b1075e37827a1cb5100be2fb27a0c56907193cfe30a82bc9e7b0cac2dc4f3b856e0b62637cc6f1b913ce615483149e6f0eac78b4f3586ce0d7c3bc87810f521d5c36386ad01be000c01f4f3386d23c7a798ce630ef13cbe06a82889e5b33a40348b509e570d9c76d4f29856e038278dc1451e213c363c4870a8d5f1c343574c6f876631bc0378ba498df00e478d83af075601bc7868cef18de1de43d480590dce3c82793c651083e0e94093849308a23c9c239474f8f561d3a793c3ef08153c963bf8f239cba10f2790c36903f63c7e15b81e49e3b107c328849308ed3c6e1d983ab00da01bc78ccba516323c5e01b80569e2b045c21e4f1380763c4603d8e889e1f00e402b4f0d86d20d7c2a38cf29e1717cc2f7847a9e1317cc2f784729e0f09ec2da84ec9e0b1a7c1994c6f828a31ba365c7890d953c0e2438cda9e03194423b47538a8e11e43a94eff86ea0dec77ec24d0496006a77dce390a8d383e70784871a113be6018802f055a035a77bc1a51c4d11e63ab878088eb11e41bf84749deb03042044e9b8bde0bfc74d46578bde195a15dc6150c75096e124825d04b60aec0c4807b00353bce123809f05460972777c2491ddd042e58a810b19991cd639a83709de31c6439c4eef85fa0aea302c5ed0c090fee2f683fa9ddb0be418b47f78fee2002775c5ed0a4639e2304c5ed0c1121163ee82cd10893ad6153802c8f5f3ad43d74ee98f561dea727c5ed1c9d3b9e1588e4e9dbf149476f4ee585f21a0c18e4ee38f621eba770cae100d62f3a76fc5ed055e180a76ec27f06393b6e03a80de8e331eac38c43fb8a520fea76cc0c31daf0f642054ed58d5e1c343904ed380c23362768cb4d1d9f2f940308db08a27144c0d64d819b1236041a78d74835b06b42774ecd85ea3b3207fcc2d15f603fc6104e978bda0abc74b4ecd835608bc1084ecb8bda14843014ec98bda3a5a763c5d70aa218e2762c3030ade06ac10d4ec38bda0abc2e785250c051bde2eb86f69d830a9c17c823b062d3afe05184509d7b17942e083ff0bfa1d1e75a87469c8709b472186de9d77047458547f78fee19ac40247418f5a1d0275cc1a31d553ade123829f0bb6097275ac7b10f353aae14d85e51d551b863c786e09d67155c31f4eb18e221e7e3d0879e9d5f1a843d24261848e0982750c03b04923a82756c6130c753aae0e185fd1d531b843c787a29d4f155c0fa4ea58aaa066a63bc5570c751bde2a8863a82a31bdc3ce414d829a09fc0a84713856e31da351c6a30e253a8e25084c68d831e843604ea185e60aea74fc08501991dbe3c7876e8f2317b42ea82a50c051a9635287910b353a7625084ee8def1eb437b4e9b8c2e195a37ec6a50dfa09b23b4c7b10ed13a6636087a10e213a5e2e786028d8716c414446a18d421b0a74ac2490bde185c2dc4e93848e096a12fc24704bd3a460e187690f621b7a747c3a10a66151a746c7b10e8d085e3098654842b085413e82169d1705d40da46bb8f121aea744c42501e5190e12482bd0b4e0a2212cc24704b118fe321859f0c7d3a1e1248615058139be2f685d11cdd39a612482ba89a317b473444cb8be206c425384ec863f132c2d084d086370c7c138831a9d0b17742634777806e010a189c31306220a2234fc71f0a161a7c3bb4e83806e07bc1d380449d031df473fc7990e3539f613e8316880317ac2004e7b874a049c0214e79855618221a3c327068d39de2f683fb855e18221fac3f50b460fea73ac59f0b5e0fca739c1e9008939c60d684f09cdf0abc3034e6d81460fda735c2b10c1139a615886069ccf00e402c4e65836612842764e338072015c02c8031005e030c18082ad1c65398e3d486e69cc30e6425785449cbf0a7c18c4e5d8f121d4272dc323073212dc01383329cb31a7c3774e578a6e0e3272ac02706460ccc0c18e538e3e1b6e3ab86da8dd31eac37446b18d621ba2728c53503fe078a727c5cf0c09393601381b909660602725c1db0061392615681de9c8f1eb43c947238f521c8a722c5330a89390e3d886fc9c8307440184e3f8dce1ea43534e3d83ae00c233cc3050c2619e271dc7a90d8d1ac63d586b09c731e043ab86ac8db31e6436c4e37896215123adc75d0eb50ffe1e983fe8cf317bc23686790cad38d604c801a9c6717c40d682889c630bfc30b82be9c5f0aa406b4e2d85c6058418745718bde15c4715c1b309e538a605e84089c4f127c26e4185830a006a2fbc5e50bed) (q (ReplayFast.packedGroup 6 0xee45d38f3700b502061b280e280b70ef41da83ad0e36010c1de83b9075a016c040806915cd02061de83ad0772010c02d8e39077a0eb402183b900b60da41af808102620514072862918c503960348b5881030ef41d683b700860ee402d8ed90072039418483b5043a0eac7a5820f03ea020407a831b0c7e26e431286291bf103d632e865101ea1a5449840f5825a04bc06c842900f63c2c23d80f904920af42d7860b081602bc13a831512f226ec17885e70c9204fc3da875d0da5020610e83ad076e0ee402d8ed907563d2c0fa820f01ca0c24040812d08523c0429f40e5822a045c5ac40819262241c49a831502b60aa447f405b87560da41af8d0119f62e9c31480390a8e015c09881451e69010e02182d909360ef41d68ded077a0ee41d68bf9077a010c02d82d901ca00dc23e83ad01ea02040a28f3a8103044408080fb0612107c01b83bd075a0eac1b4835f1e160cec31285470ef61eac3db86730c8a11ec16d8c231d12020403f840a867731947888ca481eb0ef4021805b05b2087418d80e50612107c1d280370756163c78b846b01ea1fb44aa838d0676159c4ab40f5874a00dc1d683ab089637c431288b113c20e3419d856713c903961dc83ad07560da41b3835f1a0234145d386250a8e1de43d486c70dce03d478b8131028a31c407283658012079a16dc0371cf503d620f803705660adc638814501e90b661de8043075a0ed42498de880b70ee41d68b5b1eb6124c1d683651c720eb47ad849306ca0c2420f821d07560da41af878100b5049e0808b0680b700e418d8f4b00b603ec08a810102222c1c7888afc80b700e42c781f5109224c42b484490719010e1de83b9076a0eb410e836906be010c18d8ed7006e0e9402d8bfd18022e9c602841f061218942a3877f0f121c2c09380fb0202044422a8451172e2e142ec807b0c76185407b4127876a0eb41dc8bfd083e0edc6018a2d145e0e9401b83ab05b20acc15b8f19172d03d609280f480b73b5c1d28037043a0c6c1da83ad07560da41af805b1c0237f467e86250616151c3bc877f0f521e24363870b1e2e04c409380fb020204447ab8c9d18ba109403d845101ee176415d4127876a0edc1d68dff07560d9c16c82db049e2adc2128c9d1e56037c62e8073024e02b42218958956f0acc55c8ab7074a00dc15b8c9d1e3304944ac87ed01ee11441c680810bb214f202dced7075a3c646808309075a0edc704841f07560d9c02d8131028a32840808f1b0c3e0adc16c80e11c761c1a78dc101075a0e941d58455024e318479586cd0eae1bbc7908e6680b711dc2b7805a9e33107c76b8037075a0eac1b4835f1e363c642a3877f0f121c2c78b81451e4e3cee73d8c229e4f0c241d68f1d85b20adc64c405b806e016a78cc3a5075a0eac30f862508aa03ec093812518ca3c646524f1b9dae00dc1d683ab06d20d7c68286250a8e1de43d486c71e2e04c40a28c711cf63d7276bc3b9075a3d6c5ad83ad083e0d9429f8e3980d22d7a29fc3ad06d20d7c29f8781826205143c0862518c7151c3bc87a90d8e3d3a3c0c06916c514fe1d58f4b08ee15bc71c436580720da41af8d011a0a2c6c31285470f021d5c356836501f6042408c8c711e3630c21b2c35f007e008466c4043877a0edc1dc83b5075a0eac0218abf1bfa30047048d011e3a0c240988145028e3284080806916be0e94793853f18c2187c79586c70f521c1c79d4043877a0edc1dc83b5075a0eac1b4835f06ca151c3bc877f0f521e24363870b1eaa00dc1d28043145e28b45fe8c03174e107c3288f1d061211cc09880c31e4e2e140888f2b05b22e5c159812501ee115400b80810c663b5a021c03706be0da42a387790f521b1c1da83ad18c62adc67e8f5f0c5a010c07d81010222327462e842500f603dc74482fd0579010e1d280370756010a7afc3ad076a33f41d2803707563d5c021ce7b18ba3c5c09880431e56049464e4c63874a00dc1af83690a8e1de43d486c7076e0eb41d5841f1ebe318c3288f1d08e6051c2f98e6708160ca47a04c23820204446114c63806e0eac73d8c631e2e044409881451e56328a7afc3b7075a0eac5288d031e3a04c40a2814718e23c9c7aecc31020a3caa7aac3bd07720eb47ad8f5516b53d6e1da83ad0e353d561de835f06d20d942a38e390ef21ea436383ad07563c7409881451e6a3d3e1b38069160e04047944f35963631c40848f349c730edc1d68e389db301a45b04365877a0edc1dc83b5075a0eac30f8365074a3d3c1b283a5006e187c1de83b5075a08741d58f5519fa0c2478b8e6700860114180812503e6053c7348ed919393d6625585449eaf03ec0808455084a32727aac3a5076e0eb41d5841f0a7e115407d8127024a318c78c8ca29e9f28bc5fe8c03083e3d3a1b2c365077938e67aa8b6086cb0ee41d6836516b72b9c0348ba686cb0ed41d683650e372d6c0348cfc86cb0edc1d683ab06d20d9c1b2835f1c722c6c5b08b471e3a04c40a2857b160e2d740808351095e39843bc877d0f521e64363871b01be000c1994e39876e0eb41d58f551e3a05142bd806919b231c467f81091c713d560348d029ea702ec77c474f8e9e1ce27a8c77b0f561ce229fcf1d028e14fa7a6c36906ca0d7c73084af0ef21df43d487990dce1c6c0f18005066538e61b4835f0042398471c803e9e67) (ReplayFast.packedGroup 6 0x3bdc2408e3b0e9913262eb84c89e5314cc7304f27882e3c961dd86fe9e333c643ba4e33868a38cc1a34f2180f6006c0ba82890286082402a478b9e1e1e2c7334f1d86ba390278dc2a304b93a26744803e8a770bec15e43ef87de14ea78ccf0f1cce0354069878b86021e2a788c3dd067537862408de09e1707ec7334f0782463c1603d80f68c330e3407b8619057901f603e840307c13c060c6801a9def04d420b80de9deb14d40f1478f876e1e3a3a8c1430ea13bae03d876508ae03dc0a182488e8b106420d83eb0e8a166a3a1c7330e853b9e17f861705791bf637e86df03853b0e1938ec29db3034c1444ed78a5e1512270c3c309c13b2e72c800e808f0e9c0f780469d8714dc4aa4e718baa39c2760c0a70bc202a274ec3c91e1d082e1e5820a9d133b54199453b8a7614e42dc4e81814e02a4049c5e11d2501ce00a8073032e093c04947ab8a6a05cc3d54e7b8e3616e429d838c9cf313b4739c5b3081136b61db8dac9ce30a943024673802a0662215c42b0b7118be31b862f0e3619cc2dc4e6f85f6092235ece590d7938c61cb8e309cdb0f2c78b4e6b878a399a732c3511c71308e0988c229c8f001c1a04e3989660cca718c3e50661196e17f86170cb538ae25084ec9c53160c2664e278d960dc26f0c413087536b625983510666135438b87230681346e0f480409a03075c016410780ea041c06f4ca58c360afa650c0bf003532760b981e298eb020c00d4c7185463a4a631c3730eed317637f8778984707ec02a4c039806078a3a6c74d0875300e378873497fb179c38687b28f63016c3b547ad869a00c23d5c20503c51ea60ba801a8f431054070411b8236007401f479987ca0cd23cbc4150f2b01d4071478f89aa0d02393c3410ac61d5c393477583a200b23b2c07b01e5082e1058e6689c7138c0da44e189c20d1a0e5c1cb03b20a223b1c3c51e1d1d761918f048e9717a477b472d8bc239b238ac0371ce519362f48e2689bf17a426f44db8bd2136a26ec5e909b90cc61918330866b0c8c19a432f86460cba199c32306650ffe2f583fe8bf717942fd45ff8bca17fa2fcc5e50bf117f62f285fc8bcf179c326464f8bce193a325c5e70c950cf6192833c86830c941a04253847e094a19fc325067d09261248f3e876b0ed41d68de08dcb1c5437246c58e2a1b12386c7a10e591bc638686f08dbb1c3436e46cf8e1a1b3a381c7ab0e0510763ae841c8e931d743a447458eba1d1235ac75d0d691cce3c787648e531e3c394405b8f5a016a03bc7ad00ed1cc63d687628da31ec4368469b8f321a6a397c7990ee91c963cc87248dff1ea437f46998f521a622cdc7970b351cb63ca859a883b1d2c20e43718e620dc2395c72f06e11c0e39683708e031ccc1b846ff8e560dc2136c70304d91ade380826c8d3b1bfc13640778d6e01da007c69d001d1a6e34d800e8d331a64007478987321e225d2c5ed1dcd2c2e3498eea835b17c40d645138be2144a55cc3dd1de9085e2f78216956f0abc7654a2f8be23a72516c6831d8127962f68e7893c317c473249a18be239c2078c03b01e103de01d80f681f300ec07c4055807201521a5c3270695194e2f7865285830924160465b8bde196a32ac5ef0ca903ce01d80f287c30ca41f04047806e011a020c0370081181e2f686068c0717b430146018bda180232cc5ef0cb1020e126808284bb091c12e44ef8be213ba4cfc5f11c5513ce2f884f289d717c427544ed8be213b2278c5f109e10d261938348868b0c9c1a244a9865612a20bcc24b02f1011601b8044933b17cc71444078be6101a207c5f3081d10262f98408881b17cc2064059879601622d5c5ab1e0d25e63428ec28a431484737495784aa029a4aac3c307191c6e211871a91ff0dcc1bf84508f17081c14447578eae1e2a3dbc6470ac91e4e29785648f130ccc3c0ce810a891dfe314843c8ef709b42cd8e470dfd0d9e1b38f4880b300e410680588edb175c320475182820a2238dc4210b710ed67a283b5076e37fa385c2a9053e02aa0eec1dd0511049e3858115024d1c2e58d810918e11c160f286ef9cb21b32373c26d0e2a1c12369c6d3021a045c63846d399f6040464d46c7802a02aa02bc039028a015a354c7ab0d5119ce194838c8ca309247184649915222cc33288ae8a7f1d443c4871c892718a42a34449933e267433289a088872e94373440b84e2084a1b4c4ab03350afe12482fd057d0d7e1af81150202045c585435f86be047c0868b0286bf2c7c0848c7481cb0da41b3835f0c5203921dec5ed1cd50af612482bc86cb18943148d1a867717cc20542d98f421db2107c1d501eb035401640e59e4a151a02dc7930b35010e1de83b5075a37a41de83ad01ca0ee4600804300b603d40a28ca1026234046fb811707560da41b382b701c21b343ab86ef1cce07ec0f240f5875a0ee479b8c0081cb016c02183bd07720eb407280f517f1056e090807b015903d60ad83ad028a03d40808117193503d60ad814502620c241d6836906be083c07a85470efe1e243858f1c81eb0d9c31286291bf2326c07a80e10d8e1ea43bc82d90af637d216cc3691cc236b2107c3b7075a37ba0adc3b9075a3cdc5fc413f856e329207ac2b71935039602183bd07720eb41b4836706be33ec5d386290a8e1de43d486c701ca04c40a28c71021a3ca2072c3bd075a))) (q (q (ReplayFast.packedGroup 6 0x2ec06b4405818210127b4c0271ed11c0e1ca870293d70a744f54dad875e3de2006c0271b59002e006800a9e6b0e6479a4799804a1e627fbc2f71789329e1728ff686830ee41a04b4185d6329a4f8c3c3168126b61cd89ac866b0e6419a439f852227c208dc39f02351d2e27d874a8f030e643c083328d0f1a1c5d2425f8546097a55cc5f315712ade2e88ab69f8f14d40f344338866150a202c0bd080a3f1a815c5df098d40a61a68e4a9e27048c78946bd8d7a023a732c39107623994813cef1079d3d4e0898f52a04b0c04109502385621812810c4d50eb9407e3bb8c6306e63f7c78b501d869e396a80dc6d90dd5406604d801a9e7b0ca479e4ef781fa3bda80bc1ef0ab940562e98600994b11b432b40ef81de32927b4cf690665404e2098f249ed70adc29a8f6aa02301ec078500f864e1ea2051c5e101463c6a806c5bf0a0a402e14d85f8a0130a745af4fef85d63fba73bc5251ced401e14f90058bb63a4a801c6890556393a800c44b09393ffe04f80d69ffb027c0944fb78b863eda7fdc44b0c7d3fe618186589fef198c7fac60d0bcd07960fa819c81c7398c71d81e503c20dbc00480e29d333a640654ff382022c723fec4ff0ff93fc6141821a994f18442f341398272329a7f7c61108c6179a303c5d50c0d3fb617b83189fd70a9412e4607854a181a7f4c2a50baa3a4a09dc13b175204d4604413b827604cc6844fe59fca00dc7f4806500ba2d5a7f4c03700722ba40358bf89fcf2d5c02e8bf89fcb00dc01c8ba9163a018467c4fe38bb609727f0c32706522f0a33fc2ab0cfe3bb27efc301005e00c47ce8f3701aa06ac1444fdd80623e740e64fdb8506084a7ecc2ad05113f5e1de802c9fab00bc293802c9f8305cc7284783882a0adc7e080090f053f4e1c285729ef714d47bd4fd1854609627e7c17900353f3629a81730ac60db40f14459872611627e5c0dd02b20b5a7e4c74f08791cae39583ce9f8f3b041f980a88f1b132c1a3436d8de21e321b5c4a109d5002e1b5800b06da3f0415b8fc58d9a3f0e72c81e69f830adc08680e29f7f0a8412c4fbd839205d40cb4fbb80f2034c0554fb9898a130c2dc47b18c5214bc3cb42e984820ba43734701893e137a1b8c533056e0dc438086cb1cb2038c0048f908eff045c2408413073a1dfa3c1ce3b1cc603840f081310f0514c624f84af0a621ec432645978e3e0fb623c854287d3030c204426587da165c1f440d1816e0ffa065c0d104ca032a7dbc2910bf53ed63d385fc9f6706f47d8cea90bf9305e17c8bc48df31be41294be78a0a3aaa4aac32712a91dee24f877a978b0aa418c4bc3817a0cea0a8c15104a50cfe1dc833e96bf17042fd49b3888a176431c49a988da0c1432c49a7934e2edc5e184af1789269e4d384b3096e305a4d3cbe709622f92496c9a7135224b416189309353269c16282c9135126b61cc839116bd269e49789a7059e26b24d5cfb1137226ac16189b29f633ec44d682cb13513ec616382d1134d3ebe05b8ebc84bf028c12f4fad867237627d5c0b900353ea60128fa49f4f09445c14fa5873212bc1aa833298032d1c0338ae297b31ab401f4b4189ce0d2a12fc5e104bd2bc65ec8b4115e2019c5af4bd99802362c0308bd8980301b402f8c0096632cc425b8b7480a300a41dc80509f47017c5ef4fa186a60d446d546f58e321bd27cfc35506a636a2381c52f07621bfa22cc413075e1c0a1a0c0290681114e229837708b13e7605d802e9f37185415f4f75805e00c40d58e48888339742204efb81ee3dd4079479787423bec01f433f80520cfa04ac797012a0b2c21f4f998c5210fa083c415020d013e29f843e809b013c02683669f2f1a9c01f443b866214fc21d4f95874e1dda7c9c39106613e4629981e69f1f105c06f4c6398c6399a0f6c3a703d93e361e58e669f17069427d81c09f13065c0cc85190f213e1e2df85f69f0b15b40d984ec8ebf142475546c5819e123c362875e9f07006c77e81af05113e062a98f7f8a36131a177c2ef0c953df627b864c9ef707fc0f24f7988260e4c3804eaf86b613824f8c5c30bf927b633b83030ade085a4f5c5c1019a3abc2fd49978b3e168c234840904fe195a4cac5db1de50afe07482be932727ac4cb899509ee264a4f5c9ed0a0a13fc4f549ed93e213ec4f643c7883e0f1c1c6469d864a1a727bbc47f079d1be637086f89e8b3d143b24f7585fa09227b9c38708a13dc609087648f0707ec7a5472b8dfe1cda36ec6dd0f051a763c7852f0e5501de03b869c9ca705cc0c04e4d804e12cc7268e5306651e2619187889edf10a40a94f658bbe3d927b6c1d50392061403c82889ed7389c0714f4f804e3d3a06fc5330e6a1b3c37880de9ed3394c0c04f578f1637860a38f0e81bf3d5c06f474d8a6631742a24335804e12dc19a40039bc2000c3a6472b8e4a1caa7b3c1210eed3d960ca8e929ec714cc3814f619e2e0c047334f5f8792052478b4f5d8a66078a7adc12b0eed37861cb8de1066138ce1e28e329eaf00240f14f55874a04943bb4f53872e0f947188de18a7e37827a7ce651ca639323c4c4af0f113d2622183329def01d477b42ff8c2e0bfc32a4f4585fa03da718c0251c613cfe1e481451e2d07b60f680449e7739741b84f379ea600ba79ac4b71dad3cae3c581cb01e9077607a8288839b07340ee474d882a) (ReplayFast.packedGroup 6 0xe4401c81d721962c6485a821304f642e425585331eb243363c08779000a398c7ae50cb8792399c02c81fb1e2e04c47af8f3f19162a3478f85331896432607e8075056e1c1638280dca1730f247338f171bc23d7c01c8b19217241f258cc3c91cce37847af8b18a15f0f247338f171bc23d7c01c907d216a42ba863c1711eb92a3e1ae8a8f218a3dd47c6858ca18b00c415680391f3a0dcc1be8777008a061404c80b98172035a7cec03103923d8478b8f9d029e083c79b4a8f80620ab41e48de11cce035c7ba82db151d430e01790c19faa0d7285fcf6106e6428285ec3c91ebe37840e650bb8426015285cd0b5035e066a85bc027096e1e0285ac0d5013e026c859c77706ea3e0a858c247215f092c0cd507987220c8c83c8e5b004e12dc73f87810e7614bc8098da0a0f334e469e8c7f202614bc83c4d7f875a0ebc6bf509f9cce42ac0d5827503bd366e1e79013152b121c6cd4a8f8072427c2d285b10b6a3bf454a8a8f098e1904257862911dd42b60c78fbea1573d840a78f16a14f429c686420f841e42a60908eff0eed429e0378d94a14b38c470950a3874a42860f98044a13f0f247af8de120fd42760138e38a1370d748395099830e063c00d8375008942260698079015141fe0ea81c905113d660ba8f5903353ea68448b3c9e3f41f41078fa89c6702ec144478f8e461e3a34fc18100720c9c1e2869f1cce3bf4719835b20fe36541e28e67064e00e477e8e3306b63c7c83fd07f03f634d484ace5b0e3e3964847c533193941fe03781fb072241fc80fc4af203d41fe0fd84e51979407e299907f000a1e027b6c7511e2514f629e85729e9b396c25b901e9b9714bc3c0469f8302372c34f8d950d3e0f1473381fb064e41b4839835b1e2e0e44191908f05b63db484a8cd118d633347a69097882a04341b8509587220c8c6c98d8f19163d34849c41520a13db6193906d00723db2847c3c5064e41b4839835b211d42460718778a11f364c625908d8a6612bc0128780a1171ce438c8fa48d3f1a7c78f4fa9a05a053a78fc06f1a191a7e1e28e6703f60c9c836907306b63c5c7b0839100721a7c78f907d039205d4807802d0136066c255806f1f52407e80f871e9f530ccc002907f1a153c7e1e28f3f1cce07ec193906d20e60d6c0378fa90e3e11e472c8f2918f214cc78f507f9e523cc47ae469f878a3c5c193906d20e60d6c01c907f00de1a7c7b6c07b201e083a34fc2db078a3d8478b832720da41cc1ad8391064600e40a780c3017e40b41a5801b036e3db40c384d300823eec07d83e3211612bc34f832ea117345468e8c7908260ebc1b85081890a383a83fc06f1f521c7c23c8f291a153ea66858fa91865372e6e58b3ca0270ebc24283ce9b97404c6e5507d828e4202107c20f0ea1404e193906d20fe1c7c809835b1c65404e83e8fa5000a3ca43bc8e6320263d72844c06f163941fe83f908786b64216193906d1c6541d60ea9074a10700540cb5081841e0a2283fc4791e5241f60378b22a0f705c47c84349878a41920c0c181156617cc2f8834d06920d3c526806f150d407e23c8e449db718942a34a8581fa3b6a0c0c18115620d3c80f8a8500de292a80fc0391e770c9c77e46dd8dba15223bfc6d70305010e02190508de73cec3bf44e180f600e41ba837700363dc40ba875083031384379834d007241ec018901f20e600bc0db81d706fa0f2c6f68def1a9206040b8801b1c6a02e477c507b89c22d5a272c53309c941c6381873689cb41c427244e1869e13846bd806f19d53cd60378cf28303009c25b8f350dba060283cd0490e6d41d612a8196a0e33cc464e4ef782020adc7bd86ef2089389e20b8e271ded1d4e3bf86290ea54146080837089c3138437944e5896e1512270c3c5069a0d1c27284e1204b1d8c8128e6aa02707ec7354f279e6239426e5c06f16491bce1a6907107560f141e483cb20a241dc018901f036e1bca3a6c14f01ce006a379c3230de60d446e88dcd073212bc3a684170826325c0928dca8de70c8c6c08cff1c0637ec702853303fe0e6479386f30612089a793ce0520263c9c0928df4a0a30d54828806f1b0141c6838834d20ea41cc83bcb5d06a22d4283ac34d06aa0d3c5aa90739e2e3f7c7335071869a38ca783c4251e0d41be08a8119186141b601c8efca0d700e419387631cd60e344f0846f069541a665a84b319fd419e08a811f19f540f6097903d025941962f885f30695418e08f811918690f661ec83f2a0c300fc76a833098af40c401a41079c62315c083505f9c623b5408d505d87620eb467a505b9a3211fc69050598966415e0b98f68a0ab30cc7188d06a0a740c47358209040e1d8c1e28327007240b40168efd01aa3cac81985f1069540c60ec81db1cd608241038763078a0c9c10580391dfa40cc1a585f1099640c2828c355069e33c2827c35d0061413665c8d191deb05cc77a4e7b874639ea825c3b1079d3c9e7028c9f0a6a3c9a824c4170dfd411e0cf82311ccd3c9620985351e493d5e1e48f56a08b105c09a80e0a08702fc05d80a680af0f2402b442b885a10aa1c3c377070e1572820c019032d40fe19d847aa07b01ec07c503b86e60e042ae50398bbe3a4a81bc59f0b5a133281ac34b206717cc06182888f6f0eec3db5031807232840e54bd99cb22f62817c3c506b940b6069802c9ef3)) (q (ReplayFast.packedGroup 6 0x37d670c84b31ab937ce2978e608e8b10543a24dd387ca104c7cc4c9f993e38126cdc1731c9935fe19581770035328e25b84af1a9d327e1a88dd29937109407c4c7f8bae133a549c3b1152531f614f8288957739fc84e4ab580da000a559c3c5068e2a6e73581b320492a6615b8f7a952714bc2b14a9183f64252538c4b31ed128ee7a883ce8ee71dcc2854a398be617bc23a478380021a723b5c1ff0a6a1d360b98c028deb0adc497469f8a6642da2cdc3af1eed165e33d821689cb146c0cf44e18bb6114a220cab9069510ce0d581de883b0bd418b440b8732165c19943b58a5e0edc37f43819e4a1c5a1b4c69506350d9e0908040850f10742cd42838a663b6a113c10d0f05083e71883e50226110438e41e38202073615b904483170f9468341818a5e151a083c433065d03d60908f0481bf1dbc3d1404380b61dac3a5400380062acc00181810722010c06f8a9901ea2a6c29782850502084c5228281050e399c02a83c91526053c3a98f55152103d61c88323153214cc7c681fb1cda0f2c1a48a87075a291407a81451eaa2a4c3a98a9081eb29142f78281050e17cc51c814f02020adc82880e308221cdc239847d079d037e0378a528087000c501806f1409000e06f8d8501be06041b4869f0006010c07a852f216e352207ac3991e9a354a021c04300060e6419180f519f234dc68081d70702035c16d81fb00620d6c01c8107076a13841b9837d06fe014c3bb8f7101f638d40b8818b0a5e078c73187790a8e18a46f98ef71935041e68081d700623d7c109827b0a3642e207accf91cce010c68080550176075c01883c90072318c1be80f51dfa0eac07d800307320c8c2c78523020e09c417b83050286035c16d8e35092e05c434b861f031614bc79385468317328c6ff8147882e0dc2083c0bb0512053c06a8f55028d03d6141827d02ea1d3205fc32706b9010e2c680038086000c05f810719f102fe1e58f6100b239b401c82db031642841ba8eff017e102c0e680f4817f09d405f8c7d1f9d062e0c580d31a01041e00180431f1a07ec73683cb020e428c0a3cde918b63d4c6f3410783ae34047ce80bb01ae0a8c8558f55028e1c7c0838c5a828f14cc72c81e302e2146c0cd41079c62379a001cf8d03f6000c80f8cfe80073e340fd80431cda0f2c0838003028e04840f98040828f42ac84f902c80070b6c7c681fb15760f2c7b080591cda0e6401c820f03163c7c05f81b721323eec82183e301f60c2400184af065e1bd411340039bf637d40018c9e820f35fc09883990646407c6fd8f531bea0e947aa8777193e03ec1b38f8e808733e47c683cb1ec2016473683990646041c2728043028e3d3453841479cda051c1e58f6100b20a2485e80f480873abc16d8f3f07963d8402c8e6d20fa28ec55a8415008513960fd8abb20fa0e64272901f1a9d041e7c681fb020e3abc63f4d7fa03e317a63fd01f1bd5041e63f8f3f1cda04c46bf90a318b632640838de69aff39b40a38f3f02623e340fd83cb073200e40eb8d0101ae316c64c82a3004a03f40838de7074a107c6bf84ab056e0ccc071871698ff3e340fd83cb21362aee80f8aba92af03544ab469f81be2d5a1b4cded01bf060434f8fa9214e037c66580df06d231fc6cd4e45a0e20f3a6cdccb71a1e348629790b698ff0da406f83911f1a07ec2728cb698fb16cc2d083f31d263eea205c14f21520a221b4c0df07220c8c63f836920ba102c63e838103f600e469b80d705b613841b9837d0eee38d40b885331a4113867b090ab0426048413d84e10eed34de13f8fda98fb07ec7af8f33042609ec72290b8881741741c883230072318c733805501f60df41e480bb0816035c16d81211c6a05c42998c7d1a433d746018e590dd21cf43c283cf20b6383c22e856498fb07fc6908c7d1a32104c1b8440b817609c406a814f1eaa039c69b801b02e23944687436998fe0e441e58f8d1cda07ec05d840b03ae0da40c590ab01ae3d541518d9b09563d040cd43698816075c7368c7f01763e340fd805907220da406b8e45215d0da60eb8f8d079631fc01c80d505460da27a0c1711a6e3d721b4c1fb07220da41d2841f1afe39162558d9b8a6643347224d7f833600647a043698a6634dc7ae800502e20da43c04d378dd639fc82a440b9f1a07ec1e5835d081641ca63fc02f1a020d7258cc4b7095e32f2547d0271cb5103620b8f6a8817407c52e418b879639b402c820f2155037e861806f07220c8c54780df1afe062c85f840b081a366c39c87370e32396c69c8d371a7a104c381440d9eaa41e2205c0391f1a39b405d814f1632048403d80d52165062e63f818b04fe0a0c05d90ba831735fc63f81d7072200e40c581fb0702035c16d8d9b0e723ba4374840b1ec20dcc1be8777218e38d2205c039216a084c2998f58870309cc205418b881a35fc86283910072318c733805506e60df41bf8381008a3bf42998b1905b6048404f8099014238d46cd814f07c2062c0bb873905fa0c1477485470c3e18742dc85230bc52c6606b82711632053a63fc3cb1cda01647b080bb029e083c58ccf551b22312c7a98d8e81bf01bc8618a8f07923cfc78b8e6702622c6486582db03f614cc1c88323216e34c463f8d37075a105408180dea197428c86550cf896e372a865cc8b1b1e041c6254b198792399c0fd8de11ebe) (ReplayFast.packedGroup 6 0x4bc1fa8258894b03bc2c19071074607ac3ba8007007212941e48de1083e15361ae80d7064e0a8c1c6854b033d129607785830eea0dc4104800717b2115601c835d064e0f143b180bb029e1614212849b08a909660c5893281df03bc1e48f0f028a0dc410381fb000e2f641cd8021007a082c01c858320e21aac0948cf30746107c19883e308a211ac1ae834b064e129427640ef84162f6400383710412160c838902f1e1e07ec355803d00720d7419386ad0466161424d845501de10940a7812904ea0964496445587460e6c1c6854d08a91ab6116837080a70dfc02980f88317062c61946ab873600848318abb007e1ab43558e591cfe4134718897a99e71c7c3908e590d5e00fc08c897b1851325e1548c96801b2f640064c978b0e3fb262fc58320e12b060ed835c86e339ac003837106b92aee82a8c2886e32f642c1800d86e200341b88d0c936b32fc2598d29204233ca006c06b1bd9001e0038231001a001c725907100d639045ec820b1a1632dc0fd839b0042427438f87211cb21abc01f811912f73bd461e400d800e07ec7258e4117b20e6c010820b00722aec0db8229045e003442589b502ba058c4bd803f0d5a3bf47ef8e5914e63bd45604abb84160e6c5ec8e411c96001c0fd802120e2317c1cd802120de00fc3558abb1a913186221909c821f015401a823d0b0a3fda003c10f00d6392c7208bd9000e06dc1cd8d0b20b232da003c00700aa39ac7258bd9041641c401a80bb01ae09cc15482b109e208f42aa89931a15043e7258e4117b2043c0db8d49073641646f5410f800e01547358e4b17b2082c83880350176035c13982a9056213c411e8555132637aa003ce6b1c9639045ec83710736082c686810f18c241c40db806b1c1235446e88e03000e35445388e02801b32d48349056800f001c006410f87360084087803f0d5639fc0358d51213a380a630cc6100d630ea5ecc34d1c820e6c010820b192e13d41aa8d0303f63d346a48cf91bde414c77a8c5b021e2f62681cc9706aa13d47358f4c992f0d34720839b0042082c8148f591cd6414c0fd8c5f00d6342a62fcc5f19fe353c702810f007e38fc77a4931926205b449a46c38b4e1b0a63dc1f7047931c6837803f0d5a39646f78ef51a91308e7128e231e4a3882070c11f022a2eaa004c0dd01c200241b781e6956b042408a8c7a94573dbc07b4a2987ca384a0e7c1d1033e1dd41278f98838f073c0e382888f5328a43d48f4094531ea460547b180c2017461847a98b0616a210dc27304351e5e63880a88d5301843d8421b84e2086a31ec5cf0c79093684480ad049a0a22353ca29145616e22d4c5a906e201846f645a986e230321dac5a907e50dc61b8839b00420ed410586a720fa045401f86ab1cfe0ccc2578dea8d4f01ac0108e6106e2342a1dac371073600841da86a7022a00fc3558e7f066612bc02e8bfe8d4f01ac1dac3710736008401e83b519fe293c52884af06661c7c3908e590d5e00fc07d906f024e419c03d8f131e0e00ec15982fd0d4e07640e580d303a23a02353c03106ba0c9c83d801a876b41e41b8c371073600843d4820b076a41bc01f86ad08f237bc7d485871be10ed603581db1e0a082c82e839b00420c8c55a905f0232343c683803f076a14bc35686a70d5231cc3cb87570e061ce4212861f079e015c23e8d0908aa11741b98f0b0ac92ad61b88c328f531ea45fc87b180ba33e23d4c06b1ca10dc61cd80210f523ddc830820b022a00fc356847906e237bc7d485870f6237e21dac021073600fc3538e3b0d5a39647758c2320890dc668187a920c200841cd8f77022a00fc3558e7f06620f8c0ed8333095642c41b886ad08f21a9c1058587076a3a3c70643b58eea03541cd83230a5e3ea41da8547158a104430f8f191eae0dcc24d845486e31dd406a905307360c8c5558f191eae0eac1b98dcd156a0dc464b50739ce218142e8819aa0c33ddc02e87a917f13dde3d48cf89edb076c78247a980d639441058d0f1a0639440ed820b20a641743ba80d500720e6c01083231b961ec425590b114a6341c78c8f5706fa34241b88c7300f61ea47b64e5180c22ea2681cd0307360084728806b022a00fc3558e7f1eed39461058021196e12dc6e58d0e9a0715f46818e5120c2340e839839b212a396c25b871f08f23b5c6815095996a41ce035857d20e541f667f8f271a0541e601080611cc22eba839c02100c22e7c8678bb0a0e3414c827424b848e092c0cb506180ba01ac5dd44a5894a0e3282dce4f0c0a174c22b5055a0be32e263ec24718f9411615b8f91001203723c0cf8f0f01110e2218ef486e3105c08483709f670a6c7d94fdb896e102a7d4c62503013b5613e84f28907120c1e7411b8736046c76a87989f3b1e440cd4f1b8bbe3c6a7ccc0c7012d3e5e29785429f1f12dc2578d5a9ef704c406e4f779cb635227b4c52f1ed13dc6738819a9ed3189408c87969d1f18947474f599e9a0d3c6ec4f4d9bd60d446e44f4180c237aa793c4af1b951e8615b87a09e3f379c1f28c5a97df2fe41a78bee9e0b0d6c01847b1823e1ec277bc4b70a913bae15b810901c63e5a76dc07508191156010844f08aa0f8c07d9060956b048c2128eea80072ad46c2800300d6332a730c5330f113946010839b1cb61c843578115007d2ad655a800300d233e26ffc2b701c5)))) (q (q (ReplayFast.packedGroup 6 0xe5c84e83811bf901fe01c80350122414c1a3831f041641c44d0824f004e06dc04b82db092e073456b8aaf00fe2b4a127cad5155a3bf4259820989aa23aa0e6c39103b2024416d9053006a0c8c7ab81cd1bbe378c6ee8381213907360ec8f57004e024416d8035126214d40ec8f5707620e4401381b701220b6c01a8323041612147328e211846104c36b87170e6a3e4c36783e3049e072c1048c6301f604840e68cac849f05cc7dd824f02fd125e1c889b51a450d1e01a8ded012e00d45668acf0122076c01680d51eae0d1a1b8c03904123e0a1a3c09105b600d470b83910646343480987371e4a384a04bc09106e2082c0038097166a00d45bc8a911cce0f245b98b611cb639fc39d839920262c9a198c50b20261cbc39d4097800e0d1c5974091892e0cc410580970572024435544978416025c15c80911abd0ae61a68e41006240c40ed82b91a9e0d446a042b9869e0d546a24091812e024415c8d490663139424b42b98122025c15c8331092e173462044979a361c541d284970e2a0dcc3ba8f1701763d841ba81e91a36082c01c814f01ce006c6bf84cb0eea390401a835d1ef20d2c151899d208e168c26342299cce06dc0ec8229008a356c77f8f8f0f161d7426a8a6e8b9b00947938d5a8a9b2c64659902119790cc601a8c6901220ae404b8035041600e42a68d1b0e2a1dd40e8837306ea0e9478b8f610662125e02b812a866302ec07d802507220cc40a780e70036132c1c8832307ea42945148f79092e420438b82b113f227ec4cd84ff1845153601a8d5c8573025c2728c41057214bc27283b1012e15341e480571e2e399c09881fb196e4324641454d87220c8c6ac8cb71ea6389c6ab8f5519050ae62728097006a0ae462244e583b600c4016871506e63c5c7bc82a309150ae60ed8031005a025c01a82b90792378406b82a31aba122e0f484e48573025c01a8e171aba34347a98715074a384a048c00716ae001c57f8007012e00d44d6854d0c8e07ec04882b90792378401283b104162cbc5b487751f4a12bc06b871f1cfe0ac415484790eae1cec7cb8793079e162430f864508fa1a5a15cc02516ce2c745b4908b2025024601281fb012e001c19181db1e0a00b406387b708b60f246f080571e1e035c59781310546283c5098b1d16a62c240488333095608b40cf409180ea03f41d8871f0e2e1c7473f87571c761c0c35d873b0f262a4c06e841b0832023c04883cf09b20ae42e6848b17f91ede2978b67163a404c39e87570f6e264e2c38b6e8c8f001c3568e670792015410581db005a3de45b38b1d0b0e325c13884850cb2126c5b78647061a278a04bc20b012e264c1a680312062076c4e4cc9f069e0d546f249938d3e025c4c7c0350416386a04bc09712f70d3401881db2062043a04bcd21012d24c6711807f1c3d0cc668f8d1708fe0f94209843a812f00d419880970d5a07ec01a8c611c311bbe787876306e60d74022822900611af635682091e6e053c1ae80bb206200b2356ce6b00aa0d7479b40979a4200d404b8331872237b204bc035012e07ec6f681db005a031c01a833100ae31a40138ca91a1a110e07e807504a21af477a4331806a31a4356803506620e94221433187621ddc19881250887110c85243319c2e0c8c29a81731806105c65440978d5a076c01680c7004e00d46318e6700aa03ec1e480bb1ef209c40a7812518d228a4198871d0d76094404b46ad868e082c355c00716d90d1e1a38d210a9b00d40038b6a8a9712cc3ae436d9f223954165840a868f001c5ab8035000e0d3c5a983c51cd607ec1a6834f16a62dac1a3908f09a60db454944f18e2e4272252cef121390d860138f491de900d60f6803506c20dc68298007069a392c0c143618b0600d40f6907103a2001c1b88b2f036e001c0b984a484b30d545b44183a0ee0d3c1aa8b54806b00d41a681830792378477c4183806a0d3410581831cce3c3c1038e4b021e315c1a28347017639e20c1c035069a0f14725810e828709440c1410f9e9a0d547ac40ef9e4a1cdc825407f890e3992029c391072e2d6201ac0350b0607ac720835d01de39aa01ac035072207b40038b56806b07b40038b2f03da001c105854b078a160c0b9825906ba00d4029807f1df1014e104805304920af481b822d207500d60f6800700aa050c0a08035036e29c450d8a1d039500d61ae81ed000e082c087803501ae0ac4139855509e2264c5b4425983da001c12c8b2f1e1e04c473381fb03da001c2a6836106c60e445838b1b15fa2a143778c9c8a9b082c00381ed0a97399c0fd858316d2427438f8e591dea2db2252ca7116d111567e88034881304045914259800e07b41e48b570722082c1d5832304b22bfc5b68b091db62d9a12ccff304b10dc61c88b5684b32c0c0888af683bb27244c784ff13950036084811f1849001e003800c828b40b40ee40ef83a2317c2c1824b0eea0824103820b00720d741a483c50ec602ec14482a3033e27842a9854b0696153483583db0811001e1b8820904b2074462f800707923c3c0a28de103d61dd401e80d71cd204a415482a31259001e12c81d106e2317c3ba80ef000e2f640f58583041200f422a8497025e08cc08a893084b3160c077837103f6001c105835d20a601ac1cd802118e103be00380ef20622b02077c0ef03d6129462f803d20c6) (q (ReplayFast.packedGroup 6 0x1bbc6704707856e31b2381cb190dde348a379c3991cb61bcc38e836f1e451bce0138fda894f167c25346ef8dde32fc2598ce28ddf12bc2588cb0894f16b426741798362129c0bc46d98a0e18660be8d5a885b39a415e807b085a186236ac0810ea91b3e1d287768d7b068c11081c28d5b0a8480245b3835616ca355c6250c4e384a353c6a7138225fc23389c68d4f1a9c4be845f13051a9e2308463138500061a880008b370e5476b4181872a0602261c3930b3505de2618176884f01ec7a2407d884e01f234ec3970f3114c606a8a4e896b12d4298461980761862273c1d71e091166741834682ef05dc2738458813306e404c44c98aa21322323c56f060619521dac3dd042508261da820920fd17367c78df48b6f08c479945b5860208622d9c3012065107611782a7083916ae5a2802915c515362a68b308ac715346de84b11655153625784b3166510ce11884328a170adc071870705ad13b600387a889cb02c41748fb4817b02f41a18f1109de06c400d40438bd2127c02143b58b3a0ed2254c109092f04645bd448b81763c3a22cc53909510f7673383011e1d03061ee80c10105110e2e9860481031b3c378808087570df473343a18a6e0e8c1e3438183be00b21a3c007000509ee075812c81ab09ec06a806f00da280213dc0d5043a09ec13c8037049601bc0338a47149628841c8834f00063bf4741837d147e399c0b98e4d042615d452e40d587020d1c0328a4707020d1c0328a8d00c2280406a8a3f03da2984125833114950e060038a8c86e31b640bf436d9d963e421a3ca8d0b6a16c42d285b7144201ac4ff81ed01aa092c5198a230d4e289c198c34f203a1c7c72c84b7004e0e54299817306d9092e01b8f3a828705cc011814284530b347c8420b87463b0a104c5a50b6e0fca103c9590596252a0ecc399045100067938df300021e3c3bc40538736014a0e6c39308b21ce42cd40ef84a201d415b81d90dd61bb435c86cb1e1a3f2c104407f853606f2003c1cd000d007629783b70ac61e143c386e90e4a391c7ae4007800e00740e8807f04960cc407790531e320d1c5a240ef800e00740e8807f04961dd4720820b01de346c38a81e909ca0dcc1d28e671e1e3d8410380bb05120d741518197033e04ac0bb84cb1f02015c1a585a31339092e12581e9140d0cc603f801d06623c641b9871501dd0cc6198807f003a001c2728b48868f0dcc38a4331866e3c7400ec01d039b001c553403f8a661bca00ec01d0416001c6df401d803a001c01c803f140e3bf477f837d008a041e1168e66807f001c550806b148d007600e810703da0b6c01f80071b5636f429781cd1b710ae6084801e807f0f246f08f5704e23caa00fc01f007d08a61d08395168d007600e80071a7d007600e810703da001c6de401d803a041c19881ed041600e418f82b90d5a0c9c3b19031040e00b47bc80bb05620d1c02b822d045213b426585b318e90d1e818802d0ec602ec3568207078a0c9c10580390d7a0d1c00d80e7045a01021a3c4cb02f239cc1a54331800e36ea15cc35d0d5a3f7c377424f805a09cc7bc422989620772048c84302fa214a00ec01d03da001c0488dbc8413008c08882088123076c00e802d018e001c04883c900ae399c0fd8cdb18a634fc6488023088502460488007049e08a4629424f800e36e2114c3950a5e076c78281cd1eaa36a41d8832519b6389c648420984a2023a0e6c39519b61d4c6db401d800e2d240e68007003a161c0038c531ed237020ecc1731f8d073600385831b7905be20b8105056e05cc29a8fc50f29041e003807f169103be0038b4880ff01fc048c0071b5501fe003806b19b5007600e8afb00462caa00ec01f003a30fa01ac3251c4d001e105800700fe00d40778ad1012103be50f80d59dfe1c52048c07f006a02443ba80d501a6001c105878b06e61c545b64035812201fc720905306ba024403f877503a2390401a8d1b013e122a01ac0071422285403f80910eea03540038f191eae0eac0778b57000e01fc0bd82b9006a26b45b58b1d020e001c5b341078a5e0c8c809873720922c22077c09100fe3c641be877501aa034c01c8f20813305cc04bc39714e101fe4bd807f0416357c4bd869f12f6263c03fc09120a600d4105803900fe026418f8d2101de041c5398096820f16ac53e8a6d1dfa12bc104409781de025c03f80991a42024416d9053020e06dc0ec8f5707320c8c6518d4f1a9635046a684d51e4a1dca083d071012103be04b807f013234841cc809105b6414c19183b120e206dc0ec80ef0792378402b82290002041c3c58a3714fe29bc53d84150d39041e16d8a35147e424c53c40ef81de0ec42978399064605bc25781cd090e0f3c39c8ee90e32041c7b141cd873232cc65d854d08261e0a0b7cd67197a116439c901281df0e646b18cb91a86358425784d5066102660778a7514ee03bc04881db005a0354063902d00fe14bc1cc809705b600e43c58f5707560dcc1be877701f6026471a837102e20154098816f1a9a352c3a98cb482df14bc1cc8cb721020f3c39c873f1dd21ba436a85471f220b1c0b740ef9a4201fe04b809105b600d4191834720e2076403f8a831502359465f8d511eae0e4c24380ef1ad101fe1a3809120a6082c83889a103b200d418f809705b60c8c01c824f00fe2afc6fb8e031eae) (ReplayFast.packedGroup 6 0x3ec076809b1e0e03dc1bb814a81e308e407d804100fa102407d8239008203b40ed81cb0a36161c7fb80f106be160c119834d01462f1417c812708a623fc2ed863b1e9616bc2118477133a1edc3538b0d02022c82093c587178a0be407d8239008203b40ed81cb0a363fdc078835f0afa160c1a6807d01460a8c23e849b1e0a107c0938e93200e168c3aa8bc308f5049e003819902e2049c2768109822a04246364127824e1d940ec867307620f3c39c8ee90dd208a40c0467395e6019459340f1a02203c43398fd08f1f05d40cc477386ea0e0c2284765956a24320a5c2a301ae03ec07682a3048e026c3bb811f02951d4e0d18fb28b5b068c03f829b0b823ec20e5c2a3039616b21bfcaef06fe2c3a0e5c23b046608e403e80ed048e16742dd85d50eca1dcc04f8041039624e43a9414ba02203dc0a580bc8ea708743a947658eca1dce7208fd08ecb177c05185d50bb616842dd823b046608e403e821d01da027c78382db08a61a545e2827d0ea610242be852b1e0a13ca3a9c93b12563ae448c40d188ce0342392c54d1699072e0e58030835332546708be50e4a06a2204c75308122c3a3a9c109022a31e2361cc9502122d32313c6270c4a370a355c6f518f116b67208e9288933aa403f437f856e06a6099890880fb13d4303807c82970dfc3c540bd85ee252a03ec1a909ea03b405182a3047201f42ef825d1de6346c05e877302963fdc80885ad089215441af86ab0fee0a8c2ef825d01360d74193873e8d5740441af87531c291126051807d0bbe3bcc05e8773029616b43c986c31fee06a4151825d01da08cc11c878f1d16253422445ad88a61bdc2d684231f021142224d0110c7e112470e8e15195604343b244498d56112427f89ce8d87177c27a86c28eaf211442d46c389422f1413e8930829701f42ef84f50b0a3a8c03e85df1de602f4051868d08a61a0c18881a91a360a8c12e809b04661e3c07680070d863a2c1af814b18fa17cc51c8756923b247427e85091249247648e84ff12b502f605e807c8eab0dcc1bf84cb88ae12721f0c3e10c3a16e21c5c551098d02f634a8bc505f23fdc15185df04ba026c77981a909ea028c720849d0936107c1ae832707821cfc23d837b07160d0c22b85510ea901f607681a9046608e43c9878f017a13d405182471fca19cc38d809f04ae06646bf8d1b003205d44a689cd09961a547fb807d1c81132e11c89c5135e199427a8611129e248c4a08961053613fc2e085fb12de1e6c2658ee30abe0bba4a7c239129e3fdc02a9011134a260406d804b1739253e189868d08a6047a4a6c5ef05f231f242bc2f50be206cc63e4793854606a405e84750f26272c2ef825d0136215c42c8f0092971b0c0a5493985ee40441af49319c5615e4263479992ba249c28089748f2702f40d48189032a3f944768971203202f407689dd1d6e0b344fe478f83a206a205ec1a903a202f23aac23305f20c443c940bd847202f238dc2a301ad14f62708ba300d62f7a270c05d1da5077658b8b470277019457140bd895606a4339877303ba13d405182a3048e06646bf80190276035c12b8695178a0be47fb807d84661a545e2849d09360d74140871b00fa0f0473d847b0b1202f429e413b835212ac0cc81750ee60774076878f1fee2f1414082f905ea04ec23ac09f1c5d06c60978c9b025104ee25580550ce635fc0cc80a3048e346c07884750362138409d447580320d3427a84cb017a15e423a87550f6e1a9c3cc490d9622040459247b788ea16a4353811519bd1d5623a875d0f3216a46e2875519251e665a584af16e104ee27a81b111fe04ec38d845107461e4e2b9858883630d7c0d84755856e1d523c7c1a90146091c18985f10b3a3bcc3468d1b08a6047c0d847739c8206a2006c00d0ee62bdc0868b008ee7041475d400d82320032321c25d0b46020a0eec4ab0352004411c819883533f9407681a904763f4404f82a31d2616848038fe9207213d40ee84ef064e05e480c41b1927613dc49c41a99fa2027c15190391fd2026c12380ed200e3a4c2ce85a10c8606a40d881dd847207743b984f70a0a26423b9c9d112760b344d84755929a253c332895283bb08e40ee46c3945603c20d8c1b12031190e13e81cb0032190c11981b48c87006419384f50366138c27540ed85460bcc07687551d2510b608b86290de5071e0328b5c81db1e3c75082a305e60af436183150ee610b473480ed201e091c2d381c7178a190c0da82390b0e15fc1b581988f1f0a8c179823306291e1e3ed87f3100e200c2e38eaa8f07043c55347738eaa3bca3b2c62912791d5e3ae8756823f047c5018117142d047e08f811514ad1d5e52d8a1900ba28c2216c75705e610b43b28e68885b0dfc1c1837708591d763ae877312ca119c4b6477388c611844b3475d921e243422f89168eaf0a8c179825d0eab167c15e44e989d230040368fa289d32cdc6b680611795138e0da84e309d2413a3a9c935127a10d4499464382ea190a39fcf0120711cee1ca8e448e6f15bc109470987ca10ea285c3cb00b200bc01883dd09163f62251c18f0d5906a60d4801a86e3128c00d42d782e60adc28582d704420dc4384472f83560862358cf551c4e2e4a1bcc0390796395a09dc3791ee504e609d8c7302722e62028c0510d620782392c2b719291c6615b8c808ddf))) (q (q (ReplayFast.packedGroup 6 0x13540ff801c850f0d3c1c883b1004e0c8c0ff8fc10a6a3f343b583610dd6396437484d9097239fc39e87851f260f3c2b283d50862117430782868e373eac06b4709833e095c3ba44938a66124a37cc3970e111bd67ef8f0e8d9f0bcc347831881a3170406887470bf5180e155860280b717041e9805a8d8b0c0471946bf8ba6408a339c169079a1b12066c16b05ca19a406685e71dc61afa32bc0b3019d0bc623382f101a23fd43a487b48c8717547f540e981d23bba30ec5bf0bf918662e5817d0df207022d7c44507e5168e29a83b70e69092e505824b1551168606a8aa88b3313ec30c45678cbe22ca29ec5570cbe22c2294c0d5156111c627e88ec86ff11c418280c30cae16bc207418d86fe0632115cccf0456333228ac06515c113b62768af90f622df2276c4ed15b2019457e44ed8f6201ac5c244b18c3a3cf2240ce29099d11d66028af500d62eca229c2f504660c7221cc29b0a1217f21bfc37f148a01b452843e78f3a17f21f0c7a30f3a1ccc3a084bf0b320f9a1e8cd3b1f1e34ba1d4c4b11ae90dfe034806b15110d0e3d4853c862701ac5d141cb80ca2b7a0d4c10f1b75060e0c18b4c831b280c502806f1419061e58f8b5900ca2baa0aac375070a1572078c06b01db01b40308ba080fb1a5418e4047854601f4023827d0629026e23182f11fe901563ac848c808f026c27a86070136072c0238ffd0626055403e805509ea0a8c0ef802b0326061c05e80ed0a06200c400801a81db1fec7f2801a817b1fbc3f8801a80ab0f4404d81cb008e3ff40aa80f105ee02f403e80a306d2114c07681a900aa0d0c0c6891b1252241448f84350096057c5d5418d8a0a25cc4a0891112c210d4025818c8687258c4bb894306fe249c21a818d84422f4a076c1cb008e3ff41e880a3013613d4189815501e20a044a680ed05460ea41a1818d10021ff43ec438986fa3f4a1a1c5df048e28bc2508e2b064e0d0c2b3873f07120f821d4c5df00fa026c27a81cb008e3ff40aa83a91d4638ac2bb831a87d71a3418d409b81360f46346807d0635026e076894d01e2011c1e8807d0e36026c0fc831b0b022da4685806b1bd5026e051828103123f9404d43d18396011c7fe815500fa03b41e88369014624cc2298935127a10d437a8c8c87a30fac05181550396011c7fe807d129a02f449985c901e20bdc16e8907087224ec1e8836912690f4649e893f0cbe118c1e844399fd20a8c2ea825d0fba1f7c49582211232061c80c43eb8396011c7fe8155126e03b40e580471ffa1d5c0788281129a063605182a30bbe097481c818d01350f4649e893f12763fd43d785f6808f11d4023437b8536068c0e040478d9e0a8c1bd8995200a011c346863e86f701f418d81cb02aa03c417b82dd129a01f4051865d04ae1c6c042837b0872242c48a85c707a217dc349891287a3171c48b879b0f3a3b8c3a08ff508b60da43ae890f133a10d41e883ea8873072c0788257017a318c17b894d0eee04e434a812888132ea45e8806f17f10ea648e879886f713d415181cb01e2095c0aa82f7017a01f4631860706f640e40ef8f950752250448889230442012c5e843a989ea269c1bf85051236012c482437f9226012c4a1437b8e3603c414080a3006e2534076837b0312026a1bdc1cb0082095e04f812a845308a412b806300ce33fa12bcbff00de2eba0e5c2a31ffe072a115c48108fe3322114ccd117ae01946c441d999fa333c0338bac839703b407882f70546404406b41a992d625a4282892082ab01f41b480fb01e20bdc03e80ed01460c6c38d901102aa0d7c346845283034204683409b84ae026c12390191afe0e0c1c28fe107c1055601b80ed01e20bdc07d871b202201f405e80a305460b6c3bb804106e60dd47a58155200a062480c41558302055408686d31722019c635415582aa05944c58439131906060c0815502ca261c166898c8303333467d8067175504a61b9837708ed03c6151807d062902f6151807d05ea0c5203ec71b0396060418981d906ea0dec1b9812901e20d3403e80ed054640640d48e931a3606241198e67017a08a20d4c129035208e402041a981da04a40c08313054607641b981cb048e16743c580bd0456028c2ed845301e20d3403e81a90b060ea2189c2a30136190a115c6950546072c06b809b01da04a400380bd030203c41a6807d178a127417a82db047208a649782b7045507660ec871b013604a43bb818101e2072c1a6807d01da001c05e81a883b304a40ec807d01e21c6c119823b0b0e0a8c74985a10146401c7f4809b043a2f1413e8fe51f9e1e1c3f081a30fb506a600381a909da08a2115c22b120e012c495422b800e2b6c2768b9484530dfc59141d983b205ec38d809b025203c403e821d01463f94115818d0326006c3ed87f30452170442b8fb3034a1ffa115c1d902f61c6c094818101e2072c03e821d01da028c115802b06260bd448c89330b5a24aa189c78f18fa1bd451e422b9fca05ec04d821d046a08ac0c4801b04531f843ed85ad0fe5076638d825703960a8c12381d90bda181c28f85290c0a145418981750f1e08ac0da41d981e204a438d88031fca40640c4893a8253060404f812b02523f440e3c3a50e290606076871b0136027c8088007017905c60938f41038d052e0038aef09da2f92093cbaf1e822c8a078c71b01e2) (ReplayFast.packedGroup 6 0x1fbc3ec88eb0ffa0c9c11b88390a0e1ffe1ae88bc8ffb160c193832b0af213ac3f787d910a91fbe0f68735969a36c400387348fb315e42c1838506ea07b43ec855d046e041c3f783b70a0220da3ecc1ed0af2155c3ec47f78a020d7445d47ef864e13e427d835d105d1f7627b88be8fb3214c27c8007076d1ede00c8791156e065a26acdc7040a2f921dbc327076e1edc26a8da700c22f723dbcdb300c22fa23b6c76d11e90ede1938b45169e0edc57147b5864e0cac27581830f27216427e885483070dd402283271d9e060a2d5c85910aa13fc41243b78b5614d410284d5076d052e6d88b4d00c2052a3c0c82d0cda20ea3b6c8f30cda22b239ac06117c911ee45188bf0cda230223ac8830cd22232184c38306fa3f8423d42d78ffe0ce43fa413f827e0c2416b43318bb6066a083c37d020d0c261848475000e3664037806d16510c26030806516510b5e09f8b631a0a01a402e8d99000e11d209fc2d7027e382c1938dd506620dd418487151aaa1a7c1a683510062076c703430985ae04fc68283311b32000c0318c04827f0b5c5618ac51a0a0cc41ba837d0eee07b43938d990612018c6028f0f1cce1bd4074834d111e04fc7b38f5500ae31946fc8f531c011c9e0f6831a8df70b2c44746c5888e02841fa43319b6a0b5e3628d9903da1b146cc8375064e1c5437d833105ae34ac34f8cc2866301940038c1d17ee0cc45e446fb99ce01940038bea8dd32124163885c8daf2124368c2c310851b1610e806f19ce1b140378ce707220b5c534832719ee299c53280d506ea0df403387771d062ecc07d8cc31e2e399c0138d9b01d207ec7ef8d270aea149c696828706c2038c15b817d105508462f88281050a17bc10885728d8b000c0338ba885af0c9c67b834f19cd05fe3df87df010e210a071c2b702e60b5c112822302fe038c36b46a1818e00b234bc45b081d1a26161889e8ceb14bc3c04095820a0e5c01280948907175c26342cd8fda223c16688b08313062400d442584ea3b720c3cb59163e061c0378007167d081e10382c305a2254208cc119003d0afe01d84250415083e1d78482822b0e5c1074111857e045408b81111601180e344860283fb35dc0fe8be886e30cac1b845ff852a3a64187455b9fd202aa0f5c4cd03d6131a29dc32307221cd2264c5570d0a18fa1dbc3b70e4d128615686c486f7184c2e786750c750a7e346829f08a50afe8318af9023a2c7a147c6150c810a2643a866d10e509c683a801512ad09a633b821684c3364c0038c0a84a736540038c0c81930a3c2e5817d0a0e094c30c86fb04d61a84064425d8b8217f2117c2990b7e14142fe416b8b7a19ac2fd416185ea08bc18e415982be012c5d340cf81ae09fc18c409f819e277c4fa809f13ee05644af82c5059e276c4ec86150bb61a2c63b415993ea277c067809f13ee112c3458eb2827b156c3b640b18cba3aca04fc2970cda0b4c16882c712be27644ed809f120604f44cc82a1215a063c0528e9313ce167c80482bf0f4a262435080b0827b0a5c09e89ef0bbe065413080a513ce40243d287a70d421a8c0b589d704d22624058c0b102b23a7a09ec297201a1e6c3d386d10d460584139827102d6275c13489891cd20b8c058815901b20c3c09e821d009208420b5c2e1043e0c3c0ac80e91311058680687a70d461e9435087a30dc2141414b816113ae0b8410f86e9061e05ec0ac8e931312167c15f4161852e09a417d8989057a02c40ac859f04b9027e12388c511860a8c04f872b1eca42b40bd818913de26647d5900d0a0a1e8c3708f8b06f627cc4eb82fb0511033e4fa89df052e05844ec84a10f461b8406782a3137a3d944f7816b13ee0b4c163895f13b6027c77990ad0e56167c4cc817b0a0a1ba429d89d682d70a8c7b289ef052e2654251900512be26640bd82c50a0a1e4a067c4c9133227a44ef890302d627d40b089d909421e9c35187a50d4219c414b8225019d09a673780e913ee0b4c4af40cf861e09a406744c982c22764264818f1379097674f825c899305844ec82a113d2277c481816b13ea19c480286971a2112864ef89e90ce20a5c2fd85bd0b7e27dc4f784a113320a840c9900489430a5c2fd85bf13de16f44fb85ff09ea13fc4f984a1099206544de416193ea277c4f48671052e0b3c16882c312be27dc4ed8e6f1f36275c4c481611f6e1e9c39dc6a30f5d0ec61d8873a8f6316fc2fc47af84460b841874235854e08d418b47a9854e08d418a4799853e0c52133c26304ce0c3c758900c8f271ba44ed8e6f13ad1e3e0d281c28f17069428081c08f1317ac136874908011e1e5f78be081ff03fc08c8b1701fa2c1202ac0550bf5137606f84dc8f0b02c417442898be206cc14446fd8a360d722cac2e103460a4c37e44c1804e398225ec4bd0b2a13023b2c35101311d662b08da48eaf1d643ab46c583561b123aec27504e2054a3acc7591372197c4db47598cce198c4e8475793aa26ec33689d28eab0c5479c8eb48c5717641f945678c5618c479e454383de3fa47738567115d10fe38e8e5d0e3e11e408e8629087e0dbc2a1409580ea10541f28e310e2e1c7471d86bb1cba0252237c4b31ca50fa623783e88e8f069c2b0864c8e7f16fc5f3472b813e3f42374c1a3043e06f2307c3550f1115961c9847f08261caa22ecee117410f561ee814e803b)) (q (ReplayFast.packedGroup 6 0x2ea23f4c1ad0fda04fc1c180170db2211440186710cce1fe440485ef0cf2184c29480f31e7a19442ed87e905861f92422c1ad0fda1b640e2813f108a1fe4334837b101121160d687ed0db21a1c3dc84450fe6005c0548e710fca201e0458c528db304fc1c183750652005c40384570cda200c35f8e710ba61b0e05383f68b57071409f863f0c4e201a198c0190bae0cc21a1c3090935048e090812306323fb4179903c835b13bc0d683430635150e2b7858e868713d41be82330476399c0eec031069a0d0c0ee44ef86ea011426ac23906350bf63bb81f485ab11b474d41ad838a04fc6de82d5047206b41558ec90c4a21720d6c2d506ea08e4022823306fa399c0e28ed1035a21642d582fd10be12f6195832709dd0bf60e281ad05aa08e41ba8045104a04fc1c1832b002e197c332885d10a23fec77d87df0d861414241885285ab07142c941ad86560c9c0d687d90476162a14fc83d118223bc36c888a853b06dc0f741fd83fa0a74474865f11cd0a76332866b11f907f647c88fb0cc223920e2c8ff038907be193904e838b0a7442484d5038a07c414e884503fa07bc110886483df098c14e81ef032a22ac0fe829f02f6150425e88ad0ece1b9473888af05363e2a131c32b064e15b44cf41ef83fa06dc00c8ea5038a13540f841c5853a07f414f84d503de071443d41ef8aaa22ac2ab88b103de0df40be8d5b0aea0bf416582d5042a223c3f680e91e1d071614e8557116207bc0fe81b7027e150c166872b005906fe0e28263037d211626a8d6e8ec3146c28c847a8d5b04fc33682c70ae23b9c44e463d8c7a23f433488e68c7b19bc33188e88b5f19bc33888f889c7138c47c867111cd107620e855710b1107633386ad10bd0a7626a8903027d092641a866913da20fa0fec24903fa0a747278e7104de0abc414863d058620aa0fec24903fa27b420e44bb8586222220ec13f0a820a7c20e829d0b5e09242ab832b03fa0c9c2ba899f10b20a5c33388f111ee16fc24f84bb0e620f9a2d7c55104910a7612488ff083a0a7c4168525115e15041958329064e154429385131156228c45685bf093e12ec398879d053a1f0c5e188a70a7b0ce46d4429d853a187218bc5d90b5d09260fe88ff083a0a7c2a0813f06560c9c12481550a4a15d428e85270a2611ec3b68317115e14f445588b107563fe42e2849f0cd6204c22d84bb11521d842348e8d114e0ce405b8400862f04fc20e82490a4a055418b86ad0ae323ec33188f8862f13540fe8249083a15d418b424983fa23fc20e829f0a8204fc1958327105a20f43c088450cde15c441a88390aea148c28c89a91ff220bc41b880b08b611a42e2849f106612ec19c80b70ec23a3420041fd91fe107426a813f06fa09244168827118620f4422866f106a15d44d481fc9187092446141fd9e9607f231ec5ed070a0dd4195801306fa1854317863c8a7b22bc29e88b28d5b19b4333855711f9085e1828216875704fc45888af0cbe19ac45989a91151092647f841d09aa04fc12485750a4a1cd41d581fc85fb0df44328e6703fb07f410281ff1795092609f84d5083a23fc195837d064e1ab4773824905fa3d2c4818865116615d428981fd0ac222b2356c90511fe1ab2483c55700891ab635685570dae211a482c1d70839240e185830d198923fe26a831a82ab14740aa48c38aae209233fc66b1151138e336866f11c9107614f8dba862f0c0c799429f8cfe138c2ab885909c6155c20e84f509aa0cac19383170a0a0a7c42a84ef8ad613aa14fc5510aae04fc42b86670a1213bc41c829f0712164214fc2a700320a7c0ce843289df0cac19384ef04e639f242bc32b064e23dc0d6883e8a130cac19388ad035a20b218bc551027e0cac19388eb09d613bc2b5827304fa23c418b86671155138e19384f50656107433f88570a1213ac2b684ef036e00642714509864e23cc282850911d61bf445e48578cfe107427a813f10ae23cc3b688f51072197c51688f690af0cac193885709d5216e195832711d606b441b485786560c9c0d6856b107620f432f883e8cff13d419583270cfe13bc1398608908b20f4331883e8cff107433f855710a919fe27a841d027e23d433f88f70cc62794456467f883a23d427a84d5108a19fc45648458f220b44443480188d2101a3ffc5ef0fef184c79e4793915e13dc455441d883a13d4193879306ba11c23eec4f905a221f227cc8ef09f223023ecc38506fa28b415384530ae511c63ec847111751f6627c87dc8f2739dc3c947b5916a13e44654793883a13d4193879309f61fda3c9c4f5106e13dc7eb883a883b13d426a813f06ea0df42aa8551083a1ff40228793107a20ec32f883f0b2213a42b78e668f2713d4193835d09fe140445f47578f26212a20ec4d50f6a2adc2a8855509a604fc1c2837d0fb215cc20e87568fb30dd41be856f008a399c27447b589ea13542c847358512219226ac37d0b0615e43ec855509aa1ffc55b823103da399c3da83b70e691ffe3ec85550b0615e43fe87fe8f031e0441e47ff8aaa0c9c19584eb03da16ac39a44d58fb215442aa83270b060cac2bc84eb06fa200443888450ffe399c26a4845827e2adc11d876c8fff0c9c41c87fd11e614243ff47fd865600643fe4801827e0cac00c823104661db43fecf890fdf174426647d9864e160c195857909d6) (ReplayFast.packedGroup 6 0x199c47e40ff81ee03fa084c1c503a6041c00b80fb070603dc07d83750eee042458b810116090f8608380fb035a04fc00b83e1015a17642c984450b5618ec398c5ef0c261ba62948f3c8b5722a43328aa5154e1fdc4594593820e03ec00b80ad0933176419483f287c306b40e2828910f60aee15d863e85933f8445342bb827e06b40838529057622cc33288a9088a22940468c528577184c2f780fb07060dd400b8f3d0bb2114433c80f3059219444474289827e0ca433382890bb20fda144c1c50c7e041c07d813f07060dd42288289061a30b2144c0fb0706005c132867901e619441628879011a224a132c8d3011a22320fbc2cf11110776162889c83a7176c15d4107835a071409f85ab093207dc1328741020e0774144844b0c7617bc30985291e7a0cc40e98902851313d40bd801909c636f422382890f02066c286876d034a0f8433688d10b820c2c7d9428989ea0cac193851d0a261db414487310f3a164c336839f11150a26144866d11a223bc24f85c1097d0a2647688f90b8a244a0eec1070e8207dc0e2832b03ba131c2eb82890b27222416888f88513071409f8741035a077419584c70bae07dc2cf85bb04ca05ec336866710ba23f40c884bd0c8e1e043b68289044a13fc3a941dd84ca041c00c819b033a071411b8592820f071409f8dbd0c4a041a0ccc32b2055041e083813f0e8206b40e285ab093207dc2ad87670f02138c13288f90dd2199c0ca88fd11de240c487850503d23b42083c767027e07dc132801909ea1d0c2ef8199120607a408381dc8ecf071409f87410b5612640fb855b04ca063c42e866d10b11d0e2d582651de634023a0c90904c91a267b885078656242a132c2651fd209940fb84990b56071409f85070cda156c403885c8ab7156c09f450784ca07dc24c85ab038a04fc283855b8896176c756863a8a0f04fc0e283e11b7909960e2813f0a0e156c6de83e10a0e0994255855b0b56126409f81f709c6111c2f1832b065219b4333888b0d1223f22adc13f03ee141c2d58499089609943a0867111121d0c0be85cb0ab621623a1c30d19611d06294813f0c7617bc3098f3d0b7627b444188e510da1d0441a817d0a0a087c3a9474193da21b429485ef0c263cf42dd81c506560c9c28988e3034e0cac193851311c613dc14585fd0f361da47be855f10a208dc2c7463b8c7623a433388e48c7719c433488fa8b9720d4338883a8a8720d4334883e8a0f141c2e785ab0932112c0fb81c5027e150c2d8863a8a87173c2f68f3d06f6185423a82c3112e14f633488a08a0f099425581f7027e2444445828b0b961af44608e77107a0a7c0be85070a1e23d40d2849f097e1d9c372830b037909960fb84990b5606b40e2813f0656005c193854304ca1d0448288ef110a20dc337866311c223c42898525088e1af428b88eb077a232c45d88d70f9a02ac29e47418f021c64477866d11d91c6628e831e8a870cac225854318fe238433888ec8a872414470866906f623c2132c1f7027e0994477866d11da1af42a188ba8d7b0c9c291835c8a8706dc3d64265838a04fc4828dbd04ca0f8631288f884cb04fc0e281f7120a06dc336854310b907de0d681c5027e0cac3a181f7099e129c18f89050bae177c27a88af116221ec32f851d05220e7c459882d0f46191c37086bd10c907de3a18499085e16ac0d6832b064e22ac48888b10896113445488a50b9207dc416851312f222b4457879311fe21ec1cf879d07c21d04128826483ef06b445581ad0b56126448888b1089a22942e4844b11521d0c21788ff10f605f40fb88af0a0a24520fbc743035a244445885ab0932112c45488ff10f605f40e285cf0c76185444786d703ee3d5438c48ff835a071409f85db1fd218ec45786130cca22ca3a1c1ad038a04fc3a188ff1161244e24f84be8e87244c24c842f0b5606b4225844d115222940d688ab02f600643a18917115e3a5c7ce49178b9206b40e2813f0cca22cc30984bd0c7622b42ed84f710f624561f0839e8e8706b445585c902f6071409f84f50e8622bc33288b307c2184c1cf863b0bb621ea3a1c4f5115617240bd801912f2143c0cd88ad0c86127c04284bf0e860992489c4990b5606b40e2813f0656244c22585d70c7622a426386131166199428c88ae922706b44588911838a04fc47fc6251b7912660d681c5093223fc31f88b08933071409f86270931145e1948327100112660e2863f0a2e12622dbc3030ade16da374c13f11f2199c47e81ad065600641948199032e177c74a86a18dd2227a24cc49910b916be2ef84ce893304fc47c866711fa16bc473837d0a8608dc24c83030ade06ac4d48f0f0431126609f88f90cce23f42d788e70512243c461882108da12622a1c13f11f2199c47e85af11ce071435087d3121e150c14488c310420c1405d846d02a5150e1168542921f0df47878e670ade26a2403c72b005a156e11b89028a2f1fa44848fe91212222c48782af0a2e181229ec08b0672314228bc0170ba6234428b87d30ab6201a28bc2af06520c9c3048bc307f6145c46e88c10a7a23d2487c88b038a2414477883d02fa34fa486c5d307e5241619589049213071419589091217174428c84c68d133a543444909803239c473b819a920b174426747e9838a18fa2d5c7e90b5523fe0e28627027d230e0ae88458096))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac2ef84cd032600c207fc329014a111c07f42b1808622bc09f8247006622cc2f7808706560ca419688ab0bbe147479e8e950f02223c21c87a30dc20ac477987c2856304fc28e878105aa010c457829b09ea179427281c1102605ec1d58575094d0a3615d88ab010e0ac435f88a5065a228c2918608819321ec00b87c30192229405584350116319a064c2bb11560ca42e9821f07f23b7c4518085019220b206dc0db0096125c56d40338066010c09f828d0cbe22bc09f865f06360abe11c8858851b010c458831b04722172137c0bf005d09761c2838305020bcc25841bd86521cb2019c25d16160aec01988ef04ba0aac04388c1065a110c4684033857609741558645070a0df419381bd0d7a22ec01983bd08a63f84287886f0ae6235c47585610672376a019c6bd13ca149401941bd84ba2c2c09f866104ba0aac0de826f051a110c464428d84ba0aac3228019064e0a7c738887f051a0ef42298e771fc241cc287838910d220c446388cd0ac205f419c8d46851b39dc019426f91720a7c45a41bd84ba0aac043832d13ca13d42878525117a20bc738887d02fa0a340d2813f0cc2021c19688b904de1b940de821d06d109be3b8874708a6219a12ec6450086021c09f826f053e22940e2c2bb0d7a22ac19688a28087021c09f830700861914331826f088a1af414f82bb1182234419688ee80870c1c09f804311fa071447c825d11de0abc27a84f7097a1db2157c04311fa04fc0e2830711f20a5c12e88ef0b7e0abc1bf87690f3617f2157c04311fa04fc0e284e3060e23e414b825d11de0abc23d851711ba16fc2f289a905fe208444f82e3048202dc17486e71f690ba609f832b064e068416a84f30f021db429381a70b2208c439a42af91f204fc19483270a060abc3cd87a70ed23a341bf89a910420bfc44f82e910022372174c5e5016e0ba409f832b064e0684279876d034e0ce439a840108b63fe21bfc55f0ade15ac39a876d034e1932157c5030c39097609f8307038a010c47e84e311f20a5c157825d00610c1628684bc85ab06940d1876d04c61cd212ec13f06560c9c289876d04ba069c2db873484bb23e409f847b06560c9c289876d0a3a097427e83271fc20dfa12ec8f9027e11ec19583270a261db427e851d0bca1f4c16a88d104ba1e9c182837f9f5a2372182c32708d20dfc74d88210f0a227a16ac51d06560ca42ee8e851d2a155435042af864e1bf20e2c2bb03890a7e19480170d7e174c22182af054a1b0a0e2c04311fa23bc043832b06520a7c29188c1065a23442e98e95038a227a14fc04311fa0b5447a8791053e23041fd888b11de006441e819b0b310a7e3c888ef010e00641a6832d11a2174c76f819b053d0b5628784bc843f148c80a41c5858639c44454043827e19bc02181c50c7a191c30b82c7112d071602182d30d5a021c1f082bb0d7a098c1fb8517060615bc32389a90cb2167c305861708b6408c76f81c503ba0b8c16a8831119a1f1c463821f11250b56196883711d61f3446b8899043f0a4c0d280b3067209043c441c5905e22d445d87c5116e224445e8293034a171c05985eb07a6090416f877a80870b4c3568087038a0c141f0851900861af415d83f68087021c28b82d51352041c2cf860b20461af415d855f043e20bc45a88bb116e22442b585c707a6090402188bc843f15ac2c9832d10de20dc47587cd11ae226410f85e90a02115a2c9c869106223343e387b5118e224c10f85e908af02cc22b4519810e2adc1fd83f7020e167c76f43f7918a23c419688d2860b04fc33783270c7a21b41bf88d51cee04fc31e8835060a0a4c0d1821f09ea143c28c852311c6238445c83391d221c02182c3f711c20aee15d830488af09042ca43f7895620d400c8791097a066c441859911c50f8619485d3055e1b641f94305956e14643fe41c58d5a1af40e242bb8aaa141a157c329088e24320e2c1c500620df47a58087156e0abc22181dd11860a26437832d10d1077640d832d102d07161be8f4b10ce230c40a41ad86560c9c45e8513105d04267878214820f0c1465240ff8bc20fe2043c13f038a041c07d8109057607741f080ff07ee36f404388fd0c4631541fa8264810f04fc07f8087020e07743318288810f041c07d810901fe0f841fb81dd035a071409f88b110f636f43118c55010e02343e186bf114909be31e88b31162198445440ff8fd204242e783e10bda041c07d838306ea005c82d877704de3cf430a80fe87c30774084810701f6005c1f042bb83ba042408380fb002e0aec1f0c0ad0d7e029a15dc1ad07c20aec4588109020e03ec0e2813f07ee189a1f0c109020e03ec0e2838306ea173c30987ff0c7209bc82d42bb87c20aea1fbc38306ea0ca422b85d307ed0f8616981068577041c0ee8289859e222a0eece710213041c14482bb03ba042415d813f0cda0aec08382890b250aee08380fb051206b416681ad115e042608483e08513041c07d81ad038a04fc00b85ab0c760aec222861503a626cc056828903ed0aee09f81ad0b5618ec08380fb038a005c45788b30cbe22c430a81d3136621ec05682ba8c7718ec32445ab835a04fc19583291d2a16ac3a084e3115e19fc4584741820e03ec0e2838306ea1764228863e8b57041c07d85710ca1164e162889e8ae30e0c00b80f705aa03ca222c5710cda) (q (ReplayFast.packedGroup 6 0x75c021857b0b02197428e85250a4e13d40db807f059206b446088bf117617a40f58297093e17e43cd87a70d460b4c0b6815d02c6059c45c88150fe21f1434086c505ae080404f88b500ca22dc30683d3144a1a9216bcd6d096e362a169c29705da1ebc16e872f10cd0b2603f83271af6024c0c181d7008615ec2c0865d0a4a13d419583270a2601fc13582c911ea23cc0f582970bf21e9c35182d3042a21c2169c8f3052e23d4021865d00961ebc40e82d305a2059c10082d7110e1cac3e742c980fe09ac19c80430cba147429284f505920b84173804b0402207c17482ed852e0c3c388879f0bf216f42df88ee85d305740b38fe10f750b9e170865d11b6237446b85bd052e17e43cd87a70ed21a8c3a3830f11be05b434088d48593010c2bd807f0296237443581ab04320bec1638894854b3ac418741838086160428e852706560c9c289807f115622b44518183054a0ce40a588a6854b0c9c6b584b71b0509ae5e5834f179d0806194832718dd060e29388a306560c9c28988ad00861604294807f06520df40c180031e1e0f74100833918de229a100c327153a3f720c1c51d11560cac1938513115a127c29388a30a4a22bc021857b0cba13d403f814b114e0ce47c3879b0ed23a3426d84df04020684135886508023b1410c83011166119c409414b9fc23f52049c1d700861604293832b064e144c294807f0296024c45688a303063f54152833905910a965dc80671a81052e1be80031e1e0f745358fdc8127052c0eb80430af6160432e85250a4e01fc04988bf0306088c150c21510e5060e1938d331a620d3c69740938a4a07ac27a82970bf21e9c35187a30e660b4428e852706560c9c28980af042a2184438886f10ce0a8424f84bf065a024c434414b83ae010c2bd85810cba147429284f506560c9c289807f11ea23e4477849f052e16fc2fc87a30f4e1ccc35184bf000602bc10a8874815f088c3d78d3300ca2ed203fc07f0476010c2c3807f03a201fc11d80430b0a15fc1ba8237008a08c41be8e67015e356c38c8183069a052c2d4802716ee1c946e58b7483070dd40228327054a043c0c142a59176052c2d4854c8087010c03e88b0848301f401988fc815f0dd403f8237008a08c41be8e6704760cac1938513036e02fc0178757070a0dd4057855d0466010c146423390a60c9c2b189a700c208cc0878fa11b4d08ce2bf81ad0b520eda0b8cdc703a23e3a093c171024e2ffc0358aee83d70cac2dd85c50b7a133c47641b590220b2c40741a39d5623ea0cccb1d016f0194574407f83de01fc2c3807c815f0cac3f7407f86560c9c41e80af11de06640d1807f1ab613ec47a84eb0afe02da03fc1a3015e23bc03f88f9107a05f4303888a834701fc47c852300610666057807f11f200640cd82a50baa06642c38604833301fc47c8019015e181c0cd40af80fe23e419585d1015e06640f584c70b0a1eda0ccc0af00fe23e428f8e3c815f01fc47c85d10656133428f803080ff20f4174807f015e21d40d1865d043a0cac193857f0b0a161c1b584c7063e23d42dd817b09fe112480540af80fe0ba400c8585045a161c0cc8197063d01fe02188b10466010c458803311fa0be42f782e9107a0a6c2f2821d0656006443a80b703460bfc32a889f0b3e0904173848104720c140bd9041036a23d463e84ff015e390c03f42e9907a087447782e910ea068c39f42e9907a0ba40d2826311e90ba6477883d0a0a0ba432e900d0f461b8414d821d03850ba60218233116103fe08e80fe85c70c0c39b425d85f2097216ac681121d0b361aa84c085630e7424942ab864a168a14fc3a7202d026e330809a84db170421c423f8d1e3fea113c5cf0c05087e1ed83e881fb0be42cb407d8c3e01f2077c0fd01dd07f61dd840c838b38ec11341618a5e12d209cc397087503fe1ce8dd2816f01f402188b1047615f40f7407d827e01f40b080b70cd6214205bc13f01fe01f405b81fd02720aa41578ee482c3135405b407d816e04e4154849b02c208e4772807d05ee0c220b0c0b7027200cc60b885e827304e419390c0827302dc019838306520df400b832700620a9c11d8a2d02c2109418e82f705e6208c7a580f9207e04e20c9c233063503fe05b82ab00660c6417c82f31ce2223416588a08123024441240c98346069443840b78066010c043832b065222cc07f887b016e0aec45580c9065a22942e98e950df5032602180b7032622a414687c301fe0e0c1ba88a3043e113c0b480c8832702dc0218107853e22940e28086816f04fc02188af0cd622a424d8043027e22bc33588a901fe21ec148823f006622cc22d846908da229c40986fb016e010c45785e5027e00cc459832b0652185c74a82ff0c8e157c2b587350eda0bb40d386b704da1dbc3a48f7d07fe22ac2ee88a481ff00cc02188b3027e0cac1948e71115e16f433588a901fe041c74a82cc820f010c73888af0b7a04fc33588a901fe0e0c1ba85e1099503fe021813f006622cc19380ff114a064c23d8517114e0ac42cf85df020e22ac40980b706ba010c457813f006622cc27a85270f020a6c2fe8ebd0f36116c3b4837f0ca50ac6457847b0a2e229c2f282470bde0cac1948f3d1d2a182c4478241017e13d43b085270a2222ac3c0876d093e0a6c02d83e68327010c07f88a5010e0cac1a6832d0562) (ReplayFast.packedGroup 6 0x2a8c6908aca81d307ac2de80430cba00cc018834d00fe0c8441c8833105a20fc11182970c1a0b9441385f90f363b8c653864b042a11941a38dbd076209f2057c1eb0086197401980af105a20fc17282ed02c605743ed880b058e03a441540af83d616f4021865d00fe0a6c80587a30dc2070c0d080ae83d7010c32e803300620c9c41e82190d221a5447c88b106ba1bf414d822509ea14440f781ea8433239c10c88b102da00cc41e822500fe332a10cc033005a01fc154831511ce010c34188fd04ba00cc41e807f07060df417a83dd05ee21d423b88210442012c5ea4043806600b403f804305520862142c45b08be024c419427d8bd20c9c6d38a9f09b20ff4352425f90da1a54432409b8cba01fc1ba8263115a2154341869311ee23cc2de900b0f363b8c04d881d04be2d0444d80e905f9097e22d845f0126236212ec45b08c6117c410809311b906560ca83a91b79065625984b71b45060e0ca8182848322940b187f284333bb412040c991ca1d4c43640af815e0322100c00317b507be3d188f50dc21e3a0efc003166d06d60108e88835b21cc45788c3103d06ae01981ee83231744018802d0a3e1342057c37d015d060e19585ae82970d747ba405f80c6017c58d407d967601746644033829601f4460832b064e144c47a803303060ce446e8fe1005d060e46083271bb213e427e852111f10566454886d118620620a8c38306520df419384070676030c23b4109852205447db409386520c9c061840e80fb00cc193835d00660cac1938513036e01fc1ba807d04ee0a142f681df0126059c0c880450319024e54b8abd00de297a03ec033012601f403f8109030605620d4c6f51ccd060e19381a882b314a419583270a2606dc0d688a3030600bc2508158830719141c2837d0ae6219c111875882b31914194837d1e1e0c2440a899d116e119c6fd8d9f00ce3052084c5290066024c0db807f06fa05640d681830abe1584433802f094204220c1c02f012601f403f832b064e144c0198159114619141c2837d055a060c0d58e670ae62f6c6c6806519a906ae156843305a221f40c7884a830706dc0d682231096219c2198191031e1f720accfa1064e043c1938f9f1b4d01f60a5807f005e01f40aac2f51e7101f60a5807f0066024c32282a7005e0cac1938513036e0e141be8e670ae616340c18e491d0613a4087807d0d26183432e8529035a22fc43381a70ac205543d982d91efa22ec0ac84c504b9060e153827d02b1059e238885b117a140c479415980fe0c520aac56105dd024e03e8033036e0c9c04986930d2a1a0c47d88e910ae0d740d588c48127055403e803306560c9c28981b700fe05640b3867d0d023b1404f802b0126142445788a309fa08a2049c16d11c6239404988b882cf06dc459885702da059c11488e90faa1a4447d84fd005623120acc15500660c9c0db815910ae0d7403f8327118a00bc7f0810f11be0ce46b58bdd00ce369a0acc033064e0d74762807d0d0219f4019832b064e144c03f802f00fa19740ac818311e622b443888e3052e1ebc758816a8307060c45788a9035713f41e68dea83070c9c04988e510e60f34111810f1ad9024e19384fd1b02088c4368fe1012621aa0acc07d0cba228c43388bf04460b8414b85bd061e1c443cf85fa82ab00cc294807f06fa399c0d5814b05c60df47878e67064e231401787830941052e01980be813f027c0b381691151027e3e1816d0f95024e27e83cd0672373a019c09300660a9c03f82f3062900ce04f852701260a9c28e852509ea0cac19385130a5200cc32e86950d06052c0aa88f511f223bc44f88e71f0e1e6c3b48ee30e8e2d047f7887508be20842d988dc82ab00cc04986950b02027c29382a700fe0df418a82f705ea0f740f9818f036a0564165887d10c2055444141599122225c4318155879a05620a5c8c511d20f343d4837d05ee0bd41ee882302b221da019c09300fa00cc51688fc813f024c03f8155013e3b3428e852706560c9c289814b0b1e1a543418375008a13a45788e3d1096214c42a885f1082214425b8561079a354a0a5c09306560c9c289857b0fb1027e1be8e6707ba3ccc2bd8003010d024e28e852509ea01fc1be80430cba16042bd81d70126214c42c88490b7e0a5c2fc87a70d46027c0d580af876a085204fc375008a0df4733884109d22bc425b80ae8127010c2bd807f06fa024c73383dd1e65024e04f80930306075c021857b0cba149403f8329064e088c0a5828b052e0a5444488f910e61f4412f81ab1d8a086416b8309119e23ec13f881f081e0bc446d41eb91f21ec4477414b813e024c0c18223008615ec292807f0542027c04981830446010c2bd865d0a3a13d403f81eb11de21d42df81ab1d8a086417d82d70bf223f416e889f10421e6c0a586111dc6237423385e683d701fc0eb80930306027c11182c9008615ec2c0865d0a3a149427a832b064e144c0f585f90f461ca4169820105ae21c4437886b067213d4193835706b212dc79a42d7835616d2169c4f5008619740eb85250b0207ac2fc87a50eb61e6c771807f0126060c04f8223059215ec16982d71d8a1a04406886d02ba0f34247845b058e196c43142d7842a21da169c09f0126060c11180430af601fc6538215101a119c0a5886a8593010c2bd8527042a219a04fc0930306))) (q (q (ReplayFast.packedGroup 6 0xcc09785cf0116216404ac63103e9022e04280330c6219742eb85bb021205ec0fc8853096e3432044c0470066005c0b2809f0112197404a85bb0bb2175c2e785db1d8218c408887b90fe61fec40187e5011630b461d84b702110256057804702ca027c29880330ffe022432e838306560ca400b80a90fda1ee440480e90ace16e4147860b01ee31cc0a8829510120e0c1be84730fea02cc22f80cd19be19cc04a8d1281d30e0c1be85f31e12296c22f87f4815302240238165013e14c4019818d06560ca405440af8112011c0b2809f0a6200cc19583290ff2047c054c0e90b7102260238165013e14c4019838306560ca400b813f0326022445487f9015206842dc861512f203dc41a8c73044a042a054c7f9002e3b040884089827e011c0b2809f0066005c04480af015206f42e785db036218ea0dec6690a6200cc0d087ff0c8620244698265037902260238165013e00cc24c87c30fda005c05488a5086e022461a41bd886e30d20d8c017015a19c44f688cf100622244398437011a088c62641ab8b7e13dc2fc4195808e00cc09f8195174a00ca0d0c04700660656398863a832717b42f7863a82cb059400b803307063bea0b5c8a708be22ca02dc05b107d05960b2802b008e0d7c3f687f90fb608940b68cca82cb011c00c837d002e0d7c3f687f9017a06340b683cd0a623324111805f0fc21bd45d440919e3e36aa023c091002e0e0c0c982f301ee0be417b837d04fe011c1ba877700660ca4193831b0d1e05ac23b840f108e1f7c353885102ca1c4a0c9c0470ea903a61c180170c2a18b407b835e808f00cc34680330a52011c2ec87ff0472217c0748033027e199480182ae81d308e40748850832300cc091c329062d03a60198329062e011e11c8047109902be24c8032812300cc1948017015e14a4048844b047e03a439381951cbe2f1431580aa812302bc29480910066011c464844d019e18fc3938195034102be0488033008e0ca434780af1191024601983eb032600cc0918529012206540c881a19d6a0c620cac38507060dd4195801306fa0a0417982f70c5e40f2048c0910066011c0d0819506220be431f844d11a506860c88eb4832b0244019804706520c6433d80af11a502460198329015e00cc0238193012204fa0c9c68d006506460198047019e064434688d308fa0e0c1be80171fee2f1423b881705e6057c23180f90e26224a0c8c67b182d033e05080ce82d70a0413c856703e9048e019868d09dd033e2ec807e815f176422683f28123199480188ce80ff0ca422683f8808f01fc0db80910066011c4ca802c808f00cc0488eb707c6005c05480d3008d024605783e300660dd400b80910eee1dcc05681110d1a3acc3ef409180661a340488017019e0aa47fb831909de0bcc0d840cf80fe06dc016409180661a34277801707c602ac154803300fe0e141c183750656004c1be80871fee0c64091831b1e1e0a0413c812d0c5e08e4048807f036e00640cb8031069a16a459740af87c600cc1c180170d1e02bc225823f01d21c9c096870b024502be1f18033002e033c75b80af015209fc02340cf80fe06dc1f18017015a00b4019868f0552033a048c1b70032065c19580910bae03f62a884ce81d300cc347844b047e1c9c09740af8d1e397a03fc07f015e08ec32e831a815f00cc1958329015e20fc2f7861301fa14a42b580e90b7220e43b485d70b9e176c3cd8837107620a427b839e81d3157c30985ef06560ca429489ed0ad616e441388390bae173c0d388371efa20ea057c07f0cba00cc05788350c8a00cc00b80e9005a0aa480086cf06860bdc05d894a81d30df40c98e66815f1974043866510760aec11388370a460cb4417407f80661a3409f405b850a118c405404391c2239444185bf021100ce02d80330062010c057807f0356148c28d88ed01d206440b58155068e35240338bbc832335bc6ca84b71a6903a60748033006206ac291805b0a3623b424f81eb0b8a00b47f088db1076010c27a85e9015e01fc00c832902f6066c3968191119e2a2c6ca81bf07a61b7c31086a4832301fc110822510e622bc17a879881d3016c0198031008603a4057807f003220e447986930322148c45688eb0c0e08940ca819b07a103a6193851106b9016e02d807f006600c402180af1ade36141a3809b97a20194665405b80b607ac2de80330062010c057802d0cba0e0c1ba80190652026c41a80bf09ea144428d85f7107220dc3d1849f0e6605ac1a3815501d2066c3968831089e10d460380671bcd05ae6d5816180de336a0aac347096e30340338dec81d3352425f8067068e2ef2057c3270b020d7204dc225008600cc016807f015e088404d815504bd026e021865d03d616f40d584f520161e8c3708033006214442c0802d015e0a6c03f8221013606940e0815502f607cc420409b83d6010c04d8870815f0a6c02d85e5006600b40f5804300620c9c454822110ca05ac13187a3115a1b840d284ff03820d740d28fe1114e22a41a6838306ea0ca42c0851b115605f443d872d089e229421a83d31c2636dc5638161216d016e0f585bd0bca00cc0168fe100861974018834d064e11f434a86810dfa0d7427a85810af6144405780e90536402c3cd87a30f3a1da437082251166229c45588ad0c1a127c3a58f8b02fa21ec0de88a500b6) (ReplayFast.packedGroup 6 0x91c3ff828f01fa060c4ca8047013e128c03f8093052a02bc0848893119620c411780ca81271f043de822505260c3c3878ee31fde2d043dd845b08be024c3e440af80660dd402180450eee02ac2ed80df0162033c320860b048e1ffc14780fd132a011c04f84a3052a04245af80cd044a032c2ff80af1139033601980ab06ea010c02284a3099220ea065c29506520c9c112830f0bfe1c4438780850d823b8c7f186430cae2d0413a869711b502c606f80330156091c2ed87ff06ea010c3bb8995008e027c02284a300fe22a405887c3114a20b4459888f053203343d9879f0d822d7c06588af015f021432140ab808e02ac01980af1166033c33b863e815f0dd402180450066155c02380ab0162223c43d88a9006618fc32e80cd0f661e7c07480af006503a67db88ae819b184417586451fde179c06688128163011c454803306ea010c3bb837d1f3639bc787881310ca057c42240ab80660dd402180450eee02ac441828b01be132447285c30bf61e9c35182c3112e3e6c737881910da05743d740ab80660dd40218045016200cc09f8677015502be1ba804309920112055c0ab1faa09bc055c0cf015e02aa067c03306ea241c02140af80660dd402180450eee132405784bb0c2a03f42d885a702da0a5c08f879b0f4e3b8c35187af061e089407440af80660dd402180450992185407e860b0652227443c88a11f6e1e6c77185e708b6117c4ce8894815700cc1ba8043008a1ddc023837d0c8204f42e780ab11120b0c44e8f9b1cde3c3c0d640ab806616ec2d2859d06ea010c3bb80cf02da0a5c2fd879b0f4e3b8c35187af015603f4187822501f202bc44940f98b4a1674074c2c3105222344308fef0942203a057c38306fa218c4158899114200ac2508891102211dc1e6832d08c636ba055c29702da00cc1ba80430eee033c2fd87a70d461ebc19583271f3639bc074880d0a2638b411288268087010c01980ab015e173c08580f9027d042e0db80470066197431d89ed1d6608f2057c0ab0a52010c01987ff01f202bc023813f0c0218ea07cc587053902ae2948043008e00cc19380ab0ffe03244168543027e161c82740c98a5200cc3ff804706560c9c11b823112f2144c31d8389027e16142c384c710a62164420885510be13dc2b081711c4902ae0218047015620b411b8848815f160c31f40ab8066176c2e785bb0192010c0b680ab111220a433882970bf608c43d3873b10c102ae05780f90066176c2ec8017015604ba07cc0330bb2005c2ed80af0156010c1be810b046e08c4733817f09d902be064816d0066173c02180f9021608dc0a880af027d054600c8043046e08c41be8e670066175c2ed819d0bb2005c05683830b0a161c0158efb04663a1c00686aa82170b3c3ed40f9851603240b680330b9e010c10e80f91f36042c41d85cb10163edc7588e2c821700cc2e785d90b76011c1958327046e08c42898ee70c7603a442c40f980860b0c4158237108d03260238033115203e4064809f02c61fe47cd8995112e220c02382c31151032602180330216220c04585bb0bae173c4708151106a05f40644151846e2142064c8e5043a1414064822d10a1022e02388a90a5200cc19583290ffe23a417281510b721854045410b8a52010c02380330bb61ffc08585850b0604fc3c8863a821700cc2ed80471152010c31f85290ffe23a4172821d06560c9c32e857f0b0e1a1426384eb11ca238408588e282a322a410e832b0be217b40c988e311ca04fc14b85850b0e0c3c263871111c21e7c0d540f9808e00cc1be8f0f01f239bc0ac40f9802e0e0c07c835f207a1fe208fc0cf1f6e17ec2e0887e82170a5c15281aa81fb0b9416f88a0814b0cac07e407f814a01fa084c2e50f361e9c77186a30bce016e187822500b503a61be8329070611dc4ce82970bf61e6c3d38ee30d46042407487af10ed03a614b82e508be03a432788cd0ac221a2084c7af10d503a622f80d10c9e20742b0880c81bf011c019865d01123acc42480b390a202be3388858811300cc4bc80888153011c42440898066173c32e81950059010e02380330086022432e85290ffe18ec0548ba5013d02a6019865d008e14a43ff863b12f202a46658223044a092441340a9806625e4023828d0059022609f808900661a1475388588113022402180af027e02a429880330ffe037c195832901d202cc4238615031a16e2059c85f05ca04bc042829700660e0c1598611207a1b444ca80a50f7e21344f58b5f01661e6c4278ee30126116c2f340e99d4e00ca06fc033008e3a9c42440cd88b6024c0b540af8bea0682054c0330112011c04f80cf132a1974054816d114a21ec0af85c110263e6c447812f010a04240bd81f10dad02a60198047013e2654454888302ba025640c8f9b01170b0c44b40438112011c01985bb0bae173c2ed808b0152025432e8631025e0214057816d008605ec0fc8850815f21ec084817b03f22122054c047115e05b44724095827e022c04a84891b1e01a45b24095808e0c34454408b8066173c04580a9008e04fc31d80af115227b404a886c815f04fc01985db0bae011c1be8671115621ec4f68e6710ca2ea40258813042e157c2b588ad09ee069c1cf80df1ef902a6023813f0c7600cc45789ed10e602561118cca8117022404580330bb60254421408b99b6)) (q (ReplayFast.packedGroup 6 0x11c02a801707ee199c04588ce802f010c023802b06ea00cc009807f08961ddc2948019002e19e44f682d50ffe15c42ed8651015a022440a8867017a036c448408980260b5401989ed0cf2010c0158087011a0156021804700aa00ca03fc043008e00ac043803300fe233c04580558bae029471e805480ff010c023805b0056021c09f866700fe0fdc04488d280ff016c14b8043008e14a401580130066184c33c89ed05aa1ffc4cb8ec700fe13d424a845b012a010c0158087011b0c9c0ee808d00962fba046c04300560a24043407f811a06dc03f8043008e00ac01986131d8e14a43ff8013132e19e40b384950086016c14b845b0126025645a88b71f5e2052049c02b010e0c9c087408d8086011c018407f80660cac193856b1daa09a2023c013005600cc193835d2002144429384f500b604fc023808d0126176c03f85c9012a199c40182c5113a10740e94095907e23dc11281a50345024e009802b00660c9c1ae90010a22149c37e805b027e0c2c04f866711e220fc47b81a50e7d0236049808d0129027e0fb8802812b00cc29487ff0bb6004c33c802b2002016c3eb82cf101d024e01985290ffe176c4f680130056400402d8861059e1f82046c05b00260b544614047802600ac019832706ba4004288852709ea016c294813f008e005c4678831119a1fcc12082970cce08940d288d3038619e44f682d50ffe15c4371881710d2176c35a804b015a12a403840898a5200cc2eb87ff00560aec044408b917e0cb44764089918a00cc2eb80550a1a147429487ff00b623ec41f88f70b8208940d2875e80ff016c015813f00660cac03f866711da15447bf407f8a5200cc3ff807f0a3623c203fc52900661ffc02a88f080b7004c023803300fe1764452802b010e175c455832d1146041c45785db10f60a4402d832706ba149c288882d115a40040d287ed011a186203fc01300fe011c0158107115e022c28d88ab0b7e14444568527105a069414d805b010e00cc2fe873f0f4602a4370855702aa070203fc08b008e00ac00980870066228c03f882d0a3a022203fc0470116228c04988ad0056004c08388af006606dc14d852b014a05ec3c586e50f4e09b403f4093808e00ac009808700661434044c0891155022e05f804700aa22ac0158087002600cc4518089865a01fe09188a480b7011c0158013020e00cc19584f500b6175c1c5405b89ea22bc3c988ab0a0a142202ac03306560e2a021c191002500ae019868b0027011c0158013027e00cc021862d0c6622a41c1832b06520df429486770b7217cc784816b1591004e0098047005600cc32e80870a52022431d88af0c261ffc4f686f70bb2176c43288ab114a21ec19688a300aa016c416850502fa16b202dc02b008e197404380330a52022431d87ff0bb2229419586130dee22ac19688a30bb621ec45789ed10ca004c19385130a4e22b43c981a7073e1e6c3b48f7d0abe162202ac8ab115e0cac193821d044220b42898527115a162c3c9849f034e157c26e839e8027010c0238033070a0dd4195801306fa18d409f81930a5218ba015c043008e00cc1c2838306ea0cac194801306fa00ac32e81930a5218bc02a877708a217643ff85b90c761854738892d00fe07d202ac01306560e1402180470056064c1be8375006614a43178055024a0c346398e87056e225c334867111420dec44e405580260cac1c28043008e00ac0c9837d06ea00cc294862f0cba006402a805b0116156c31d86130dee0792045c033003225e4283819b132a3f543c8405b80aa004c19583850086011c015819306fa0dd401985290c5e197419481f900b602cc36b85cf0b721854423405580260cac1c28043008e00ac0c9837d06ea00cc294862f0cba015402d807f0c76022c11b88590dae3b9c3388896811700cc4f6804718f501fe009832b070a010c023802b03260df41ba8033061a14a431783290b9e0dec2dc84750c2a0b0c29e808a80b73fa42ad405580260cac1c28043008e00ac0c9837d06ea00cc294862f0cba006402a83310ffe1a2431d405580260cac1c28043008e00ac0c9837d06ea00cc294862f0cba006411b89790192156c2eb819c8057010c019832b065204fc319862d00fe14a43ff85b90056113402d838306fa3c242f685f3085e024c02a82cf012a2b2202ac8030fca20243fa82970b86117c02a4095911a117c440409391060b3c3fc405b82c605b43fc402b80861dcc09f807f006617cc2f685ef0056220c46488e911aa239414580d1012900ae09f85ef0be6024c03f8043085e00cc0b6809f052e047c3d287a70eb61a8c2468491079a02ac46f88b705ca00ac02d40ab82da117c23088c5104600ac7cd883f01fa0894187409f87060df478485ef0bda17cc47d88db08be296a049c09f008e024a04fc033008618b431986e880ff00cc021862d0c66011c1958329048e16e413b8fe300fe024e04f8a5280ff0e0c1ba89951d7d010e023803306ea010c3bb80450156091c2ed899500fe128c3ff809f01be02c4067828f01fa024c3ea88d3107e0a54112830f0bfe1c44042879f0c862d7c47d4093816202ac12380330bb61ffc1ba8043008a1ddc06f80cf051e03f40c18995008e027c25180930f9620d444b88e1044a032c133873e812700cc1ba8043008a1ddc05585db01be02c406786410c16) (ReplayFast.packedGroup 6 0xee406c802700520c9402a8e3b0e3e39640b9810114e21a640dd83d7016a01dc10182b5026e014208cd06702c50446276811102322eec5fd8ae717be12cc08d411980fa014c1a88119030e058c6a541199c621c7c39086db0d5e046402e8b2d0966050a08cccb502322c6a0aec05f02b905ee5dd805d196905c62ba8337075a0014037806502da08a45e98bb504d62f2c1c98487204e42720b6c1ed066e00140b5c06b016d04e61f280250271059e1c88d9a82cb1c7c36d814280970c9400740099bfe012c004416389660e6c0da415f9a6631240078c88815b2eec5c2802317762f3c5cb80ad1709057622e8b5b02b301bc002400f8046003a0aacd3300c632d2071c06301c631ca0a9cc4900c630c203ec4e1168d017e02f807c81d70e9c07580c882a300ec03d801a81d70f2c78b877701d604aa0a7c3f107dd052e0038af2827f001c603413d800e303a099c007178104960038bbe8247307c34f8c20820b3e3473681fb02621c12007c075056e05cc082800f06de3f0a08fc4870009043e1d38f5a8217001c6094109800e2dfa082c10500ea05cc15b869b0d921e52080c133056e04040044107977e1a7c5f140fd8d3e2f1a040c10d010103e66478121189d03d60038bbc819700dc7af83c905b6399c1098f3304e606bc065802c81e73c5c7338f611a6e053a074c2730161037e5db80071a5d036e3148f1481b317a42f5833c81a33dd47c640cf86aa38e2009c013031103360098ca08197004c38d40c980260de205fc013074102f6009906c8177004c73d40b380260f1a058c0131f0502be009838c8157004c71a40a38026061200dc01300350116299908f1e620112002c00501460184054c007175102967df8454800b001458e40a380da332a049c0f1162a019c56e4005800a33aa022c3951c6d00160528093003a00a41928005074a0b6c7aa871518e6028c6588707008a30b2051c093000a0e9438a80a8800b0294049801d000a02ac68d81e90242336c720834d01f60e5419283b31a0e18a429980a30a921de43be86ff1cfe0cbc218805a81470744255819f0eea2654051818b137d02ae0548cda812b14cc04a40a9814a0d3c34f8cb6800b02941ca8093003a0c941d98c73015602a468d81e9013e03ec2559097069e0e5415b80051a320814848859a800b0adc29980af000a3e4473187790a8902be299840b0afe0d92055d09719b902a61ca8325069e425c34f8cb8814b024c0f68d0c813f0744384401d803a2ea2049c01d011b2ea4044c067199501fe34f8cc0803b001c00e404580ea05cc011836c803b00747368f8d026207ec02283a505b63d543bb8c7301f6015c0018ce3185a14cc38380750e09015e0098f5507963d847368059006e3a0c1d0814f04ea122c2ba8380808b00741e58057198e33146668391068e0d3c22c83a7011632bc0228c7319a207142784057803a035402b8a4d19ae33b4285834708b20d341d38cb3008a02646784057803a0c941d6808900ae022c001807f19c6337466f85330562104c62e408b802639b41d3837901d61dda044c3ad003a31cc044839301160234639801d01123e341c9814b01173a0c22c808a811b31cc0448393075a01141d380030117002c6714045808a15d40f9408980263e340fd8e6d026233741a38459056e0e9c65c83790eee05cc20880fb1e8e0782043c61b058101c6209847f0879002e0059096803b01c42a0800320ba335c6628ce5064a0e5400e8ce1010e0e9416d8f550eee30b463980fb00ea1c1c0fe8a990152337a00ec3530039021e66e852f064a021c639808b00ae32c466f8e3d069a1592043c395212d01c6055905d074e3a0c3bb80fb00e2331c67a8cd7196614d40ff83230722009c0b98c03013e33b416d8f55185e02bc6394071874e1ddc07d8049007a0c940448a41148633540438cc500e205cc1c8834f004e1acc04682db1eaa30ac639807504a23dac72a841b083212e4256870c811b33541d38ccd01020234639822b199e3d9c209809281130e9c3bb80fb008a00dc04480a505b63d5463980b10a6a3f043758e590de239fc39e80b3185a008c05740b380260e441a780270a763e4c1e78411082e0f8c23e844f0a9e0e341e480af186d02c66728c3d004e02be12880e2814b02241d3877701f6343c0ff8fcd09b2022c057834f014902be66e8393010102961d3877701b204ac0428fc10dd639fc0ff8fcd0bd21bc429a8391004e0d8429d8f930972105452a874481173f0472c8535064a31cc02b80a5069e022a052ccdd1b5a337a045cfc11cb21cf40ff8fcd0bd20e4414383cf14aa11fc52c4089864a0e9c3bb80fb1d0602246588391069e022c65c82db1eaa30a4639807515320adc0fe86ed014a32ea045c535064a02042b2808a815b094408280e281570d1c67140a98dda029674e86cb1ef5027e20a841318e6015c677408b811632ea04ac6dd0285024e37c8c2a811b0e9c66a877701f60204045c05718e5020629a8415056e0204155408999823a0c694408799a63a0c657407f87260e5468b405b8c520e542a380e51475015612182450d31011e0038be0808735cc0018bd48067004c03d80f501e6109c0a9875d01763b0412d80a6805f01845e6402b800e35aa00cc34f16a5005e209876a8027004c00b80330d7a1a1c01740178086016c0158087027e)))) (q (q (ReplayFast.packedGroup 6 0x43c1098f33005a06bc05540d3804a14cc30740d1970e0326718871f08f20ac202dc39500b603941b78fc9079d03161d983af15d901de1a68e3d00ed03060338d6e817f0d54605401b868a1e3400d40bd88fe104c1a781388173019404e40a7800a028e032840880ef01dc6b7405180a235ba04ec00317a1026607d81468127019c606408b86aa3842044c0ff0a7e38c203cc1fb00f1021e1e290251536110480740838a66073203ec4851639009e261874f004d01e6299874c802b0f9400a8e3080e301c40358061000e2ec2038cb2700ca052a02cc067176101565f4806519c9014e0998d3880a30d3c6bd400d8aea003201dc39d01b5002e1ce800a805f0e7484b401d875a015200ac39d087d004e38186ee801b003402885a1003a3a0c009800d00a200540178a09150e01b4555402f86ba142a00ac013001a00ba009c01d1e3a0036757800d002602fc01c85790029004e2948579002600e400ac03700bd004e2bc83c320ca007400682bf074605dc29b862f12aa004c071827500b1004e211906508423ee414f805e802308ac2428a94801b00747418579001a004c00e8177098a154c00a85510aaa15dc18d803b1e36014c00e8197002201c201dc0530059004e00e800d098a05dc0098553002a04b2009c01d001a15e42aa8271002500561e1906500763cec00a40719d86021c4d5401f813a420a00ac03b003d003600a812f003a15e4006807d0025003600e800d0af2067c029c1d50027016402f400d802a00347f28012801b005403c800d0aae156400e8577011201c43f1880500a63a8416587e680e33b0c05183df010e020c038827f046901661e18f0f07ba0162044c01500f200342ab8559003a15e42bb819b00223b0c043831b00e101e62ab85590a520f0c832801d0aee00540bb803b00263b0c215807907ea39dc2f140798786419401683f5077a01e2009c01d00fa063c00980b9005901f60ea82a3005901e601d852902ee14dc0cf85e30ab210ac4aa401b8182006a029c8050fc60b443f5401580a600542bc80790ec6017a03cc01d04aa016402f4015802a014e2bc83c307ba017a00ac5370af2007403e8529002a04b401d807b02a2403c01e80a100f200b4051907f00a639d42ec82bd070e40f203cc529003a14dc2bc807d002a04b401d807b201e09ec4aa855900f2067a03ec3c30692084202cc529078639ac02c856d206901e60ea875100bf017c02bc09301e201bc28a4015802a07240ea824d00ae082200ad0b1033600540ba80a712ae3b62038c207128e2524163894480af01e420280d320860312029c3d9018900f63638fbb1e5d00ae707847f0301009e1c98070803f10ac761401d80a2007c003801d004e015c07585751a920f2c7b08f8d041a001c068834d005636ac6f380991bd500ae01e824b000e34cc544814502e606dc03e402780a6009c034801d0056007a029c01d16ad009e02980270112007a029c01d1a92009c757801d003e00ac045805319fe06e40b98a71069a4212045c01d19b100ae0038d84804f0074028801f000e3cb46bc401d803e001c1e5804900a2009c01583a71cda3e342ba80c9017a00740378d30811300e475783cb011100ae013801f005601b459740899e1e0364733402b800e34d2013c0d5003e001c1e5805101120e9c04580570eee39b47c68f61019203ac07d8131041a15d4068834d00560e4407081010692051410f81b70696134c013806f1a15009e01383910a950406024806f003903860038d93004e001c84e871f0e2e1b6c71d80e1069205140db846e81c335f43d08c868057336c0378007005635ac7578d7480570e9c7c68e6d01920f2c01584f501790226044806b011201b407040e387aa3c3a070c01f000e332a06cc20b017b087c05e40ad80de02b2044c089003e2d2475780cf04b2059c5b440cf800e2cf205ec9f11f0a0d2a056c007166d0226028801f000a01bc003806b167101760b981e3056e1b343648e591cfe079c1b1909c803f017400f808903da2fe40318d8480bf017c5ad845c8113007c7f3805d99f2007e00f805d03da102202ec065003e00860f68088803f0174757801f057e02b405e819900d600841c88b9f175e31cc06787210d5e0ae200fc16b00ba02f41c880ad1d5e2e7c56e8baf004e033c39086af01c2007a05ec0ad06262b8a056c065015902d60bc834a815b018458e405d80ba01440568bed1af2018c67440ad80a2001402e808500de2f32017c051005d01760f68051015a2fb45a8805d19d102b60f68005012f02140358ae4810b0194002407786aa364a017c02f1e8635e2017c02f15ca019c59c402f80da00ba02ac3af07662fc2028c0551d0601441e58575066e001c05e818d00ed01f66998d891b0e025c6b6405580aa0cdc028857506ba034203bc35d0351015600380518aea0cdc0288e8300aa3c740ae4051864a0cdc02883a300aa15e40ae8f550eee0b6c07d80ad005205540a9815f04a2008c0714055866e0014032816d081101462ba817100aa08a40288bbb179e2fec3b28bde80a305540b9807700c6361c6b6839706a212cc72a825100a101de67d8cc919b20e5c7a7405582e215d40f681270222021403b805515ce2f7c1a8811880ab015403e407782f62cb202ac575024e0d440298119163601461a8909d0e2e1c8c1a084d7067e) (q (ReplayFast.packedGroup 6 0xac01780071eda007401e8f6d000a00ec1ca8413064600fa01ec715074a04fa01dcf6d000a001c38a83a517c6104c5ee8325072a00fa017c007181100ae00a80231eda01140234023802a3db4042401996920d1c02f800116ce00540118b4909ce00644c983950201008e00a8b49165e008c5b68eaf00321a7a011cd211eda006200ac00100760d1c02d80150146008a013c06f05b62e02011c0010076016c00a8022803f3d546394015868e0054013801f075e1c541d28d1b01f60c8c1ca8e41069a00f4029803300560194085802f173500f6044804a804f0d1c00a831f004e00f402a806500e2042a02ac0711a29014e61c80651719012e072810a807b0ebc1918395074a3d5416d8777029a03ec01e8147184d00f61d78d5b1f1e0c8c1ca825100561a7c1a680a5130a019409a8b9a8057051c6394027802a0d1c00fcd1d00ca305200ac347003e005438a83a5075e0d541ca802b00e9005638a83a506aa005403e803300fe009c243804a804f2eb406c8c72802b12bc1aa801500fd007e02983af06aa0d1c069808b007a00cc0158055003e036c013403d875e0d54046847f004e015401e408d875e0d546218c35090a0152045c3af06460e541d28f5505b61ddc04c812280a70874166805300ca32ea03fcc1100ca344a03ecb8b00ca30da03bc3e5023a013a02dc03b04b20d1c00080c5072a01dc03e83cf0e723ba402d812680ef2bb40328b2080eb0f3c39c8ee91e51016e794803a80ab0e54547403b82c20022013c629004d00260048d6e8047000c046401b80360012009d0870009000600980010006023403780b88003004c000816100463c0c59b805517963cfc642803b198901560328cc4809718a408b805a8047337400dc06f1ae1004e000804b0012008c0f48d1b00ea004c00d8e41069a139c08f8005000e18a408a8054802701d40f4807706ce004a03bce41069a01dc003806501a101de720834d019230ca03ac07509ce01dc002401b86ce006a03bc00700fd01d60458d1b000e004c090807500ca042c8468b8880eb34548468c348047008c7b68009000e00040028077023e01d421680650f0d01fe0328c0680ef3db4086800700ca041a011c009000201c4011407580ca03d2038c629000e01c403a8487022e1bcc03280be80eb1a7c1aa8d0a80e303d40328cb680ab01945c3403d822e30a2011c08b0d3e007e09280651971006e720851b013d004e0f48d1b1c820d743ba871506e641940e880370a5204ac04f8257003e02ac05083711f7a00f426384830b3e0b044d5831105ee0be424e81288013336c0328046800300040048013006e0e94059852d05b6006c00180a71d5e08a4307802500462df40378b80804701940338c2a80370e943bb80fb05b63d5401b80b30a5a006c6628067174615a47c6401b80de01946238c8517960adc03a81048027006c004c001009600dc1d282db0e2a02cc296800900260194003821d004601147578260808b001c5f7869f01e9008e1aa860f004a038a009c0b30a5a0e540028eaf0afe3e3c0098d5b1872349c312809480270d543078025019900261d28037016614b47aa877701f61c5416d8007001201945db8097172a2e0c15b8075004605cc0f386eb0dda1ae4365808f02ae0372004c00519622e8c6168c730e0e3abc011825102e60024009877e80030004022805500ae000c038805980de0162038ccd500ca080202bcce500de35da02ad0a300aa000c16d805700de019c00284e703fe08a405f901e80af029c273807704523c9c0128c2b00ca2e0202ad0a300aa139c2c64055800a01bc03280cb17950116000801b8036000c02f401b962e015c03781de8003001c00083c1009600dc7aa82db074a3db438a801b069a011402a80c300ca01fa022c007008a3e3c33a81091a4200946144045808a02ec5d1404580ca33840228cb08097001c0cc40018002071c0028007016d00060028007000201c47aa82db009603a407f834f023503a60ed800702061eb403280e882070d3c0328d2101e9012e025806517d1012e025810300ca2f72081c029017704445db4071800a001c09d81cb020601c2000c005000e00047aa82db023202ec4e4811b80ca030a05dcf8f000e04241a78355017504262cd877d1cfe0e541998d2100ca00940844119800e01945db8be902232e0c0778b94809701945ee8bb71706012c5ca40979f4e2eda000c005000e049c09d80710002025a087c27f1fe104361a78dd682070064690410185063d4410740ff80ca2fd2004ce3b1cc6002207ece9d079205247338f33049e084a078cd35189636440b78c8a81772fcc6ad8c590f56406c0a14045840a0112057c52f18ba166a020c41f07460f2401c80af0a720d243b18a9b029e02ec1a54033806e04847b3804106ee00ca075c3b3075e010a071c0eb171d033661d869f1851030e07e8c1a807714cc01d40b5878a1d8c07180c3016a0332075c69f16fd03a634f8bb881cf32140b78c468177107c201846b017618dc22740e580ca3452070c3c50ec639ac81283dd0282039c07440818102322a01dc103082a00ea06dc117021a31ca058cd37078a0d2401c821304e606cc1a58ab9016100ee01d82b70da903661d9800a809f18a41cb84b7066a013c38f836f07d9013e1cb804f066900b61e48039074e3cfc7af8e670eee) (ReplayFast.packedGroup 5 0x4006806d19a9007e00480110002003460740198002003409e40158012007c0108015003201bc0038039000200345318005164e0f141d38777005a03840794019800e0d54000800d00362d0c6ce83a708b21ddc0168d3d1b4201747a980f8802b0084004801900de001c000800d000a005459340198042001c00f835507220024000800d1686116416d8d3d0032313c2598164804300240088001001a2bcc0f6805917b5007e0048011000200345f4800700ad0026004806d001201bc004821d003e0014000800d163a008c1e28020804700445d4401f801208740028023004e00e4000800d003e03f40434027802200047418adc8047008c0048027043a00141e283910002003473583dd15660d3401a80cb016100d65918d9b1625009e0118391001200445d780bf1b362e7a011c00900da008c004821d00de0044000800d000a29245d18b17007200b41d38031016a03843bb4023801208740378011000200340028ba3162e00561e280cb1eaa03ca004c02300d600040048e8300750026013803d00120044000800d006a00ec01682611a6a363c00a8d90807b008c01f8031004600f401fc06b007500f601a8001004e003406582db1eaa03c201dc027167900d6013809a80633a0c000402f80222f2c000800d01960b6c7aa80e71ae500ae0f68198804f00040f6800702d6008e00e8cca804300b47338f610161007e01c800101aa00340208086803b0044054401b8002003466a401180ca004200ccd3d213a3692008c061002100561c88355094a130a008c00100422c72000c00100220d1c049801500020194129401580023432008cdbd000300040358015068e00445d44015802a01b40004015800201ac0088cc5000e2e8a008c0610003005400884e702b2004400a84e7003e000400e80430032005400881d70046000c0188d6b00360d341928082804714cc5e58bcd17a60c8c1a781cc8033004400a84e702b2005400c801d003e00d4000804301d60e54299802b06460d1c3588026803f0194008801509ce0012008c015003e00440378005210e2ea2008c02f003e000400e801501d600440218023013a0e545e58d71210e104c6b58325007635dc03c8f8c8077421c6b5832508260ec48438050806b00148438ba0805f006400e90a280572f2c84382db1eaa35ac62380351909008e06f83471769007e011801d002a03040428eaf003e019401583b300ce0c8c1ca8caf199a12dc20980ae803f019400a80851d5e007400f802b80ce335200fc019003a008c06083b3003e019c657401f86460e5425b80af082e007a011c001003a019402481d8803b006400a80010046))) (q (q (ReplayFast.packedGroup 4 0xbc1fa801b0042008c0048113095e00941f2803703d21a743ba871d018e1aec0e780730c520dc424189be807f004401ec1c7001100ee000804e806701ec09080330852346c21380f7057a167c73a879702b500b60f6802c807300140048f5505b600c401080ef0029003e007803080030004048403580021b4a018c001193100be0008dec805700046c24027800237a2011c0011b5500860008c5a803f00046f7401d800237c200dc0011bd500660008dc8802b00046a4401380022fe2008c0011bcd00260008b56800b33e4000c00500d6007c0004005804201bc004400180220014000800d00b100460028009002201ac00d4011800a004400c4009800a00040068009000e365a004c005002200040068af303da2f6a002c00500d60024009800500d60074076800580120054011802b004e421c002806f00020e9c3bb80fb000e00340168009210e0e446bd8d8f1b22020405e8f67189500ae00a80070012004c0378d6e804700540038001001a0084011802708b20b6c7aa80cb00de03c2013c021002a01bc0674023804200540038023006201bc008802f01bd008e01080ad0029008600a801f800e0024002835b00020034559401580221024015800080130044000800d0012005460c80071b4a01bc69240158012005400f800700d6) (ReplayFast.packedGroup 3 0x5c001c0030045005e00d80091d06005c00d8009003e005416d80cb1eaa009c018816f0041005e00d80091d06005400f801b00120044015802306460e5c01680270776005a00dc02b00d2001200cc0050012004403181c70055003e011800f001a00ba007c6a9004a0024015800507320c8c007804905b600440198035006210540269050801f003401186a9006e003c00c802f004200fc00a4019803615f478e400f80420c8c00d803d002a002400c8f550052003a00dc01b00463abc01780150042173401b83990afe0254312801c807f01dc008401b803600de015802580c6001200dc6a9007e10bc75781d1000a)) (q (ReplayFast.packedGroup 2 0xdc00d800f085e0124010802307ea000410281ed005e18a401d801503d239044d1834d0436043c08a80d702d22402005c01f005e00dc0058777071e346c00d8629004a1de4731801c8017006c090801f077e00bc0058030804b14bc00a8ef70045007e0f68036803b1eac00a401b801e007a00bc013000e) (ReplayFast.packedGroup 1 0x40038005001a000a000c0010025001600b80018002004400086a90036006401c40018d52002400281170016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25427 : (runProg 6 (evenMask 217) (s25427,get4 s25427 0) p25427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h30 h44 h66 h67 h68 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1155,(R Z6042 u80 80),Z1155,Z1155⟩,⟨(R Z2195 u44 44),(R Z7149 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3099 u108 108),(R Z7811 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z6390,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,(R Z7310 u98 98),Z2439,Z2439⟩,(R u120 Z3298 120)⟩,⟨⟨(R u30 Z674 30),(R Z4957 u22 22),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1596 91),Z6911,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2657,(R (R Z7465 u80 80) u104 104),Z2657,Z2657⟩,Z3577⟩,⟨⟨(R Z906 u22 22),(R Z5216 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1896 101),Z7041,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2896 120),Z7656,(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1207 8),(R Z6110 u80 80),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2307 101),(R Z7178 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u30 Z3167 30),Z7837,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z498,Z4512,Z498,Z498⟩,⟨(R u91 Z1422 91),(R (R Z6538 u98 98) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),(R Z7374 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3337⟩,⟨⟨Z702,Z5081,Z702,Z702⟩,⟨Z1659,(R Z6941 u80 80),Z1659,Z1659⟩,⟨Z2688,(R Z7481 u80 80),Z2688,Z2688⟩,Z3641⟩,⟨⟨Z936,Z5417,Z936,Z936⟩,⟨(R u37 Z1915 37),(R Z7070 u80 80),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2932 121),Z7680,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4316 u22 22),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6301 u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2355,(R (R Z7208 u44 44) u108 108),Z2355,Z2355⟩,(R Z3209 u94 94)⟩,⟨⟨(R u91 Z554 91),Z4584,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6624 u104 104),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2567,(R Z7409 u80 80),Z2567,Z2567⟩,Z3434⟩,⟨⟨Z761,Z5109,Z761,Z761⟩,⟨Z1788,Z6979,Z1788,Z1788⟩,⟨Z2753,(R Z7531 u104 104),Z2753,Z2753⟩,Z3708⟩,⟨⟨(R Z1013 u4 4),(R Z5481 u22 22),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1995 101),Z7090,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2949 57),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4076⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4372,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1358 u94 94),(R Z6338 u80 80),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2389,(R Z7269 u104 104),Z2389,Z2389⟩,Z3267⟩,⟨⟨(R Z642 u5 5),Z4652,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1558 27),Z6889,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,(R (R Z7449 u80 80) u98 98),Z2626,Z2626⟩,Z3512⟩,⟨⟨Z787,Z5159,Z787,Z787⟩,⟨(R u37 Z1875 37),(R Z7014 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2824,Z7552,Z2824,Z2824⟩,Z3775⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5730,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2112,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z7789,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4188,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,Z6068,Z1182,Z1182⟩,⟨(R Z2219 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3103 u108 108),(R Z7815 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z472,Z4460,Z472,Z472⟩,⟨(R u91 Z1393 91),(R Z6464 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,(R Z7335 u104 104),Z2451,Z2451⟩,Z3303⟩,⟨⟨(R u30 Z679 30),Z5061,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1620 30),(R (R Z6925 u44 44) u108 108),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2667,(R (R (R Z7469 u44 44) u80 80) u108 108),Z2667,Z2667⟩,Z3601⟩,⟨⟨Z914,Z5276,Z914,Z914⟩,⟨(R u101 Z1902 101),Z7047,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7663 u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4264,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1228,Z6134,Z1228,Z1228⟩,⟨(R u101 Z2317 101),(R Z7188 u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z507 u66 66),Z4528,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1426 91),(R Z6570 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,(R (R Z7380 u44 44) u108 108),Z2537,Z2537⟩,Z3373⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5086,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6945 u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,(R Z7486 u80 80),Z2693,Z2693⟩,Z3656⟩,⟨⟨(R u91 Z964 91),(R Z5432 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R Z7075 u44 44) u80 80) u108 108),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2937 121),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3866⟩⟩,⟨⟨⟨Z300,(R Z4328 u22 22),Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6312 u80 80) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2370,(R Z7230 u104 104),Z2370,Z2370⟩,Z3232⟩,⟨⟨(R Z586 u4 4),Z4596,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u30 Z1506 30),(R (R Z6636 u44 44) u108 108),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2589,(R (R Z7426 u80 80) u104 104),Z2589,Z2589⟩,Z3445⟩,⟨⟨Z770,Z5125,Z770,Z770⟩,⟨(R Z1815 u67 67),(R (R (R Z6994 u44 44) u98 98) u108 108),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2778 u22 22),(R (R (R Z7539 u44 44) u104 104) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3722⟩,⟨⟨(R u68 Z1018 68),(R Z5494 u22 22),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1999 101),Z7094,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2954 57),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4388,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u27 Z1372 27),(R Z6348 u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2414,(R (R Z7275 u44 44) u108 108),Z2414,Z2414⟩,Z3274⟩,⟨⟨Z647,Z4672,Z647,Z647⟩,⟨(R u27 Z1565 27),(R (R Z6894 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R (R Z7453 u80 80) u104 104),Z2639,Z2639⟩,Z3519⟩,⟨⟨(R u8 Z795 8),Z5172,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1880 37),(R (R Z7018 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2836 120),Z7558,(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3784⟩,⟨⟨Z1133,Z5773,Z1133,Z1133⟩,⟨(R Z2139 u44 44),(R Z7135 u98 98),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1195 u85 85),(R (R Z6074 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2276,Z7158,Z2276,Z2276⟩,⟨(R u57 Z3118 57),(R (R Z7819 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z481,Z4476,Z481,Z481⟩,⟨(R u27 Z1398 27),Z6472,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2461 u44 44),(R (R (R Z7355 u44 44) u98 98) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,(R u120 Z3307 120)⟩,⟨⟨(R u30 Z683 30),Z5067,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1641,Z6929,Z1641,Z1641⟩,⟨(R u120 Z2679 120),(R (R (R Z7473 u44 44) u80 80) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3616⟩,⟨⟨Z922,(R Z5322 u22 22),Z922,Z922⟩,⟨(R u37 Z1906 37),(R Z7053 u80 80),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7668 u44 44) u108 108),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z4280,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u120 Z1234 120),Z6152,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2330,(R (R Z7194 u80 80) u104 104),Z2330,Z2330⟩,Z3195⟩,⟨⟨(R u27 Z518 27),Z4548,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2554,(R (R Z7401 u80 80) u98 98),Z2554,Z2554⟩,Z3384⟩,⟨⟨Z724,(R Z5091 u22 22),Z724,Z724⟩,⟨Z1734,Z6955,Z1734,Z1734⟩,⟨(R u37 Z2708 37),Z7503,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3666⟩,⟨⟨(R u91 Z977 91),(R Z5451 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),(R Z7080 u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2941 121),(R (R Z7744 u98 98) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3881⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4344 u22 22),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u30 Z1324 30),(R (R Z6320 u80 80) u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2377,(R Z7248 u98 98),Z2377,Z2377⟩,Z3245⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4616,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u30 Z1513 30),(R (R Z6648 u44 44) u108 108),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2593 u98 98),(R Z7430 u80 80),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3460⟩,⟨⟨(R Z774 u80 80),Z5136,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,(R Z7001 u104 104),Z1821,Z1821⟩,⟨(R u120 Z2790 120),(R Z7543 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3746⟩,⟨⟨(R u68 Z1027 68),(R Z5506 u22 22),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2064,(R (R Z7111 u44 44) u108 108),Z2064,Z2064⟩,⟨(R u121 Z2974 121),(R Z7773 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4112⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z4404,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u91 Z1379 91),(R Z6370 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,(R (R Z7299 u80 80) u104 104),Z2427,Z2427⟩,Z3283⟩,⟨⟨Z665,Z4692,Z665,Z665⟩,⟨(R u27 Z1572 27),Z6898,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R Z7457 u80 80),Z2645,Z2645⟩,Z3525⟩,⟨⟨Z830,Z5180,Z830,Z830⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7028,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2850,(R Z7646 u98 98),Z2850,Z2850⟩,Z3792⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z5780,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2162,Z7140,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4228,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1199,Z6084,Z1199,Z1199⟩,⟨(R u37 Z2294 37),Z7168,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3149 121),(R (R Z7827 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z486,Z4492,Z486,Z486⟩,⟨(R u27 Z1402 27),Z6484,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7370 u44 44) u104 104) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3317⟩,⟨⟨(R u30 Z688 30),(R Z5073 u22 22),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6937 u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u120 Z2684 120),(R Z7477 u80 80),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3633⟩,⟨⟨(R Z932 u66 66),Z5381,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1911 37),(R (R Z7061 u44 44) u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u57 Z2926 57),(R (R Z7672 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4296,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u120 Z1242 120),Z6248,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2348,(R Z7198 u80 80),Z2348,Z2348⟩,Z3205⟩,⟨⟨(R u91 Z541 91),Z4564,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1461 21),(R Z6612 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2561,(R Z7405 u80 80),Z2561,Z2561⟩,Z3415⟩,⟨⟨Z733,(R Z5097 u22 22),Z733,Z733⟩,⟨Z1773,Z6973,Z1773,Z1773⟩,⟨(R u101 Z2732 101),Z7507,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3690⟩,⟨⟨Z1002,(R Z5462 u22 22),Z1002,Z1002⟩,⟨(R u37 Z1971 37),Z7086,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4052⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R Z4360 u22 22),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R Z1354 u94 94),(R Z6329 u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2381,Z7261,Z2381,Z2381⟩,Z3262⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R u30 (R Z1524 u22 22) 30),Z6884,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2606,(R (R (R Z7445 u80 80) u98 98) u104 104),Z2606,Z2606⟩,Z3491⟩,⟨⟨Z783,Z5146,Z783,Z783⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z7010 u104 104),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u120 Z2795 120),(R (R Z7547 u44 44) u108 108),(R u120 Z2795 120),(R u120 Z2795 120)⟩,Z3760⟩,⟨⟨(R u68 Z1032 68),Z5616,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u121 Z2093 121),Z7115,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2978 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),Z6378,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2433,(R Z7303 u80 80),Z2433,Z2433⟩,Z3293⟩,⟨⟨Z670,Z4724,Z670,Z670⟩,⟨(R u91 Z1586 91),(R Z6902 u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2650,(R (R (R (R Z7461 u44 44) u80 80) u104 104) u108 108),Z2650,Z2650⟩,Z3568⟩,⟨⟨(R Z878 u85 85),(R Z5211 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1892 101),Z7034,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2889 120),(R Z7652 u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3810⟩,⟨⟨(R Z1147 u94 94),Z5797,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2168 u98 98),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3074,(R Z7807 u104 104),Z3074,Z3074⟩,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4180,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1162 21),(R Z6044 u80 80),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2207,(R Z7150 u104 104),Z2207,Z2207⟩,⟨Z3100,(R Z7812 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z455,Z4444,Z455,Z455⟩,⟨(R u91 Z1390 91),Z6392,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,(R (R Z7313 u44 44) u108 108),Z2443,Z2443⟩,(R u120 Z3299 120)⟩,⟨⟨Z675,Z5020,Z675,Z675⟩,⟨(R u91 Z1597 91),(R Z6917 u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,(R (R Z7466 u80 80) u104 104),Z2661,Z2661⟩,Z3578⟩,⟨⟨(R Z908 u22 22),(R Z5221 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1898 101),(R Z7043 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2898 120),Z7657,(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1209 8),Z6114,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2310 101),(R Z7180 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z7843,Z3172,Z3172⟩⟩,⟨⟨Z501,Z4516,Z501,Z501⟩,⟨(R u91 Z1423 91),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2523 121),(R Z7375 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3339⟩,⟨⟨Z704,Z5082,Z704,Z704⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6942 u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2690 120),(R Z7483 u80 80),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3642⟩,⟨⟨(R u27 Z941 27),(R Z5422 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1939 101),(R (R Z7072 u80 80) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2933 121),Z7682,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z4320 u22 22),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6303 u80 80),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2361,Z7209,Z2361,Z2361⟩,(R Z3210 u94 94)⟩,⟨⟨(R u91 Z557 91),Z4586,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1501 30),(R Z6626 u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2574,(R Z7410 u80 80),Z2574,Z2574⟩,Z3437⟩,⟨⟨Z764,Z5112,Z764,Z764⟩,⟨Z1799,Z6980,Z1799,Z1799⟩,⟨(R Z2774 u56 56),Z7533,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3712⟩,⟨⟨(R Z1014 u4 4),(R Z5487 u22 22),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1996 101),Z7091,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2950 57),(R Z7756 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4376,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1364 27),(R Z6344 u80 80),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2392,(R Z7270 u104 104),Z2392,Z2392⟩,Z3268⟩,⟨⟨(R Z643 u5 5),Z4656,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1559 27),(R Z6891 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,(R (R Z7450 u80 80) u98 98),Z2627,Z2627⟩,Z3514⟩,⟨⟨(R u8 Z791 8),Z5162,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u37 Z1876 37),(R Z7015 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2829 u56 56),Z7553,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3776⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5737,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2117,(R Z7131 u98 98),Z2117,Z2117⟩,⟨Z2998,Z7791,Z2998,Z2998⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1184,(R Z6070 u104 104),Z1184,Z1184⟩,⟨(R Z2220 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3105,(R Z7816 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z475,Z4464,Z475,Z475⟩,⟨(R u27 Z1395 27),(R (R Z6465 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2455,(R (R Z7336 u44 44) u108 108),Z2455,Z2455⟩,(R u120 Z3304 120)⟩,⟨⟨Z680,Z5064,Z680,Z680⟩,⟨(R u30 Z1621 30),Z6926,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2670 u56 56),(R (R (R Z7470 u44 44) u80 80) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3602⟩,⟨⟨Z916,Z5278,Z916,Z916⟩,⟨(R u101 Z1903 101),Z7048,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2907 120),(R Z7664 u104 104),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4268,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1229,Z6136,Z1229,Z1229⟩,⟨(R u101 Z2320 101),(R Z7190 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3186⟩,⟨⟨(R Z509 u66 66),Z4532,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1427 91),(R Z6572 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,(R (R Z7382 u44 44) u108 108),Z2541,Z2541⟩,Z3375⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5088 u22 22),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6949 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2697,(R Z7487 u80 80),Z2697,Z2697⟩,Z3661⟩,⟨⟨(R u91 Z967 91),(R Z5441 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R Z7076 u80 80),Z1958,Z1958⟩,⟨(R u121 Z2938 121),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z4332 u22 22),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6314 u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R (R Z7231 u44 44) u108 108),Z2371,Z2371⟩,Z3233⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4600,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u30 Z1507 30),(R (R Z6641 u44 44) u108 108),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2590 u98 98),(R (R (R Z7427 u44 44) u80 80) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3446⟩,⟨⟨(R Z771 u80 80),Z5127,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1817 u67 67),(R Z6996 u98 98),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u120 Z2780 120),(R Z7540 u104 104),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3739⟩,⟨⟨(R u68 Z1021 68),(R Z5496 u22 22),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z2000 101),(R Z7108 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2955 57),(R Z7770 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4096⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4392,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u27 Z1374 27),(R Z6364 u98 98),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2415,(R Z7295 u80 80),Z2415,Z2415⟩,Z3276⟩,⟨⟨Z648,Z4676,Z648,Z648⟩,⟨(R u27 Z1566 27),Z6895,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R (R (R Z7454 u44 44) u80 80) u108 108),Z2641,Z2641⟩,Z3521⟩,⟨⟨Z796,Z5175,Z796,Z796⟩,⟨(R u37 Z1882 37),(R (R Z7019 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2837 120),(R Z7643 u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3786⟩,⟨⟨Z1134,Z5774,Z1134,Z1134⟩,⟨(R Z2140 u44 44),(R Z7136 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1196 u85 85),(R (R Z6075 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2278 37),Z7159,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),(R (R Z7820 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z483,Z4480,Z483,Z483⟩,⟨(R u27 Z1399 27),Z6476,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,(R Z7357 u98 98),Z2464,Z2464⟩,(R u120 Z3308 120)⟩,⟨⟨Z684,Z5070,Z684,Z684⟩,⟨Z1650,(R Z6932 u80 80),Z1650,Z1650⟩,⟨(R u120 Z2680 120),(R Z7474 u80 80),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3619⟩,⟨⟨Z924,Z5376,Z924,Z924⟩,⟨(R u37 Z1907 37),Z7056,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7669 u44 44) u108 108),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4284,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u120 Z1236 120),Z6158,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2335,(R (R (R Z7195 u44 44) u80 80) u108 108),Z2335,Z2335⟩,Z3196⟩,⟨⟨(R u27 Z522 27),Z4552,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1447,Z1447⟩,⟨Z2557,(R Z7402 u80 80),Z2557,Z2557⟩,Z3394⟩,⟨⟨Z726,(R Z5093 u22 22),Z726,Z726⟩,⟨Z1735,Z6956,Z1735,Z1735⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7504 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3668⟩,⟨⟨(R u91 Z980 91),(R Z5452 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1962 37),(R Z7081 u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2942 121),(R (R Z7746 u98 98) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3883⟩⟩,⟨⟨⟨Z346,(R Z4348 u22 22),Z346,Z346⟩,⟨Z1331,(R (R (R Z6324 u44 44) u80 80) u108 108),Z1331,Z1331⟩,⟨Z2378,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2378,Z2378⟩,Z3258⟩,⟨⟨(R u68 Z593 68),Z4620,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u30 Z1516 30),Z6664,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2594,(R Z7431 u80 80),Z2594,Z2594⟩,Z3465⟩,⟨⟨(R Z775 u80 80),Z5137,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1824,(R (R Z7002 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u120 Z2791 120),(R Z7544 u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3747⟩,⟨⟨Z1028,(R Z5507 u22 22),Z1028,Z1028⟩,⟨(R u57 Z2067 57),Z7112,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2975 121),(R Z7774 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4116⟩⟩,⟨⟨⟨Z406,Z4412,Z406,Z406⟩,⟨(R u91 Z1380 91),(R Z6372 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2429,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2429,Z2429⟩,(R Z3288 u56 56)⟩,⟨⟨Z666,Z4700,Z666,Z666⟩,⟨(R u91 Z1580 91),Z6899,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R Z7458 u80 80),Z2646,Z2646⟩,Z3545⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5181,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1889 101),Z7029,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2858,(R Z7647 u98 98),Z2858,Z2858⟩,Z3793⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z5782,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7141,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7803 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4232,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1200 u85 85),Z6086,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2296 37),Z7170,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),(R (R Z7830 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z488,Z4496,Z488,Z488⟩,⟨(R u27 Z1403 27),Z6488,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7371 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3321⟩,⟨⟨Z689,Z5074,Z689,Z689⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z6938 u80 80) u104 104),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u120 Z2685 120),(R Z7478 u80 80),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3635⟩,⟨⟨(R Z933 u66 66),Z5383,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1912 37),Z7064,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u57 Z2929 57),Z7673,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4304,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u120 Z1245 120),(R Z6262 u104 104),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2351,(R Z7199 u80 80),Z2351,Z2351⟩,(R Z3206 u94 94)⟩,⟨⟨(R u91 Z544 91),Z4568,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6614 u104 104),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2562,(R Z7406 u80 80),Z2562,Z2562⟩,Z3417⟩,⟨⟨Z739,(R Z5099 u22 22),Z739,Z739⟩,⟨Z1782,(R Z6974 u104 104),Z1782,Z1782⟩,⟨(R u101 Z2734 101),Z7509,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3691⟩,⟨⟨Z1004,(R Z5463 u22 22),Z1004,Z1004⟩,⟨(R u37 Z1972 37),(R Z7087 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2946,(R (R (R Z7750 u44 44) u98 98) u108 108),Z2946,Z2946⟩,Z4056⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z4362 u22 22),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1355 u94 94),(R Z6332 u80 80),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2382,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2382,Z2382⟩,Z3263⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨(R u30 (R Z1526 u22 22) 30),Z6885,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2615,(R (R (R (R Z7446 u44 44) u80 80) u98 98) u108 108),Z2615,Z2615⟩,Z3495⟩,⟨⟨Z784,Z5152,Z784,Z784⟩,⟨(R u68 Z1854 68),(R Z7011 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2797,(R (R Z7548 u44 44) u108 108),Z2797,Z2797⟩,Z3762⟩,⟨⟨(R u68 Z1034 68),Z5671,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u121 Z2102 121),Z7116,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2979 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),Z6380,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2434,(R Z7304 u80 80),Z2434,Z2434⟩,Z3294⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨(R u91 Z1590 91),(R Z6907 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R (R Z7462 u80 80) u104 104),Z2651,Z2651⟩,Z3569⟩,⟨⟨Z883,(R Z5212 u22 22),Z883,Z883⟩,⟨(R u101 Z1893 101),Z7037,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2890 120),(R (R Z7653 u44 44) u108 108),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3811⟩,⟨⟨Z1148,Z5799,Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z7146 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z3075 u44 44),(R Z7808 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4182,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1164 21),Z6056,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2211,(R Z7151 u104 104),Z2211,Z2211⟩,⟨(R Z3101 u108 108),(R Z7813 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨(R u91 Z1391 91),Z6458,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2444,(R Z7333 u98 98),Z2444,Z2444⟩,(R u120 Z3301 120)⟩,⟨⟨(R u30 Z677 30),Z5057,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1598 91),(R Z6922 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,(R (R Z7467 u80 80) u104 104),Z2662,Z2662⟩,Z3579⟩,⟨⟨Z910,Z5241,Z910,Z910⟩,⟨(R u101 Z1899 101),(R Z7045 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2900 120),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4256 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),Z6121,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2311 101),Z7182,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u30 Z3173 30),Z7849,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z504,Z4520,Z504,Z504⟩,⟨(R u91 Z1424 91),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),(R Z7376 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3341⟩,⟨⟨Z706,Z5083,Z706,Z706⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6943 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2691 120),(R Z7484 u80 80),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3645⟩,⟨⟨(R u27 Z945 27),(R Z5425 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1940 101),(R Z7073 u80 80),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2934 121),Z7683,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4322 u22 22),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6304 u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,Z7212,Z2367,Z2367⟩,Z3211⟩,⟨⟨(R Z560 u67 67),Z4588,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u30 Z1503 30),(R Z6628 u104 104),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2585,(R (R Z7424 u80 80) u98 98),Z2585,Z2585⟩,Z3439⟩,⟨⟨Z765,Z5115,Z765,Z765⟩,⟨(R Z1813 u67 67),(R Z6992 u98 98),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R Z2776 u22 22) u56 56),Z7535,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3713⟩,⟨⟨(R Z1015 u4 4),(R Z5488 u22 22),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1997 101),Z7092,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2951 57),(R Z7762 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4380,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u27 Z1365 27),(R Z6345 u80 80),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2394,(R Z7271 u104 104),Z2394,Z2394⟩,Z3270⟩,⟨⟨(R Z644 u5 5),Z4664,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1560 27),Z6892,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R (R Z7451 u80 80) u98 98),Z2630,Z2630⟩,Z3515⟩,⟨⟨(R u8 Z792 8),Z5165,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u37 Z1878 37),(R (R Z7016 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2830 u56 56),Z7554,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3780⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5745,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2135,(R Z7133 u98 98),Z2135,Z2135⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7792,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4200,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1193,(R Z6072 u104 104),Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R (R Z7155 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3106 57),(R Z7817 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z478,Z4468,Z478,Z478⟩,⟨(R u27 Z1396 27),(R (R Z6466 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2458 u44 44),Z7337,(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u30 Z681 30),Z5065,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1622 30),Z6927,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u120 Z2674 120),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3613⟩,⟨⟨Z918,Z5296,Z918,Z918⟩,⟨(R u101 Z1904 101),Z7049,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7665 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,Z3825⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z4272,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u120 Z1231 120),(R Z6138 u104 104),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2322 101),(R (R Z7192 u80 80) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨(R Z510 u66 66),Z4536,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1428 91),Z6590,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2551,Z7392,Z2551,Z2551⟩,Z3378⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5089 u22 22),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1726,(R Z6951 u104 104),Z1726,Z1726⟩,⟨Z2700,(R Z7488 u80 80),Z2700,Z2700⟩,Z3663⟩,⟨⟨(R u91 Z971 91),(R Z5443 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z7077 u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2939 121),(R (R Z7742 u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z4336 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6316 u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,Z7232,Z2374,Z2374⟩,Z3234⟩,⟨⟨(R Z588 u44 44),Z4604,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1510 30),(R (R Z6642 u44 44) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2591 u98 98),(R Z7428 u80 80),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3447⟩,⟨⟨(R Z772 u80 80),Z5131,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,(R Z6997 u98 98),Z1818,Z1818⟩,⟨(R u120 Z2781 120),(R Z7541 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3742⟩,⟨⟨(R u68 Z1025 68),(R Z5498 u22 22),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u8 Z2029 8),Z7109,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2956 57),(R Z7771 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4396,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u27 Z1377 27),Z6366,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R (R Z7297 u80 80) u98 98),Z2418,Z2418⟩,Z3277⟩,⟨⟨Z656,Z4684,Z656,Z656⟩,⟨(R u27 Z1570 27),Z6896,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R Z7455 u80 80),Z2642,Z2642⟩,Z3522⟩,⟨⟨(R u8 Z797 8),Z5177,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 Z1883 37),(R (R Z7020 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2839 120),(R (R Z7644 u98 98) u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3787⟩,⟨⟨Z1137,Z5776,Z1137,Z1137⟩,⟨(R Z2143 u44 44),(R Z7137 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u85 85),(R (R Z6076 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2285 37),Z7163,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3138 121),(R (R Z7822 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z484,Z4484,Z484,Z484⟩,⟨(R u27 Z1400 27),Z6478,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7358 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u30 Z685 30),Z5071,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6934 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2681,(R Z7475 u80 80),Z2681,Z2681⟩,Z3620⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,⟨(R u37 Z1908 37),(R Z7058 u98 98),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u57 Z2916 57),(R (R Z7670 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3837⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4288,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1238,Z6238,Z1238,Z1238⟩,⟨Z2341,(R Z7196 u80 80),Z2341,Z2341⟩,Z3198⟩,⟨⟨(R u27 Z528 27),Z4556,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z6606 u104 104),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2558,(R (R Z7403 u80 80) u104 104),Z2558,Z2558⟩,Z3397⟩,⟨⟨Z728,(R Z5095 u22 22),Z728,Z728⟩,⟨Z1737,Z6957,Z1737,Z1737⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7505 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3670⟩,⟨⟨(R Z985 u67 67),(R Z5454 u22 22),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u37 Z1969 37),Z7083,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2943 121),(R (R Z7747 u98 98) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),(R Z4352 u22 22),(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨Z1347,(R Z6325 u80 80),Z1347,Z1347⟩,⟨Z2379,(R Z7251 u98 98),Z2379,Z2379⟩,Z3259⟩,⟨⟨(R u68 Z605 68),Z4624,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u30 Z1519 30),Z6690,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2600,(R Z7432 u80 80),Z2600,Z2600⟩,Z3475⟩,⟨⟨(R u8 Z779 8),Z5140,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1830,Z7005,Z1830,Z1830⟩,⟨(R u120 Z2792 120),(R Z7545 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3749⟩,⟨⟨(R u68 Z1029 68),(R Z5508 u22 22),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u57 Z2070 57),Z7113,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2976 121),(R Z7775 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4416,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1381 91),(R (R Z6374 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z7301 u80 80),Z2431,Z2431⟩,Z3291⟩,⟨⟨Z668,Z4704,Z668,Z668⟩,⟨(R u91 Z1584 91),Z6900,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R Z7459 u80 80),Z2647,Z2647⟩,Z3546⟩,⟨⟨(R u65 Z859 65),Z5184,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1890 101),Z7031,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2886 120),(R Z7648 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3795⟩,⟨⟨(R (R Z1145 u85 85) u94 94),Z5787,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7143,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3052,(R Z7804 u104 104),Z3052,Z3052⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z6088,Z1201,Z1201⟩,⟨Z2299,Z7171,Z2299,Z2299⟩,⟨Z3155,(R (R Z7831 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z491,Z4504,Z491,Z491⟩,⟨(R u27 Z1404 27),(R Z6536 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7372 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3325⟩,⟨⟨(R u30 Z690 30),Z5078,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1657 u80 80),(R (R (R Z6939 u44 44) u80 80) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u120 Z2686 120),(R Z7479 u80 80),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3637⟩,⟨⟨(R Z934 u66 66),Z5401,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1913 37),Z7067,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2930 121),Z7676,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R Z1248 u72 72),(R (R Z6268 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2353,(R Z7200 u80 80),Z2353,Z2353⟩,(R Z3207 u94 94)⟩,⟨⟨(R u91 Z548 91),Z4572,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6616 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2564,(R Z7407 u80 80),Z2564,Z2564⟩,Z3418⟩,⟨⟨Z745,(R Z5100 u22 22),Z745,Z745⟩,⟨Z1786,(R (R Z6975 u44 44) u108 108),Z1786,Z1786⟩,⟨(R u101 Z2738 101),Z7510,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3694⟩,⟨⟨Z1011,(R Z5472 u22 22),Z1011,Z1011⟩,⟨(R u37 Z1973 37),(R (R Z7088 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4060⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z4364 u22 22),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1356 u94 94),(R Z6334 u80 80),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2385,(R Z7267 u104 104),Z2385,Z2385⟩,Z3264⟩,⟨⟨(R Z639 u5 5),Z4644,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1553,(R Z6886 u80 80),Z1553,Z1553⟩,⟨Z2616,(R (R Z7447 u80 80) u98 98),Z2616,Z2616⟩,Z3496⟩,⟨⟨(R u8 Z785 8),Z5154,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7012 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2804,(R (R Z7549 u44 44) u108 108),Z2804,Z2804⟩,Z3763⟩,⟨⟨(R u68 Z1035 68),Z5695,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u121 Z2106 121),(R Z7128 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),Z7784,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4130 u22 22)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),Z6386,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,(R Z7305 u80 80),Z2435,Z2435⟩,(R u120 Z3295 120)⟩,⟨⟨Z672,Z4732,Z672,Z672⟩,⟨(R u91 Z1591 91),(R Z6909 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2655,(R (R Z7463 u80 80) u104 104),Z2655,Z2655⟩,Z3572⟩,⟨⟨Z898,(R Z5214 u22 22),Z898,Z898⟩,⟨(R u101 Z1894 101),(R Z7038 u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2892 120),Z7654,(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3813⟩,⟨⟨(R u21 Z1151 21),Z5860,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2181,(R Z7147 u104 104),Z2181,Z2181⟩,⟨(R Z3076 u44 44),(R Z7809 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4184,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1180,(R Z6062 u98 98),Z1180,Z1180⟩,⟨(R Z2217 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3102 u108 108),(R Z7814 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z471,Z4452,Z471,Z471⟩,⟨(R u91 Z1392 91),Z6460,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2450,Z7334,Z2450,Z2450⟩,Z3302⟩,⟨⟨Z678,(R Z5058 u22 22),Z678,Z678⟩,⟨Z1606,(R Z6924 u104 104),Z1606,Z1606⟩,⟨Z2663,(R (R (R Z7468 u44 44) u80 80) u108 108),Z2663,Z2663⟩,Z3598⟩,⟨⟨Z911,Z5251,Z911,Z911⟩,⟨(R u101 Z1901 101),(R (R Z7046 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2903 120),(R Z7661 u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4260,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z6130 u98 98),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u101 Z2313 101),Z7184,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z506 u66 66),Z4524,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1425 91),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z715,Z5085,Z715,Z715⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6944 u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2692 120),(R Z7485 u80 80),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3649⟩,⟨⟨(R u27 Z954 27),(R Z5431 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1941 101),(R (R Z7074 u80 80) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2935 121),(R (R Z7733 u98 98) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3864⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4324 u22 22),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6310 u80 80) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,(R Z7228 u98 98),Z2368,Z2368⟩,Z3219⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨(R u30 Z1504 30),(R (R Z6629 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2588 u98 98),(R Z7425 u80 80),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3441⟩,⟨⟨Z768,Z5116,Z768,Z768⟩,⟨(R Z1814 u67 67),(R (R Z6993 u98 98) u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2777 u22 22) u56 56),Z7537,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3716⟩,⟨⟨Z1016,(R Z5493 u22 22),Z1016,Z1016⟩,⟨(R u101 Z1998 101),Z7093,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),(R Z7764 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4088⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4384,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1371 27),(R Z6347 u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2401,(R (R Z7272 u44 44) u108 108),Z2401,Z2401⟩,Z3271⟩,⟨⟨Z645,Z4668,Z645,Z645⟩,⟨(R u27 Z1564 27),(R Z6893 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,(R (R Z7452 u80 80) u98 98),Z2632,Z2632⟩,Z3517⟩,⟨⟨(R u8 Z794 8),Z5171,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u37 Z1879 37),(R (R Z7017 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2833 120),Z7557,(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3783⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5760,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2138 u44 44),(R Z7134 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1194,(R (R Z6073 u44 44) u108 108),Z1194,Z1194⟩,⟨Z2222,(R (R Z7156 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u57 Z3117 57),(R (R Z7818 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z480,Z4472,Z480,Z480⟩,⟨(R u27 Z1397 27),Z6470,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2460 u44 44),Z7341,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3306⟩,⟨⟨Z682,Z5066,Z682,Z682⟩,⟨Z1631,Z6928,Z1631,Z1631⟩,⟨(R u120 Z2678 120),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3614⟩,⟨⟨Z920,(R Z5321 u22 22),Z920,Z920⟩,⟨Z1905,Z7050,Z1905,Z1905⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7667 u44 44) u108 108),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4276,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨Z1232,(R Z6140 u104 104),Z1232,Z1232⟩,⟨Z2329,(R Z7193 u80 80),Z2329,Z2329⟩,Z3192⟩,⟨⟨Z512,Z4544,Z512,Z512⟩,⟨(R u91 Z1429 91),Z6592,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2553,(R Z7399 u80 80),Z2553,Z2553⟩,Z3380⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z5090 u22 22),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1733,(R (R Z6952 u44 44) u108 108),Z1733,Z1733⟩,⟨(R u37 Z2703 37),(R Z7502 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3665⟩,⟨⟨(R u91 Z973 91),(R Z5448 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R Z7078 u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2940 121),(R (R Z7743 u98 98) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u8 Z310 8),(R Z4340 u22 22),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1307,(R (R Z6318 u80 80) u104 104),Z1307,Z1307⟩,⟨Z2376,Z7236,Z2376,Z2376⟩,Z3236⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4612,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u30 Z1512 30),(R (R Z6644 u44 44) u108 108),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2592 u98 98),(R Z7429 u80 80),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3449⟩,⟨⟨(R Z773 u80 80),Z5135,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,(R Z6999 u98 98),Z1819,Z1819⟩,⟨Z2788,(R Z7542 u104 104),Z2788,Z2788⟩,Z3743⟩,⟨⟨Z1026,(R Z5501 u22 22),Z1026,Z1026⟩,⟨(R Z2032 u56 56),(R Z7110 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2973 121),(R Z7772 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4400,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1378 91),Z6368,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,(R Z7298 u80 80),Z2421,Z2421⟩,Z3280⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨(R u27 Z1571 27),Z6897,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R Z7456 u80 80),Z2644,Z2644⟩,Z3524⟩,⟨⟨Z800,Z5178,Z800,Z800⟩,⟨(R u37 Z1885 37),(R (R Z7021 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2841 120),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3789⟩,⟨⟨Z1140,Z5778,Z1140,Z1140⟩,⟨Z2150,(R (R Z7138 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u85 85),Z6080,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2291 37),Z7167,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),(R (R Z7824 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z485,Z4488,Z485,Z485⟩,⟨(R u27 Z1401 27),Z6480,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7362 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3313⟩,⟨⟨(R u30 Z687 30),Z5072,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R Z1654 u94 94),(R (R Z6936 u80 80) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2682,(R Z7476 u80 80),Z2682,Z2682⟩,Z3632⟩,⟨⟨(R Z930 u66 66),Z5379,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1910 37),(R Z7060 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u57 Z2917 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4292,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u120 Z1240 120),Z6240,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2342,(R Z7197 u80 80),Z2342,Z2342⟩,Z3201⟩,⟨⟨(R u27 Z531 27),Z4560,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z6610 u104 104),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2560,(R (R (R Z7404 u44 44) u80 80) u108 108),Z2560,Z2560⟩,Z3403⟩,⟨⟨Z732,(R Z5096 u22 22),Z732,Z732⟩,⟨Z1765,(R Z6972 u98 98),Z1765,Z1765⟩,⟨(R u101 Z2729 101),Z7506,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3689⟩,⟨⟨Z989,(R Z5461 u22 22),Z989,Z989⟩,⟨(R u37 Z1970 37),(R Z7085 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3888⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),(R Z4358 u22 22),(R (R Z348 u67 67) u72 72),(R (R Z348 u67 67) u72 72)⟩,⟨Z1353,(R Z6328 u80 80),Z1353,Z1353⟩,⟨Z2380,(R Z7257 u104 104),Z2380,Z2380⟩,Z3260⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4628,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z6692,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2604,(R (R Z7444 u80 80) u98 98),Z2604,Z2604⟩,Z3488⟩,⟨⟨(R u8 Z782 8),Z5143,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R (R Z7009 u44 44) u104 104) u108 108),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u120 Z2794 120),(R (R Z7546 u44 44) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3756⟩,⟨⟨(R u68 Z1031 68),Z5550,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u57 Z2080 57),Z7114,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2977 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4124⟩⟩,⟨⟨⟨Z429,Z4420,Z429,Z429⟩,⟨(R u91 Z1382 91),(R (R Z6376 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,(R Z7302 u80 80),Z2432,Z2432⟩,(R u120 Z3292 120)⟩,⟨⟨Z669,Z4708,Z669,Z669⟩,⟨(R u91 Z1585 91),Z6901,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,(R Z7460 u80 80),Z2649,Z2649⟩,Z3564⟩,⟨⟨(R u65 Z866 65),Z5190,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1891 101),Z7032,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2887 120),(R Z7650 u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3799⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z5788,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7144,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z3073 u44 44),(R Z7805 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4244,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1206,Z6094,Z1206,Z1206⟩,⟨(R u101 Z2304 101),Z7174,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,Z7834,Z3158,Z3158⟩⟩,⟨⟨Z497,Z4508,Z497,Z497⟩,⟨(R u91 Z1421 91),(R (R Z6537 u98 98) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),(R Z7373 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3326⟩,⟨⟨(R u30 Z691 30),Z5079,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6940 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2687,(R Z7480 u80 80),Z2687,Z2687⟩,Z3639⟩,⟨⟨(R Z935 u66 66),Z5415,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1914 37),(R Z7068 u80 80),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 Z2931 121),Z7678,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4312,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6294 u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2354,(R Z7205 u98 98),Z2354,Z2354⟩,(R Z3208 u94 94)⟩,⟨⟨(R u91 Z550 91),Z4580,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1496 u94 94),(R Z6620 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2565,(R Z7408 u80 80),Z2565,Z2565⟩,Z3432⟩,⟨⟨Z750,(R Z5101 u22 22),Z750,Z750⟩,⟨Z1787,Z6976,Z1787,Z1787⟩,⟨(R u101 Z2740 101),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3696⟩,⟨⟨(R Z1012 u4 4),(R Z5479 u22 22),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1974 37),Z7089,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4064 u22 22)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z4368 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1357,(R Z6336 u80 80),Z1357,Z1357⟩,⟨Z2388,(R Z7268 u104 104),Z2388,Z2388⟩,Z3265⟩,⟨⟨(R Z640 u5 5),Z4648,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1554 27),Z6887,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2618,(R (R Z7448 u80 80) u98 98),Z2618,Z2618⟩,Z3508⟩,⟨⟨(R u8 Z786 8),Z5156,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u37 Z1873 37),(R Z7013 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2806,(R (R Z7550 u44 44) u108 108),Z2806,Z2806⟩,Z3764⟩,⟨⟨Z1037,Z5716,Z1037,Z1037⟩,⟨(R u121 Z2109 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2981 121),Z7788,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4436,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z6388,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,Z7308,Z2437,Z2437⟩,Z3297⟩,⟨⟨Z673,(R Z4906 u22 22),Z673,Z673⟩,⟨(R u91 Z1592 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,(R (R Z7464 u80 80) u104 104),Z2656,Z2656⟩,Z3574⟩,⟨⟨(R Z904 u22 22),(R Z5215 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1895 101),Z7039,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2894 120),Z7655,(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3814⟩,⟨⟨(R u21 Z1152 21),Z6030,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2193 u44 44),(R Z7148 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3077 u44 44),(R Z7810 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩,Z4172⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25427 ok25427)
