import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34728 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260685) (lf 9445795929609149972560) (lf 90119)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 1071933684510515212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846266603) (lf 120955809267726) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3162439) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849705) (lf 1080962876816883764) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241820755) (lf 1112503468176310308) (lf 6241820755) (lf 6241820755)) (node (lf 16175194349) (lf 9445624763136495632410) (lf 16175194349) (lf 16175194349))) (node (node (lf 33537319477261) (lf 3375485) (lf 33537319477261) (lf 33537319477261)) (node (lf 9150449853405299277976) (lf 6862963506918730334248) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 1153042462899437660) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018101) (lf 9445804910420125663264) (lf 17249018101) (lf 17249018101))) (node (node (lf 1297089473536073756) (lf 11275534376) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8523341855) (lf 9372026952319524274228) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 8117360102938608271372) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 130855843250256) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 131956428636256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695883) (lf 936826793187762190) (lf 1695883) (lf 1695883)) (node (lf 132507057873069) (lf 8707754993589701623822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 151738242203666) (lf 3342673) (lf 151738242203666) (lf 151738242203666)) (node (lf 1466515) (lf 1008923974476496982) (lf 1466515) (lf 1466515)) (node (lf 6510272597) (lf 16577593424) (lf 6510272597) (lf 6510272597)) (node (lf 17248952529) (lf 7305649331493499338784) (lf 17248952529) (lf 17248952529))) (node (node (lf 121508719730829) (lf 11543863340) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 9150449844055423057960) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 8190993956846249820172) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 7305757420083579682852) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235063971) (lf 92369446043676) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 9298276011418640646208) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443613413) (lf 8707800028486463782924) (lf 16443613413) (lf 16443613413)) (node (lf 70926889590849) (lf 8117459201921619902512) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3408169) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 810733705034629148) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448519) (lf 1112497969947000858) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567834702) (lf 87971265249306) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101165808427158) (lf 3457381) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515699) (lf 9297915703657241051164) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 999895882286219312) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 6936768493214165762080) (lf 2056371) (lf 2056371))) (node (node (lf 86440483642843358226989070) (lf 1134992877333479452) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 95509714830349899516968988) (lf 7084360466799689891884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332689952801) (lf 6051252709085342334988) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 8707854084876131860516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229469349) (lf 94569274638376) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728433) (lf 9298240000213807661152) (lf 141300197728433) (lf 141300197728433)) (node (lf 15503777959) (lf 6936669404126758780942) (lf 15503777959) (lf 15503777959)) (node (lf 141304358904033) (lf 8191246184813662093372) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1269899) (lf 3473719) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 1008898685709058088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184725470445649) (lf 936836691409895456) (lf 184725470445649) (lf 184725470445649)) (node (lf 8855513644349823500462) (lf 122056126218266) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618171440365453450) (lf 3375473) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 1062958375723958342) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549861) (lf 8707755003485306273824) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 1080969471201902603) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905906333) (lf 9298276000423524368428) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025113761) (lf 8117306059743079727116) (lf 123710025113761) (lf 123710025113761)) (node (lf 9335178535360133824700) (lf 108864268189756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503581351) (lf 105564793733166) (lf 15503581351) (lf 15503581351)) (node (lf 15369674885) (lf 12013633548) (lf 15369674885) (lf 15369674885)) (node (lf 16711983273) (lf 8781370833098833657870) (lf 16711983273) (lf 16711983273)) (node (lf 9482770506746634698944) (lf 8781641079862801956934) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 9445732885811436437596) (lf 155659)) (node (lf 33538393350157) (lf 139650862661696) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 1153019920293822476) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 140747018862606) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3342663) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8855301943827497320616) (lf 1080969473886650432) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443482325) (lf 999897534573559844) (lf 16443482325) (lf 16443482325)) (node (lf 17248952559) (lf 8781587012478017601562) (lf 17248952559) (lf 17248952559))) (node (node (lf 6241361933) (lf 3539325) (lf 6241361933) (lf 6241361933)) (node (lf 105016045559963) (lf 6862999535715749363752) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364353055) (lf 1112519965682810988) (lf 69825364353055) (lf 69825364353055)) (node (lf 2056315) (lf 114360215797796) (lf 2056315) (lf 2056315))) (node (node (lf 123705863938201) (lf 12483493946) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 9371954898024021098554) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 9445525676248111906828) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 130856648556636) (lf 2105473) (lf 2105473)))) (node (node (node (lf 729663413244969092) (lf 3359007) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130304812884109) (lf 131956697071716) (lf 130304812884109) (lf 130304812884109)) (node (lf 128657491869834) (lf 990890333842407438) (lf 128657491869834) (lf 128657491869834)) (node (lf 139104396091621) (lf 8191291195521168441358) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838725143) (lf 3195229) (lf 5838725143) (lf 5838725143)) (node (lf 4094074917) (lf 1135030261601239136) (lf 4094074917) (lf 4094074917)) (node (lf 189122443133012) (lf 14899634270) (lf 189122443133012) (lf 189122443133012)) (node (lf 9445818464107209818288) (lf 8707601881097975398432) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8117414157133615939724) (lf 15033524320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 1117002670025932840) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161129118) (lf 5903651734897633214476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727731888189) (lf 7674737337554715590692) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 55528088969251) (lf 102265050841116) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228421268288176160) (lf 1080987069293920352) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876133) (lf 8707854071681992327180) (lf 1876133) (lf 1876133)) (node (lf 70926621089889) (lf 8117504237917893689392) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 1008892088639291420) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 1062947928685772826) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 8117288053041151606810) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8855211860285916020764) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 891816092325429308) (lf 16846119067) (lf 16846119067)) (node (lf 9224480056518695862450) (lf 8191147090228696973344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 1116979578335592478) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472891) (lf 7084387488397454164012) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321697) (lf 7305631306099873546252) (lf 6510321697) (lf 6510321697)) (node (lf 141304224719069) (lf 9445732855025110859812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412490009117514285188) (lf 13423149096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 9372081019704308629600) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175128805) (lf 8707556835206096961550) (lf 16175128805) (lf 16175128805)) (node (lf 141304224751841) (lf 8191345264005464424508) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1206988891270258698) (lf 3440955) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 954857689203769388) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329751240) (lf 1062947929088426016) (lf 123159329751240) (lf 123159329751240)) (node (lf 1974385) (lf 7305703371390492999706) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 3539313) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 9298275991627431346204) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 1153030368271532102) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547829) (lf 8191291205416773091360) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 123158725222496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 9371954891426951331886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474209) (lf 9445471633052583362572) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 129754989428796) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288670247) (lf 105565196386356) (lf 3288670247) (lf 3288670247)) (node (lf 125358554284164) (lf 1112485874379390988) (lf 125358554284164) (lf 125358554284164)) (node (lf 16711753897) (lf 6936714440123032567822) (lf 16711753897) (lf 16711753897)) (node (lf 3260675) (lf 9445732873716808532038) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 9445795937305731367006) (lf 548899)) (node (lf 59927477723173) (lf 15302459492) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 1112473779885522958) (lf 876623) (lf 876623)) (node (lf 68727060930605) (lf 8191147080333092323342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 679955) (lf 3260747) (lf 679955) (lf 679955)) (node (lf 1080969475564863656) (lf 131954818351216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839052823) (lf 12013928496) (lf 5839052823) (lf 5839052823)) (node (lf 141303419363505) (lf 8781650062872800903194) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 103914654638235) (lf 3441023) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126003273486450842) (lf 9297969753449839362088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424395685918) (lf 5903597691702104670220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833403) (lf 130852890460196) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008894837821505688) (lf 14362542166) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 1135017070146060352) (lf 12819226783) (lf 12819226783)) (node (lf 1603340847750594596) (lf 7674737324360576057356) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 70927023841345) (lf 140752387571806) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 138553901154406) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 1152999578522771470) (lf 7449747535) (lf 7449747535)) (node (lf 1080994218402152620) (lf 8707854072781503954958) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14429659287) (lf 3342685) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163571364) (lf 1144046256949018736) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869907) (lf 16577839214) (lf 6241869907) (lf 6241869907)) (node (lf 2023669) (lf 103364830920736) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 16912572540) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221912093) (lf 9150593959243499175976) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510338141) (lf 6936669403027247153164) (lf 6510338141) (lf 6510338141)) (node (lf 68727329366109) (lf 8781541981979301953572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 55528894341157) (lf 123155772080156) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 1135039060915486832) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8781650055176219508748) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148659695712) (lf 8191345257408394657840) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 17717067782) (lf 3375413) (lf 17717067782) (lf 17717067782)) (node (lf 131403519221903) (lf 1144000077460652060) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 806234503990509600) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 7674584209669826576410) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957988797898440714) (lf 3260781) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 6862999529118679597084) (lf 1564839) (lf 1564839)) (node (lf 68725718605853) (lf 999902483382517820) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131061) (lf 8117414157129253093408) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282383) (lf 837761894164414504) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 9298023798844391161900) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838161) (lf 8707583855704349605900) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527069) (lf 103365904662576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3154452519) (lf 102266124582956) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 806222408020246540) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175128745) (lf 87970459942926) (lf 16175128745) (lf 16175128745)) (node (lf 141304224555201) (lf 8707863105269526151228) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 94567463469188) (lf 3309885) (lf 94567463469188) (lf 94567463469188)) (node (lf 62126769446957) (lf 1080958478770372652) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1112519960582537248) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202577) (lf 8707655920994969059354) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 963880282023968798) (lf 12416622745) (lf 12416622745)) (node (lf 1008927827197329564) (lf 1062963873282097232) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974951) (lf 8191345248612301635616) (lf 974951) (lf 974951))) (node (node (lf 35736342749213) (lf 1080987063388209219) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 963880283500363828) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 114358605185036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985951) (lf 120959567364166) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736546106338197510) (lf 936847138179645452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117019166727536808) (lf 8191093037137563779086) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3211529) (lf 8191345275000580702288) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 17047289982) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 12013649934) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 8781496933888400261134) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 945853788618670227) (lf 3211601) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417811) (lf 963886878691082324) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 16577511494) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16175177905) (lf 9445804907121590779930) (lf 16175177905) (lf 16175177905))) (node (node (lf 121508719730843) (lf 1245323) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 9150422822457658785832) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162911) (lf 6936615359831718608908) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 8117360116132747804708) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008911880453062808) (lf 16107372656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738222010401) (lf 9371954901322555981888) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876195) (lf 8781541968785162420236) (lf 1876195) (lf 1876195)) (node (lf 70927023743073) (lf 8117414165925346115632) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 138555109113976) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 806234503587856410) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 8781650056275731136526) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 3318163) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675319574692) (lf 6862945485923151052828) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 936845484885434416) (lf 14967087323) (lf 14967087323)) (node (lf 2007219) (lf 122056528871456) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 123155503997024) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 9298275998224501112872) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 8191048000041778364428) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672121417788) (lf 8707800041680603316260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10773348927599370633253) (lf 13423067166) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 141300197744801) (lf 8855464099248444571744) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911075) (lf 9445804899425009385484) (lf 16040911075) (lf 16040911075)) (node (lf 141304359002353) (lf 8781650074967428808752) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 122891) (lf 3522869) (lf 122891) (lf 122891)) (node (lf 1071961176731410598) (lf 1008893188150919198) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 10738393120) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 103364428267546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102814874558611) (lf 3211631) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 8855301932278463594524) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 990900781685899334) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 7852564533) (lf 9445579730438756728864) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014032031887) (lf 1116985074618228776) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 1080973873275338796) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212113) (lf 6493992581253686394892) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345131228) (lf 122057602613296) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503532199) (lf 125355869110316) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 720652909616037900) (lf 581699) (lf 581699)) (node (lf 16712081637) (lf 7674566188674247294990) (lf 16712081637) (lf 16712081637)) (node (lf 141303419248833) (lf 8781587036667273412678) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9961593097067773902854) (lf 3408193) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333661736) (lf 1008901984243941422) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134419) (lf 891811143516471332) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 7674737332057157451802) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51131384569883) (lf 3449251) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 8855401012569777553438) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232471708) (lf 1153035865829670992) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023655) (lf 8707863089876363362336) (lf 2023655) (lf 2023655))) (node (node (lf 1297071879269629980) (lf 1135043454868357240) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4228341791) (lf 9150593965840568942644) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 130851279847436) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 140750776959046) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11879653541) (lf 131953878499386) (lf 11879653541) (lf 11879653541)) (node (lf 118210990497927) (lf 1112510063635562508) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 96766553096206) (lf 7449976939) (lf 7449976939)) (node (lf 3326217) (lf 8707863116264642429008) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 9445804936808404729936) (lf 155655)) (node (lf 33538393350181) (lf 131954281152576) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575865442438) (lf 1071955127001006092) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943843) (lf 122055320911886) (lf 16040943843) (lf 16040943843))) (node (node (lf 927828394254614662) (lf 3211591) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607919) (lf 1135006072345428020) (lf 132504104607919) (lf 132504104607919)) (node (lf 7852499029) (lf 990882084149420068) (lf 7852499029) (lf 7852499029)) (node (lf 141303419363565) (lf 8117504225823265783834) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129505521677) (lf 3391869) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 7084324435803647606824) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 1062971569863491678) (lf 52232909938719) (lf 52232909938719)) (node (lf 16712114361) (lf 96768029491236) (lf 16712114361) (lf 16712114361))) (node (node (lf 106113677910173) (lf 11543969836) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 9298023806540972556346) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 8191147079233580695564) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099733975230) (lf 140751448047696) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204363) (lf 3244315) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 136354475212896) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 936847138313863182) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 8781541969884674048014) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1243039680132513810) (lf 3227993) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1482805) (lf 1117010365533585494) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 14764703795) (lf 8120885333) (lf 8120885333)) (node (lf 17248952497) (lf 7674584212968361459744) (lf 17248952497) (lf 17248952497))) (node (node (lf 846764701413228684) (lf 12483387450) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860085) (lf 9298023796645367906344) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194702) (lf 8707502790911056789516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 8117414159328276348964) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 70922862469153) (lf 9372062987713613070400) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941733) (lf 8781587004781436207116) (lf 1941733) (lf 1941733)) (node (lf 70926889525345) (lf 8191246178216592326704) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 864776900563173404) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966989007) (lf 936833392875012122) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567834670) (lf 6936696432321592819738) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12349284502) (lf 3408231) (lf 12349284502) (lf 12349284502)) (node (lf 1564857) (lf 6641602571436743295004) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 1112511165563125808) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550798358) (lf 864777999202385950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 8264952087519248678956) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 87970325725196) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180253) (lf 8781641061171104284708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517413499013) (lf 95668786282536) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728417) (lf 9372026976508780085344) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143526599) (lf 7305604285601620901902) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358904001) (lf 8707755018878469062716) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1155085) (lf 3522871) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 810742501127651372) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1112503467907874848) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762365821102) (lf 129752707727386) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618172539877081226) (lf 3441009) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 9150666010240467468316) (lf 3825639465) (lf 3825639465)) (node (lf 121510733455517) (lf 1112518863621029958) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549845) (lf 8781541979780278698016) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 1080969473014235200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 9372062976718496792620) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490593) (lf 8191093036038052151308) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872510601273245884) (lf 114361826410556) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8486285992611741450374) (lf 13423198254) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15302557896) (lf 16577036300) (lf 15302557896) (lf 15302557896)) (node (lf 15369576617) (lf 9445453619753585475598) (lf 15369576617) (lf 15369576617)) (node (lf 9482770504547611443392) (lf 9445723866517553774662) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 8781713149551467921500) (lf 286731)) (node (lf 59927477755949) (lf 14228717652) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712329) (lf 1152998479011700748) (lf 1712329) (lf 1712329)) (node (lf 68726792478821) (lf 7305703364793423233038) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 116561655562324) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134155184283858) (lf 1062947929356861476) (lf 134155184283858) (lf 134155184283858)) (node (lf 16175194321) (lf 9445669799132769419290) (lf 16175194321) (lf 16175194321))) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (node (lf 138001394393243) (lf 7084360464600666636328) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 1153057310131617900) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523849851) (lf 120957285662756) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454621) (lf 12886147136) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 7305757406889440149516) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841401) (lf 140752253354076) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 138553766936676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 999877188910473230) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 8707800029585975410702) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893331) (lf 3244381) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 1144037460855996512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 189124053827668) (lf 15839158380) (lf 189124053827668) (lf 189124053827668)) (node (lf 1007733) (lf 8781388857392947822624) (lf 1007733) (lf 1007733))) (node (node (lf 990895282651873420) (lf 16107266160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977645) (lf 1135017068535447592) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918370892693662) (lf 6051225687487578062860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492573) (lf 8117459195324550135844) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29140078370853) (lf 105563585773596) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268019740704) (lf 1117015866312949856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 8781641047976964751372) (lf 16443613413) (lf 16443613413)) (node (lf 70926621089857) (lf 8191291214212866113584) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 891803995751956615) (lf 3244337) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403519221927) (lf 1026906487148806172) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1071955127940530202) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 8707583863400931000346) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673631771) (lf 3178861) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9297933718055750565916) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 1112497972228702268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389599349) (lf 8707655924293503942688) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326811) (lf 1134993976845107230) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 9297996777246626889772) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313297) (lf 7674566187574735667212) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653533) (lf 8781713118765142343716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526037914533249156) (lf 131952670539816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 9298276037806919712880) (lf 141300197630113) (lf 141300197630113)) (node (lf 16711999717) (lf 8781343811501069385742) (lf 16711999717) (lf 16711999717)) (node (lf 141304224751809) (lf 8707854098070271393852) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1206988891270258698) (lf 3522875) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 62125695688745) (lf 963864888458526764) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422773448) (lf 1071944679626792992) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926084202605) (lf 7674638252865355120666) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 33537319477275) (lf 3391859) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 9372062967922403770396) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 1153030364848906310) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443416757) (lf 8707800039481580060704) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 131954818244720) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 7084387492795500675124) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345375905) (lf 96766418878476) (lf 141302345375905) (lf 141302345375905)) (node (lf 115457138711704186634616894) (lf 130854501072956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288670245) (lf 13423247412) (lf 3288670245) (lf 3288670245)) (node (lf 15302557828) (lf 891811141905858572) (lf 15302557828) (lf 15302557828)) (node (lf 1117024664420122824) (lf 7305649321597894688782) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3547567) (lf 8781713137456840015942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817198302440800262) (lf 3178773) (lf 9445804952201567518828) (lf 9518817198302440800262)) (node (lf 59926403915789) (lf 16107765872) (lf 59926403915789) (lf 59926403915789)) (node (lf 647179) (lf 806232303759261710) (lf 647179) (lf 647179)) (node (lf 13429788193594314408036) (lf 8707655914397899292686) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 136352864862328) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 16577331248) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507191877809) (lf 9445732849527552720922) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506840682651) (lf 3473791) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 9371756729744811786280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 6051171644292049518604) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114833147) (lf 6936768495413189017636) (lf 17114833147) (lf 17114833147))) (node (node (lf 8265006124671624773784) (lf 15033630816) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 8855446067257749012544) (lf 17114325167) (lf 17114325167)) (node (lf 1603345245797105700) (lf 8117459182130410602508) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 70927023808625) (lf 130857722298476) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 122887) (lf 3277089) (lf 122887) (lf 122887)) (node (lf 1062952877763625100) (lf 136355548954736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 1153019920428040206) (lf 5436465167) (lf 5436465167)) (node (lf 1135039063399415980) (lf 8781641049076476379150) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10671546515) (lf 3162463) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 6346436651858344083484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255152219) (lf 17181335680) (lf 8255152219) (lf 8255152219)) (node (lf 2056437) (lf 108862389141536) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165851) (lf 17046790270) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 9298167911833444024360) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690051153) (lf 7305604284502109274124) (lf 53332690051153) (lf 53332690051153)) (node (lf 68726792364093) (lf 9445624768634053771300) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10773132750418941878306) (lf 131951865233436) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 141300197744829) (lf 8855446078252865290324) (lf 141300197744829) (lf 141300197744829)) (node (lf 13208400242012121219110) (lf 9445732841830971326476) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 116061638510497148659695680) (lf 8707854091473201627184) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 17717067782) (lf 3391797) (lf 17717067782) (lf 17717067782)) (node (lf 131403384938639) (lf 774706007527227422) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 738678307805233184) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485287) (lf 8117306067439661121562) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 1071960077420576828) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566565) (lf 8191201133424225517600) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326799) (lf 864783491727163403) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 9371810775139363586092) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510223393) (lf 8781370831999322030092) (lf 6510223393) (lf 6510223393)) (node (lf 139104664527037) (lf 108863462883376) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6912548903) (lf 105564659515436) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 1112467182681440268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16711999689) (lf 6493974567954688507918) (lf 16711999689) (lf 16711999689)) (node (lf 141303956250849) (lf 8117504250012521594950) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 94568470126730) (lf 3326269) (lf 94568470126730) (lf 94568470126730)) (node (lf 62126769446953) (lf 1116987275789402156) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698586323) (lf 1153057305031344160) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202545) (lf 8781442897289941483546) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6241361947) (lf 3375481) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 1008916278297755678) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 1112518864292118608) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974935) (lf 8707854082677108604960) (lf 974935) (lf 974935))) (node (node (lf 53328528793629) (lf 1135030260728823904) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 1008916279774150708) (lf 4362592287) (lf 4362592287)) (node (lf 9445746397716005126304) (lf 120955675049996) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358887647) (lf 122059079008326) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11342766245) (lf 105565599039546) (lf 11342766245) (lf 11342766245)) (node (lf 12027736550504384708614) (lf 936825696293617676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664419893416) (lf 8707601871202370748430) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3227913) (lf 8707854109065387671632) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 123159664394326) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328519692063621130) (lf 846775145766289422) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788193594314358828) (lf 7674737325460087685134) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5704687645) (lf 3244369) (lf 5704687645) (lf 5704687645)) (node (lf 1482931) (lf 1008922874964869204) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 13959299123) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347153) (lf 90170691190816) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103914654638221) (lf 10470121500) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 9297996775047603634216) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 7305550241306580729868) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816747) (lf 8191147092427720228900) (lf 17114816747) (lf 17114816747))) (node (node (lf 2617548835) (lf 16644243576) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 9150666030031676768320) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789605) (lf 9445624755439914237964) (lf 15369789605) (lf 15369789605)) (node (lf 70927023743041) (lf 8707709976285125509168) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060967) (lf 139654620758136) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449862223) (lf 12013748250) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 9445732842930482954254) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642887) (lf 3342687) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 7084306414808068325404) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 936845487502917680) (lf 14832853203) (lf 14832853203)) (node (lf 2023651) (lf 129753110380576) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 131951597019248) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 9372062974519473537064) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838175) (lf 8707556834106585333772) (lf 8657838175) (lf 8657838175)) (node (lf 114852565098911132447113276) (lf 8781587017975575740452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95119098552483) (lf 117658348077086) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557171377) (lf 9371972933313251541088) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007367) (lf 6051225688587089690638) (lf 15504007367) (lf 15504007367)) (node (lf 141304359002337) (lf 8781713125362212110384) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 221195) (lf 3359031) (lf 221195) (lf 221195)) (node (lf 1071953480082833550) (lf 774711505085366312) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184725470322766) (lf 16577200160) (lf 184725470322766) (lf 184725470322766)) (node (lf 140203773255855) (lf 108861986488346) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6862900449933387776138) (lf 3260783) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023575) (lf 8265096193911231774748) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 1112510067527876678) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980582645) (lf 7674737335355692335136) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 1134999473395925003) (lf 122606218076303) (lf 122606218076303)) (node (lf 103915996946589) (lf 1117002670294368300) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490653) (lf 6936714439023520940044) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131196) (lf 129754184122416) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745419427) (lf 131952938975276) (lf 11745419427) (lf 11745419427)) (node (lf 680003) (lf 806232303625043980) (lf 680003) (lf 680003)) (node (lf 16175112393) (lf 8117288046444081840142) (lf 16175112393) (lf 16175112393)) (node (lf 9482770506747171700960) (lf 9445669823322025230406) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9961593105863866925062) (lf 3440961) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524526761) (lf 109963243618356) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380739747986) (lf 936838887815667748) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129722499121) (lf 8117459189826991996954) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214830093) (lf 3473785) (lf 2214830093) (lf 2214830093)) (node (lf 12416524441) (lf 9371909846634584522782) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 1153057308252569680) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 8781650066171335786528) (lf 2023639) (lf 2023639))) (node (node (lf 1297089471455674396) (lf 1144052852273938499) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8523341883) (lf 9298167918430513791028) (lf 8523341883) (lf 8523341883)) (node (lf 7181492323) (lf 140746884644876) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824383) (lf 120960238452816) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12416524453) (lf 138550948364346) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575865450695) (lf 999897532962947084) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8255283307) (lf 103363622961166) (lf 8255283307) (lf 8255283307)) (node (lf 3178765) (lf 8781650092559614853200) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286727) (lf 3326221) (lf 8707863122861712195676) (lf 286727)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 1071933685114978316) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 129751902421006) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190347636870) (lf 3227975) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751766697) (lf 109963646271546) (lf 106114751766697) (lf 106114751766697)) (node (lf 761941) (lf 990890335318802468) (lf 761941) (lf 761941)) (node (lf 132507192107217) (lf 8191291202118238208026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 51131384602653) (lf 3416479) (lf 51131384602653) (lf 51131384602653)) (node (lf 11585104751533025091634) (lf 8855211866882985787432) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451359) (lf 1112518865231642718) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249018041) (lf 103365099356196) (lf 17249018041) (lf 17249018041))) (node (node (lf 123705863954589) (lf 11678187566) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 1008916280176803898) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 8707655913298387664908) (lf 15772442787) (lf 15772442787)) (node (lf 9445881518900173848766) (lf 122060555403356) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335435) (lf 3277083) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 138553498501216) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 936826795805245454) (lf 1794187) (lf 1794187)) (node (lf 130307900350637) (lf 9445624756539425865742) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 151738242203676) (lf 3277145) (lf 151738242203676) (lf 151738242203676)) (node (lf 33538930286629) (lf 1080987066072694880) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967255) (lf 14765416540) (lf 8120967255) (lf 8120967255)) (node (lf 16174948529) (lf 8117306070738196004896) (lf 16174948529) (lf 16174948529))) (node (node (lf 990879889489084556) (lf 12886040640) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064438813) (lf 9371810772940340330536) (lf 33539064438813) (lf 33539064438813)) (node (lf 8265145767599913156766) (lf 8781289767206029213708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2072701) (lf 8707709969688055742500) (lf 2072701) (lf 2072701))) (node (node (lf 1017911383462019235) (lf 95667980976156) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241712) (lf 1080980472224153684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676901) (lf 9445669791436188024844) (lf 15906676901) (lf 15906676901)) (node (lf 70926889525313) (lf 8707755012281399296048) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 109961633005596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040730831) (lf 990890334647713818) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 7305631313796454940698) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101165808427158) (lf 3424615) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515687) (lf 6862963500321660567580) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 1112518862144634928) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 7674638256163890004000) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615255) (lf 1008893187278503966) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187757) (lf 8855247897879028072492) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321745) (lf 6493974566855176880140) (lf 6510321745) (lf 6510321745)) (node (lf 139105067049149) (lf 8707863092075386617892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 9298276029010826690656) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 7674539167076483022862) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358772929) (lf 8781541995173441486908) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 147336437276682) (lf 3359035) (lf 147336437276682) (lf 147336437276682)) (node (lf 26941189365801) (lf 864785696656195628) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353737) (lf 990890335050367008) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762097385646) (lf 130852219371546) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 9298239962830412316700) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 1071965574978715718) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549813) (lf 9445624766435030515744) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 1116998270033264704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 9372080991117006307372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345474257) (lf 8707601870102859120652) (lf 141302345474257) (lf 141302345474257)) (node (lf 2089087) (lf 120958896275516) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 131953073193006) (lf 1384489) (lf 1384489)) (node (lf 14228717700) (lf 792710503654096908) (lf 14228717700) (lf 14228717700)) (node (lf 16712081609) (lf 90169483231246) (lf 16712081609) (lf 16712081609)) (node (lf 9482761497348356702400) (lf 8707863110767084290118) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 9445804943405474496604) (lf 286739)) (node (lf 59926672416781) (lf 14362935382) (lf 59926672416781) (lf 59926672416781)) (node (lf 647235) (lf 1153057303689166860) (lf 647235) (lf 647235)) (node (lf 68727060930661) (lf 7674638246268285353998) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 188435) (lf 3195211) (lf 188435) (lf 188435)) (node (lf 1080969475564880044) (lf 117661167190102) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 1071955128611618852) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 8781641055673546145818) (lf 16175194289) (lf 16175194289))) (node (node (lf 51131384569869) (lf 3383707) (lf 51131384569869) (lf 51131384569869)) (node (lf 855787295844221082) (lf 8264952085320225423400) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 1153052358504087662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 122056797306916) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454617) (lf 1638552) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 1008916280579457088) (lf 12819325087) (lf 12819325087)) (node (lf 1603345246266892386) (lf 8117414146134136815628) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 70927023841393) (lf 129757271130206) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1155205) (lf 3178785) (lf 1155205) (lf 1155205)) (node (lf 1062952877965025444) (lf 139653278580836) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 999897533097164814) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 8781587005880947834894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 1117018062114979940) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 16577822828) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 9445471644047699640352) (lf 958563) (lf 958563))) (node (node (lf 990895282853224588) (lf 16107044931) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221977629) (lf 1144024267790204968) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371950412022486253726) (lf 84671790792716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492541) (lf 8191246171619522560036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528357437477) (lf 13423050780) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228420168508112928) (lf 1135030264822464608) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15906676901) (lf 9445723834631716569100) (lf 15906676901) (lf 15906676901)) (node (lf 70926620958785) (lf 8707800048277673082928) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 17717067782) (lf 3309873) (lf 17717067782) (lf 17717067782)) (node (lf 105015240155279) (lf 1080949682677350428) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 1153019921233346586) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 90170288537626) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738724379) (lf 3195245) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466535) (lf 7084333436405832597532) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 990895284127760444) (lf 1810525) (lf 1810525)) (node (lf 8121131109) (lf 8781442900588476366880) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357582479) (lf 1144001176099864606) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 8855301941074556616748) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555735073) (lf 8117288045344570212364) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653501) (lf 9445795905419894161444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526040113556504708) (lf 95669054717996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 9372063014101892137072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023753) (lf 9445426598155821203470) (lf 15504023753) (lf 15504023753)) (node (lf 141304224686305) (lf 8781641074365243818044) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 774704907278172292) (lf 3195197) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446959) (lf 1008900884732313644) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430990) (lf 1071955128343183392) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946257) (lf 8117360110635189665818) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129505521691) (lf 3424627) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 9372080982320913285148) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 999913478498795600) (lf 139103053717661) (lf 139103053717661)) (node (lf 991351) (lf 8781587015776552484896) (lf 991351) (lf 991351))) (node (node (lf 8191210140077751713934) (lf 1080981565829988363) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 9297996781644673400884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564942032) (lf 103363488743436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711701987074490430) (lf 140750105870396) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3825541157) (lf 123157382692916) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 1112497969007476748) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122792) (lf 7674584203072756809742) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3383707) (lf 9445795924111591833670) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 16644636792) (lf 59927477723149) (lf 59927477723149)) (node (lf 745539) (lf 720654013691068430) (lf 745539) (lf 745539)) (node (lf 13429734148749317144620) (lf 7305757407988951777294) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 138551888117884) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 12617932860) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248952557) (lf 8781713113267584204826) (lf 17248952557) (lf 17248952557))) (node (node (lf 103914386186381) (lf 3211649) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 123710025195679) (lf 78074720927756) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599019) (lf 7305703376888051138596) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079196) (lf 15302066276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 9150593972437638709312) (lf 17114325151) (lf 17114325151)) (node (lf 1603345246266892324) (lf 8191246158425383026700) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 70927023808609) (lf 140753327095916) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 188423) (lf 3326241) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 138554572243056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1152999578523328526) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413930598572) (lf 9445723835731228196878) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642899) (lf 3211615) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 6420223628153316507676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869851) (lf 891811144321777712) (lf 6241869851) (lf 6241869851)) (node (lf 2007267) (lf 114359947362336) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 86871620280350) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311901) (lf 9371954888128416448552) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329693) (lf 7674539165976971395084) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 8117504231320823922724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773348923201055662114) (lf 136349911810076) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691323553) (lf 9371954913417183887446) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238163494748198) (lf 8781713105571002810380) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 116061638510497148122693696) (lf 8781641067768174051376) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 2162728) (lf 3424565) (lf 2162728) (lf 2162728)) (node (lf 131404458745999) (lf 864778000074801182) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1112479278651703328) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 8707601877799440515098) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 9371756723147742019612) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 936857586157355078) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389566517) (lf 8707709967489032486944) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 864783491928686632) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557073053) (lf 963880282963492908) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838113) (lf 9445453618654073847820) (lf 8657838113) (lf 8657838113)) (node (lf 139104664395965) (lf 114361021104176) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6912598055) (lf 13423181868) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 806229005090111500) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16711999657) (lf 6936696425724523053070) (lf 16711999657) (lf 16711999657)) (node (lf 141303956250817) (lf 8191291226307494019142) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126824) (lf 1135001674298916908) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 12013830180) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 7305757414586021543962) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537051025421) (lf 3408249) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 1117002669354844190) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520860) (lf 1071971072536854608) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2040055) (lf 8781641058972081029152) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293663) (lf 1117024658312331376) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 1135017069340753972) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564843680) (lf 122055186694156) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358887615) (lf 129755660517446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879653543) (lf 13423296570) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 1112503466565697548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664285675688) (lf 8781388847497343172622) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3260681) (lf 8781641085360360095824) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 891811142040076302) (lf 1794255) (lf 1794255)) (node (lf 132507057873125) (lf 8117459183229922230286) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 151736094523410) (lf 3260753) (lf 151736094523410) (lf 151736094523410)) (node (lf 1532083) (lf 1117009266021957716) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 13960110160) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419347121) (lf 6493992592248802672672) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506840682637) (lf 10604339230) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 9371783751342576058408) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 7674485122781442850828) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816731) (lf 8707655926492527198244) (lf 17114816731) (lf 17114816731))) (node (node (lf 6644080675) (lf 16912679036) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567473) (lf 9298239982621621616704) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676963) (lf 8117504218126684389388) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 9445579739234849751088) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994319) (lf 139654889193596) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 846775146571595802) (lf 6375989263) (lf 6375989263)) (node (lf 62129856897071) (lf 8781713106670514438158) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101165808427158) (lf 3391845) (lf 101165808427158) (lf 101165808427158)) (node (lf 466983) (lf 8855193845887406506012) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 1112503468981616688) (lf 16846135515) (lf 16846135515)) (node (lf 2023635) (lf 130852622024736) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870927) (lf 138548666785916) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570745373) (lf 9372080988917983051816) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338081) (lf 8781343810401557757964) (lf 6510338081) (lf 6510338081)) (node (lf 114852675792886373586534460) (lf 9445669804630327558180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413499043) (lf 123155906297886) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 8855473106447699329120) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911047) (lf 84671925010446) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002305) (lf 7674737350748855124028) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1155211) (lf 3408183) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410574) (lf 810740302104395816) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1513271053890756686) (lf 1112485875721568288) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762366017742) (lf 114359544709146) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043492070650799079562) (lf 3285391) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361316282518) (lf 8855446047466539712540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 999907980940656710) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114389) (lf 8117459193125526880288) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 1134999473396146216) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971885) (lf 8855446056262632734764) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 7305649320498383061004) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345000124) (lf 130853695766576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503515811) (lf 138550008840236) (lf 15503515811) (lf 15503515811)) (node (lf 811075) (lf 720652914179440652) (lf 811075) (lf 811075)) (node (lf 16175112361) (lf 8191075022739054264334) (lf 16175112361) (lf 16175112361)) (node (lf 9482770506747171700928) (lf 8191345269503022563398) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9961593105864873598986) (lf 3522881) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783085) (lf 1008905282778824756) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 936847139790258212) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 8707755000186771390490) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 9372026940224896368670) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 999920075568562268) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 9445732852826087604256) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225564) (lf 10470227996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 9371954894725486215220) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 7305703363693911605260) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 122059750096976) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416589993) (lf 13423345728) (lf 12416589993) (lf 12416589993)) (node (lf 963883583378350214) (lf 1112511163147206668) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235)) (node (lf 3195149) (lf 9445732879214366670928) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3162383) (lf 8781650099156684619868) (lf 548871)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646791) (lf 1152998479011143692) (lf 1646791) (lf 1646791)) (node (lf 1126030764565946594) (lf 130851414065166) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 927837191354310794) (lf 3260743) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 864788446912544936) (lf 1008911879848591424) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804051) (lf 990882085961695268) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 8707800036183045177370) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4093878285) (lf 3441021) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 9371720700947792756776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 1071978769118249054) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315284664) (lf 108862657576996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677893785) (lf 12080840756) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 1135017069743407162) (lf 12953575583) (lf 12953575583)) (node (lf 1053968771944571042) (lf 8781442889593360089100) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9408965512754617893054) (lf 129757136912476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925259) (lf 1112503466699915278) (lf 1925259) (lf 1925259)) (node (lf 139104127639725) (lf 8117504219226196017166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3178845) (lf 2080563219) (lf 2080563219)) (node (lf 3825639461) (lf 1117015863091724384) (lf 3825639461) (lf 3825639461)) (node (lf 8120967253) (lf 16577691740) (lf 8120967253) (lf 8120967253)) (node (lf 141303419117745) (lf 8191093047033168429088) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 990895282853224602) (lf 1638539) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860077) (lf 963880282695057448) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194654) (lf 9445372553860781031436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68727732019293) (lf 8781496945983028166692) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 1144031966519083094) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 8191345237617185357836) (lf 2007269) (lf 2007269)) (node (lf 70926889394241) (lf 8781541988576371720240) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 954848893110747164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027448463) (lf 999897533902471194) (lf 14027448463) (lf 14027448463)) (node (lf 110621361578709332567638062) (lf 7674566195271317061658) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12349341849) (lf 3457383) (lf 12349341849) (lf 12349341849)) (node (lf 1515671) (lf 7084324429206577840156) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1112519961656279088) (lf 14698569883) (lf 14698569883)) (node (lf 1728691) (lf 8117360113933724549152) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 1080950779503951883) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187741) (lf 9297969755648862617644) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838173) (lf 6936696424625011425292) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719085) (lf 8781650068370359042084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113757855906) (lf 105564391079976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 9372063005305799114848) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 8191048001141289992206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751857) (lf 9445624781828193304636) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 147337511018506) (lf 3391803) (lf 147337511018506) (lf 147337511018506)) (node (lf 62125695688749) (lf 109962706747436) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898670280) (lf 999897534305124384) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372022478413690945710) (lf 140747824168986) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 9372026939125384740892) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 1112519963132674118) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547861) (lf 8117504229121800667168) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 1135012668542779456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 9150593962542034059310) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890896033) (lf 8781388846397831544844) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023726687) (lf 122058407919676) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 15302459524) (lf 792710508217499660) (lf 15302459524) (lf 15302459524)) (node (lf 16174882985) (lf 6493992582353198022670) (lf 16174882985) (lf 16174882985)) (node (lf 3162371) (lf 8781650087062056714310) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 8781713150650979549278) (lf 548883)) (node (lf 33538124849165) (lf 15034024032) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 806229005224329230) (lf 745551) (lf 745551)) (node (lf 62129722662957) (lf 8117360104038119899150) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 221203) (lf 3244363) (lf 221203) (lf 221203)) (node (lf 1080969475564880040) (lf 123158725328992) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376054855) (lf 1112519960850972708) (lf 6376054855) (lf 6376054855)) (node (lf 141303419363537) (lf 8707863086577828479002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88521223397517) (lf 3408255) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261234) (lf 9150395800859894513704) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664121374) (lf 5682236762817187397644) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833435) (lf 129753378816036) (lf 8523833435) (lf 8523833435))) (node (node (lf 864779649745649816) (lf 14228324436) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 1117002671636545600) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382426148) (lf 8781496932788888633356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023841377) (lf 130856782774366) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 1062946280693858444) (lf 131956831289446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 999877190588547086) (lf 6376005711) (lf 6376005711)) (node (lf 1135039063399416036) (lf 9445669792535699652622) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893319) (lf 3293533) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 1117024659184746608) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376104027) (lf 15973376110) (lf 6376104027) (lf 6376104027)) (node (lf 111830139851395718072385586) (lf 96767761055776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 16644137080) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 8855446054063609479208) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (node (lf 70926889361469) (lf 8707755005684329529380) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528894308389) (lf 117658213859356) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 1144037464077221984) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 8707863078881247084556) (lf 16443547813) (lf 16443547813)) (node (lf 70926084087873) (lf 8781587024572645507120) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2162694) (lf 3326257) (lf 2162694) (lf 2162694)) (node (lf 131404458762415) (lf 1134992878205894684) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 738678303241830432) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 7305649328194964455450) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590831888008332066826) (lf 3244397) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 8855220867485170778140) (lf 1466519) (lf 1466519)) (node (lf 53332555816989) (lf 1112510066856788028) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131093) (lf 7305757417884556427296) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326807) (lf 837761893560287243) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 9150449846254446313516) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 8191075021639542636556) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224522429) (lf 9445804912619148918820) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113757855876) (lf 98967589650476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545776) (lf 9372081028500401651824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023721) (lf 6051252710184853962766) (lf 15504023721) (lf 15504023721)) (node (lf 141304224686273) (lf 9445723861019995635772) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 85771370446980) (lf 3277117) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695672361) (lf 1026915283241828396) (lf 62125695672361) (lf 62125695672361)) (node (lf 131956429430984) (lf 1071944680231256096) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 8191147086930162090010) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946378253) (lf 3539315) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 9297915704756752678942) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520916) (lf 1112511167710609488) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1040503) (lf 9445669802431304302624) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 1080987063388209163) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 9298023803242437673012) (lf 4362592315) (lf 4362592315)) (node (lf 1013431976714698912) (lf 108861046964236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358985967) (lf 114362497499206) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10920724719606218145828) (lf 131953475846196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12027664488512300269574) (lf 936825693676134412) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080990369708572840) (lf 8117306060842591354894) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3178761) (lf 9445804931310846591046) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 16913072252) (lf 103915728511141) (lf 103915728511141)) (node (lf 876611) (lf 806234502782550030) (lf 876611) (lf 876611)) (node (lf 13429788193594314407980) (lf 8117414147233648443406) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 139651399745662) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 13289021510) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16175177937) (lf 9445795899922336022554) (lf 16175177937) (lf 16175177937))) (node (node (lf 121506572230797) (lf 3277185) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 8264979106917989695528) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 6493893502061884063756) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 7674638258362913259556) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453079192) (lf 15436284006) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 9298167925027583557696) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 8707754992490189996044) (lf 15906676963) (lf 15906676963)) (node (lf 70927023808577) (lf 7305757426680649449520) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 806232304564568090) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399366828) (lf 8707863079980758712334) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10671546503) (lf 3277151) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 6641584557038233780252) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 1112497971423395888) (lf 6376087579) (lf 6376087579)) (node (lf 2007251) (lf 120957017227296) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 105563317952576) (lf 34636831121423) (lf 34636831121423)) (node (lf 33538661785629) (lf 9372026945722454507560) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051105) (lf 8117261023746805940236) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658288700) (lf 8191291207615796346916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10773348927599370608674) (lf 138548935098396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197744817) (lf 9372026971011221946454) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012120989734) (lf 9445795892225754628108) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 141304359002361) (lf 8707863098672456384560) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 106507) (lf 3473717) (lf 106507) (lf 106507)) (node (lf 855780697969049742) (lf 109961767223326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756686) (lf 12013797408) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203773452495) (lf 96767358402586) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120407194837147) (lf 3162479) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 7084387479601361141788) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 1112503470458011718) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 7852564565) (lf 8781496943784004911136) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421577519247) (lf 1116985074618007563) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 1008916279237279788) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010214945) (lf 90169349013516) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104127525053) (lf 120958090969136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745435815) (lf 123156845821996) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 1112473779751305228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15503794345) (lf 7305631307199385174030) (lf 15503794345) (lf 15503794345)) (node (lf 141303956119745) (lf 8707800060372300988486) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 43433863667727) (lf 3375425) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124835161333678124) (lf 1144008873553674284) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698602707) (lf 846775147242684452) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186193) (lf 8117414153830718210074) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 51129237069837) (lf 3424633) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 8486466131094915432478) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616763703452) (lf 1112519963803762768) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089207) (lf 9445723845626832846880) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293661) (lf 1135039056821846128) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341807) (lf 8855446060660679245876) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214430625952) (lf 129751768203276) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358756543) (lf 130855172161606) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 101716705222821) (lf 123157785346106) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023060679) (lf 990890333708189708) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 9445471634152094990350) (lf 1925227) (lf 1925227)) (node (lf 3293449) (lf 9445723872015111913552) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 125359358771296) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 1112497969141694478) (lf 1925327) (lf 1925327)) (node (lf 139104396091627) (lf 8191246159524894654478) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 151738242007058) (lf 3293521) (lf 151738242007058) (lf 151738242007058)) (node (lf 1466531) (lf 1135023664531472468) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 13959618640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057660081) (lf 6936714450018637217824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121508719763613) (lf 11275427880) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 8265006128515753967656) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 8117206980551277395980) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816699) (lf 8781442902787499622436) (lf 17114816699) (lf 17114816699))) (node (node (lf 11208532131) (lf 17046896766) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 9372026958916594040896) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 8191291194421656813580) (lf 15369789605) (lf 15369789605)) (node (lf 70926889590897) (lf 7674737344151785357360) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 61027123601455) (lf 774704908015599644) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449731087) (lf 891811142845382682) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574767) (lf 9445795893325266255886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10738671766) (lf 3424613) (lf 10738671766) (lf 10738671766)) (node (lf 93696104730989123072213014) (lf 9150341751067296202780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 999895880608145456) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 140748226822176) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 864776899690758172) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 6862999537914772619308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 9445426597056309575692) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 8191345250811324891172) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552453) (lf 139648580960286) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557105825) (lf 9150666047623862812768) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911015) (lf 6493947546356924235790) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969585) (lf 8117459208518689669180) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1171595) (lf 3424567) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 109962438311976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271053890756686) (lf 891811143248035872) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762366017710) (lf 120956614574106) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618172539944263818) (lf 3309935) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515577) (lf 9150593952646429409308) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 1112511167039520838) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114357) (lf 8191246169420499304480) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 1008911878976176192) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971869) (lf 9371954890327439704108) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 7674584201973245181964) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513899808129212) (lf 140749300564016) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745419399) (lf 139649520484396) (lf 11745419399) (lf 11745419399)) (node (lf 15369674953) (lf 806234502648332300) (lf 15369674953) (lf 15369674953)) (node (lf 16711983305) (lf 8707583856803861233678) (lf 16711983305) (lf 16711983305)) (node (lf 9482770506747171569856) (lf 8707854103567829532742) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 96217938911367) (lf 3547567) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849709) (lf 1026919681288339508) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241820755) (lf 936838890433151012) (lf 6241820755) (lf 6241820755)) (node (lf 13577380161132323012656) (lf 8781541976481743814682) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 6641602578033813061672) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1071977669606621276) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872528070710259515448) (lf 8781713116566119088160) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1297089473536073758) (lf 10604445726) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8523341871) (lf 9298239976024551850036) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 7674638245168773726220) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 129756331606096) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 828759099802173604) (lf 123158187999296) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035941177416278150) (lf 1112518859728715788) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726115) (lf 114358739402766) (lf 15906726115) (lf 15906726115)) (node (lf 3244301) (lf 8781713142954398154832) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p34728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ae2ae84f4925300cc493c06712471ff4490c8ff123b1fc40274895912a106a48cc067121711643e0c80510ea2282383c6f50e0d109603387ff061b01440b4c8f10fe5032e0658931061a05a40b783590f820f4a186c30d02d205bc212890b0f8324640b4816f0f7a1f0454e44259232032c212892b128124660658931061a05a40b787d1121742fc48e430d82d205bc867890b123605cc18689291232156c17b89229217433c0b480cb121605bc3e0893106b21ef41e9490b82d2032c84289308f8310942108529126e148a3ddc977121505d647f88cc82d305a448c41718dea410a0b4d0d902d2032c0b7806100ba05c43dd87c112ce05d44a147c19ebe032c21284210f82433c29689330f2e1bec48c892f215e24c23e0c94d12961e5c4a486f5215e24623ddc1711ebe05a421284210a52433c4a289430f3a25320b8c169084a108449c816f00c2017454e81710ab604920b4c919019605bc490909d02d224c43dd90aa82d305bc490909d019605a43dd855f219e252a0b4c0cb12623d7c37b90af02d2428c4974175a19e42ac2ac830d024a24fa0b4c0cb02de018402f89270f721f044b3897302ea24f40b4894a924f05bc4af909d019624c449390ab82de42ac2bb495f9ebe1554858895ea15f0bfc82149398a522a7249bc06100be0e1c05c8162926b24e449a8936924342c449245e587121f0c1ea40cb92322a742f280cb02de248254ec16f00c2017c0b290d092430bdc49080c0925713d41864921804a005c00e842101622a722f2c0cb02de249485790dd123202b406040cb8196179449240cb9232032c0b7892112470f5416980c092430bdc48c40cb8bca032c492430d80c2017486a8d2f060f040c73640cb8fae1f643e2878921be05bc030805d123a24cc495892f219a433c37783810e161b2c2ad876b1216243c48689051202219c4908129061a246c4918329052a032c1834921862a1cdc39a861112420d541a2891b124603b4870c295060d437e2f2816f00c2017c492838702c602b448c50dd80c2017c86dc2c70586058a85fc06100be42fa2f2c5e5123a246486cc06102de017c056816321af0b0c06050d581d203b46c050d390ee432e486890a8bcb17941cb816f00c20174097812502e1249e23289268bcb432c2ad8f5f0f4a1e84495892f0bca249a865d0cb21a32474867c06100be433473781311c214336030805f026604e46df50cb82de018402f909d02ca156c7af87911265432625b813f019d431e16983d4a18b1fec861c8fd103e430604780cea17f0e1c1ea82c702c542f606790bba05e1fea85cc0b9216f11c424d50b5910a23c440550b3916623f444b50b182de01840128017003a108402f90af02ca14841ca8163153a2462857c91d02ea24a242ac8f910a921964868864926b05d449a50ad8722095a855c4eb02e3246c0b8891c8b2f165c36450a98cfa19e43398ffe8c531b843148758a14f1afc3ae50a58726198284dc10b1a6d21661c7909a8fd71fac42c50a3924a1eac49550a18dee1c4c3bf417182e22492842c4eb0316421284fc29b06a60bb437282b4a10b018402e908492ef2434479496392ee1e843cf896292ef25dc3d58966a13b018402f851b02c9426e030829d0e3e0c4a84ccd431ae603b4696509790f623de47c88f6a12b1b843ae42b985360ae2186c061053a0c32849c7130eb5424614d82ed0569423e42988f482d302b41ca816282cb05941698168a11b05ec845c7fd211323fc41750878dca1d7243ec7eb10f90c361c1830c918f239c4634853920a214a42dc71f0f051fb63f6885b057d239647388e4a10b0d6409450838dd20ada159c29b05650ade14d82b6a103047c3ad507f9eb6084c6b5507d842a3d42534c70d060b0a54182425d8e261e0212dc25b05a20972253ca73094e29a20f1c19f03c541ee46e88188ec712fc06e42b185360ac23afc7630d661d7a83ccabb16160c8458a5077853a1c64188507585d20b945855039853a0c321ebc6e30ec10eae1b883ab057e40e443b40c78d661afc24540bf818e0b1c05f43d387ae0b0c1e9507397322f0c3d58bc697972e6c5e58791179941c608e802d00dd0f1e015905c876f0f1c1db82dc80e30174113802b00e141be16883cea0db00b41f34845908a23e442f506b80ba00b4038506985ea0bec0cb4aa3843201c2550c7730abe198c2118522953b02b40558525084a00a254cca99153a2a8c2508aa695332a6455084a315352a6625284a71531419e02f8084a0cb02e4290839509321afc3c15063840a019c830c27520bf1ff447f8848a0bb0174038505b9002416646e88aca0af17f421450558d3e11b241ec8b91079414e26086c8a0a3090403d504f888e11aa826c4c5085140a68148066a0971114345846aa0931ccc30c406780ae019a823c1eb208b00e402850438db61c1a03dc05900f5410617b83d4910323f4440503f906e23fc3f8503d8cde185281dc2bf10a240e6486885aa06f00fc03d5035888a11aa812c3950e264092819c7fb206323f4403502f91fa207a816c82111fe2022815c8d31172200a814c1b50ffe20e64788838a04f111c04250258dee146c3dd8782a047113c33250218df2076416e501f88a6022280ec1e10b8d406e170829303620cac15550198162126280bc1fd03ea0b7280ac5790b6506fe0dd81bf0051) (ReplayFast.packedGroup 6 0x1a3c74050c3a1561db47228eb3223204bc8a4839b078e10ac2098411081e430c878861708763fac884914b8a5e150c236868f1fd945261cd83c708223f547eb8617119a23fc417853d02f94466759839b21560f1c88c514784ee212447f88cd224943ce0f58d5c9c8b017c21590ab228e03947228ecf00de0054073808302b639d2722d14721e603c407e8e44a28f3d848558411078e43cc097815b1d660e6c8a391411cf9451e1e38411224a430e209840f2186232a879d0ab078e43cc1cd9118878f0804101820b078e3cba88cc42b0822449402f9119119943ce02f876d08563b6c77090f30416233404388ff046e212413b839d1dca451635091398abe11b2855d0ab220a3b3c07d8d8aa20b041c07e8d48a157104c20891051f86362c10690aaa20b104489d91390736441409791451b2e450630b91411199451689d91390736104c03491438ffa450647f913f905e05e2882d13b220944f646e886ea277082c1048d96a20b44e41cd8d6f21ca441289cc41321e6428c6a4510190ea20123b6c76d086637f2673c12f19cd43e620991008edb1db421790f902a63dca87cc76d025e444421790f91f823f0c767815b1cea104430b88cb11fa207c07390c18826103c86051378d121dbc331513591ba20ca884c17d221220ba899c84904ed433620990cd1add44c647f88a8a1f31db4888841121f2449630b8f74a21323fc41090c0a1f304bc46688ff105e3acc876c39b01fa05e2873c0150042440a673c55302f91db62198431222210bc2158411081e43b43b68e231c42387c7128e1522261dcc30b8e1d11a223744568ce71bae158c29484c51b8603e42a284d899cf103c884476d88624444876842f0856104402f876d1f823f1c7e18fc5199643e430b911311a23efc46e88ad21ce3b3c2b18ce6a1cf103c2a68ceb81fe1362673c5290a4e13040418a318082126a3b6d0e7085e1db46738f728edb10c4217911121da449402f842b08223fbc7f68ceb0ebe185c4668087146a23fc11b864d0ca221245188a3d04ee09d40e985b706ea1db446288f91221339e218911121ce017c21585632252020c0438043008208dc67387730a5244be293912d898244ae37d849a99cf104c208840f19ce3fac67283b90c2e065446588cd119e039408788fd11fe23c473f881f1092205c047809d04ee0c5c06851299eea43946b751258856447489091252226449e7f290e51b2944967f690e51b3544867f590e51b31447602f90f7002a020a873c42f1d66439c87888cd11fe226487fc55308c1439e759911121da1044207911d21fe185c46888dd115a439c8848fe2a1cf104488890ff0c2e448421590e70ee614a42119124a1ff3f7c2a690fea24b0e6c21588cd11fe2124891c277046e1a2433151098a9a4422873d111082214bc87f8617119a23fc87350ffa1fe3f7a890c4310822103c7f58fe10c2e1534082911f91a2416426c511d9d6610c488890ed1ef210ac25c839b00be104488a87710ee63fac30b88cd11a223fc46e884910de09dc13c823703ca07ac0448f31002a0084214911d054603f41a0511d8396166c303511b897214a288cc8ff1092445e13b8237010d444e25c87732225445625c91138ab614a2888cf61221f082c7ba510d8aae1182885c6e30eb5442608284d8a20f00b42d483e6a1db10448768617119a23fc44c90fca1db10cc2158e211f86017c1ce910521da020c00a90f71fbe152c87f50ed9f860e74876878904c60f4c770855713fd441602f8fc304c610ac6cb90ef11fe212413b8279046e0794044801f002a00840f580671e5e200c45c88712206039408680f51fbe1d8c73e510386820a8c11881c4a1fb154423050ed9f8610bc7f2878904c6104c29790ff1fbe157487e83d31dc2234c87688b91b2e200c880c10100d143fe7e1810b081e136445688dd113a118287ec52f0822185c7e18789085e43c413184130aba43cc1e990ed1b2e0404034880521f721d44508460a1db0e7420890fd21f600ac87650fd89d6281a87dc4331c42017c03750f99f8e1dcc7e250f188223f948788fc0a1ef017c87ac11d00dd43ce2088ee11d9e43c61058616a1df1ff446684110c2e019c6cb50ed8746155c33e90e711fe233430b8f2f03d643ae230827921d325d444f50e791321182872c411217d438e37d86f70a59437e37d86f70a4543763468660a1b3047c0cc47038e061b22722c15302b63912862c0e9218a258a412c8dd104943563b98528a1a3069c11750cf83c20962866c8d31172200c03250bfa10a019a858c733042a0434855c617214740ac03443c9928622ba1dcc3b907920b7284ec2a1053e00a2842d02b0c2d410e0f581b2953b15142a98ef092f315146d349778b7a101c1ff4975917221324b9c1530a49259e45088b108b2103c26b496592ca259c29c85452011259e4b28ff70a623ff24b2c53b0aa2151c7f8496380ae03ec032495f829a054416e494d83a640524a5c54d08c125260358945a05618524a1c8b911a5250601783e88a570bec06245278a561074293464f883e108c29246498c9e1924214493f816a126242dc6f7071e216a3c1c6f70f0524f61a787190eb518fe38586ef0f1a18fc3b449398d1e11b249bc96312ca25e43d289749267013c403c80711fa1fba498c6a108d924be6a280f71d8d05b616382c302d9)) (q (ReplayFast.packedGroup 6 0x39ee0eb82589463017c8718525010611c4518430f853a0c3a671c6a108cd206640c8f6e99b7207c47e882c90333b7c03b842b086610c4217881922a23a0473d915500ba1c940a980870106010c0208cdb0e66338c6708feb1dba3fb266dc15319b2336c7f08fe31dbb0ee412a85630ee61f7c0cb82ff05b93a067ee87331fc939ee03b843310324544740812f02b63dd43998edd1cf603ac2a990aa9d0301dc40c91551dc63b847ef839b0a9a0414740894a9dc710c421587331fc23f8c76e87730736430c73d84c50a5203f477150c39dba0e6c2188fe10ee6098c21580eb1dc614a429384c11dba336c24d8553058e0b4c05883cd150d206621784331dbe017403b872504c6206408e892b1c3e430c87b492b897224aa40cc819229142ae85590fb10693b8e29784611d0306044508c1f90ea20d240cc431086601dc392842b097220647108c1f1c461cb48944819886201dc3928819025e056c0af910508563b8c8b08ee522ba3a028b1d15f0851458625c855b0ee613bc29190b78df642da8afc6050c061b22771cee31cfe45761cd915b81d645668609111903e23f44168178903301dc3928edf22222064882c72d1ee920662159105085610c425c805d1fde3b8c2ad839b09ea13bc072811708fa39fc047809f102e206447888dd10961fd413b82370112453e018804e9dbf01dc20984111dbe453c7b890b11ee9455e0a99146a2ab1cb43978fdea2a7017c04351519c421ccc70e514f9b2e1ccc6c950ab873605f276fc0771dbe42ac7b79149885e3dca855d13b0e4a104c20784b90aba13d427780e5022611f48558d91229e39e2855c4b9227610ac2098433086245247108d1b1c46370c39680691c4a1fec8a388fd025e42aa8a4c4312276104c20791490e5a365c73e914f80d2023c3fd87ff11fa23c440f8817229d452621581530972104c207914900d21fec3ff88fd11e2207c40b91532226454474051538826103c73f9151811e453e0688323014545361dc82dd0e0a1f9288cc015004244628a4cd9b228e366288cc231039144168898f789dbf44ec8828edf1b223b6c7ea90f902020e6c877c7fd11fe20bc8774edfa27610ac219842f1dbe387c6ca839b00be43e408088030ffa22e447f884d105e09dc11b8087221f04bc0bc51059ede44ec131842b086610c488291491c423b846cb8feb073643e43fe88ff105e44648878557229704bc0be5149886610c425c80770e4a10ac3969119183e388c894ce250ab64496889877309de42e42915119a20a10c489d80770e4a10ac02f8eb322320e6c87c88030ffa22e447f884d105e09dc11b8ce7010d446625c8d9b1b32156c88990f109e9443e88983d30462274a878c15b024543368498fd908763f52849c431085e3f9a5a6c65104622d3203bc0771ec12486047809c8edb12e488990930a5101de8878076878f159c2344077a19a0f1c2079129229210f488c807721e224847ee4077a19a1db4215856108da4334894876d078e452488c843f22961a3c3af89dd00ba098c208822d005601bc072810f224a232c46688fd11fe207c424914d00ee430472d514d84ee0e747bc514b8822103c7f58fe10c2e24860858920a2330174131811d22314526208840f1c42185c46888dd115a41c48a48e1c8edb44a4866876d0822103c7eb861711a2237445690711fa645260858fbca0e3017483851478ac643523bec77d0a5144fe3b9866289cb139421451278db61d82866d0cd01fa3aca890c6e30d91442638c830ea19b443c759839b078e1db42158411219a3dd47b78617119a23fc4178dfd087e01dc7bb817d0a5e11b434785551ef143361cd90cca1df14f40c050cd8822451a855c81f2181428e7f4843b1fdd3f0e58d8317162121b646686168f6b14d426c45098826428a1e3c05f04c621b43da83c70a1221b47e18411215604bc0a38e7521824444413861710ea2352855c05f08561044207911d01063efc00a905d0402185c490c8d111ba22b47de43c790da017c13187b50eda21b41e3850908561044490812f02a6051c7b790ab21e2185c21d8e7d1fd6430440f88fd108e43347f6856b127142ae284886d0eda0f1c490812f02a6051c7b788cd11fe212485590cd80be1e241ce8277046e409c00a90f700de1d7c0c18a06a157232c47e881f085642ac21d90c122123a042b5846ca15710ac855492190da0f1c02f842b0822020c0188921224942ae7f48fc78ad624c2490c92111993ef624284da90db21b47e18d8b1c8b0834872486d8a12391443681471f7a041c6994fbd81ea35ba436c5090eda44ec7228fbd01ca42ac02f8263085643bc436808711fe159c11b88491f8e0652855d13b00be10ac0a990ef11fe21247de8561010e065411b8fc7872e09da7decfd721ca3642722d13b08224334892486da24e10ec890823113b62774347875e8a13017c3b6826308223914855886d1f823f0c7678fbd2222185c46688d111fe23744178915115a14243dac0e52231142621d8fc5227e3f1c1d185430f6a14240be513f8856103c347846d0a5e159426c8fbe90db42ac131886d01ca017c88cc06f218701cc015822c90db1db485583c71c8a017c2158411081e3acc1cd9119025e4524861913f11fe233443688a921e2185c19f843b1cfa0c0c7f5914b09b23f7c08b84bf00de006407051099cfe) (q (ReplayFast.packedGroup 6 0x104445684c515920fcc30b88cd11a223fc46e884910de0cfc18180e3003e44ec80f43f3885a10dc02e842b115a1314564839b04161044206872d0e6620647fb852f0ee600e42968e81091a06040f2882f106a23fc43a8689119a2224501861507e61f5c2c485b10bd92b261cd820b085610447fa87330c2e233446888ff11ba21244378277067e08dc1818089003e038a456c42b041610dc2168411081e3e04456842d086e3e04093872d0e663fdc34489b2903310b4399872d1fee1c9440c48ad8c2e233446888ff11ba21244568f7b09b2153c7c1852f07361dcc29484232245245601081c89033098c215868922911426105809300ee10b42088ee70e66185c46888dd115a01dc21680931dce042c03b842d01263b9c2078fbc848f024c03b8435085a104c2088247052b3fc46cf90b11ff1091e0498077087210b42098411048e347471390b11c55091e03b842d012620641cd842b052a01dc2168093103210441058247025e056c28487330c2e232c46988fd1172207c40191248a1336742848e82848f01dc21680931032082c611839b04c608c4123891507a61d7c5a8872d0e663fda48ac12d158e1f64564424784c610b421b8819122a10ac8a9823104aa082c611839b169a04a426290d5048d308e08081051b392d3656383cd05ee28fa48ac41308223fd48588da29033104c2088eeb1dce42c46a5409380ee024c40c826307a60e6c422c0bf131520662168eb4812701dc0498435085a156c77480fd085a10d42ad8ee90a5e0e6c01c8181106623743d9c7f5009d1b860758d34893708dc0979152812701dc24d80930ca710b421c8dfe8127206404982e3885a3dfa049c2e30856104410580930736194c30b88cd11fe20bc42490ed222d194e216872d1f05024e10582e304c60f4c21b842d085610447778eed0e5a0e7430b88cb119a234447e88ff11ba207c424891510de194c097815b1c8e10b4630827904ee03c404946538972017429487650f661bf425c852904f2079421486490ca62e742f686e10ed90b8e21c842d082221141718d1d1c563764717820d0e5a421487c4845886a10b42088d9f1ffa3fe4106872d210a43c2171c42d085612e4422839b048e0a566d0820921f2200c45c884d04ee08dc8a9812f02b614247434247873610b4208820b169a04bc0ad8c230e5a185c46588cd11a2234c47e88ff11ba22e440f884910de200c87c827904ee2fcc69a80eb0127074421b84390826103c19f8341052a0b8c1bb80cf0126091a611cda50a123a2a5a6c20b0736098c21b842d085610448a98529046e2d343968617119a23fc8994b4d87a62d34801484588223bac7778d4b04161cb430b88d31172200c083841300d1126e03b842d09363dfa284c0eb073608248a190f8848f0afc4228246893701dc21b8439086a10b421584110416126c30b88cb11a223f446e881f10de142402e9159184e308c7148e2d1bb212e4889839b025e03f4860833f1b8a0c0c08b80e109ea025c3a49162a2b310441058617119a23fc424882f086a10b48ac8ee901fa0e6c215910f0736445e02e9116a2b310441058617119a23fc424882f119623f440f8437085a10ac8ac915b222643b609790eca2e30e6c0bc515b873610ac13b823722e204bc0ad915b1d1145c602e8086a2b310dc216842b1dda444c097815b1c8e03c486045098822082c24d861711a622e44018077087210b487885091a3a43e46ec50f1886a10b46cf90f91dd1142603b820b0822126c30b88d31172200c878842d0856444c0ad850921f235c2892d0f91a6a03ac86045099a96391c07a8508a1e310dc2168eed21f2368a24dc077086e10e421a842d08561c9489290f10e4a01dc24d8819886a10b47be449b886e10b421584b9103213d42778eed01ca045c1cd8e890972098c2159159025e00b42448487093543c63928077086e10e421a842d085643c4892cc271c5238b425c9124a1e301dc392820b086e10d4216842b0826103c02f90f11ff6367c6768cef1dd20e6c87c88031172213413b823722a604bc87d84bf218a3a12878c42b097213d440c8da308563bb41cd90f9100622e44268277046e43c48a951498ee645228b7cedd00a545b646e87f4a2d7121426b5169940611944fe51678266459629e817aa2c3135c8aed131113145562c4847d07d5454646688ff113145263f087db05f20f340b082550a52108c331513b846e09da40cd11302be458203bcf6100ee206489d49398abe24e289dcf710e663dd2877c2f7079a3b8616980c29dbb1fc440ac8ff10293a061cd90ee8fe723c43f9805495130b4c1e648199dba017440c807704c63a042b3856507a644ec5448ee0a27715942b3805d0e5a3b94544c39b005a01bc27483e508ca02fc5444e81903210ac74050ef80aa09e43f988f11095428e244848722bd3b767ba913b1dba206403b84130e5a428c2b385651dca366c7f4839b020243bc03450a380ee206476e90a2a253200489a8180a1471cb4215846d0d1610ac23686a12145441601783eaa1f713bc24490b9890e458a49ac6fb2171126e8718525093602c405a8934a1871a2c23350ab8a461bec05c849a926b05bc87185250a52126c3b88777058e0b3c05d86c9079a24d4214858500513fb620583c69dc723c440b4edf811e034276ec42b10321564740c40b08d1) (ReplayFast.packedGroup 6 0x223c20d488b911a106a430c8930835217e445841a857f218415f485d90be0afa3f4c85d057d004e3f480128fcf1f9c009514d821e01ba81bc43900b240da857c6f5215d18fe1bf863e927f11e449f425d8dee09723b1c0610ec541d61759074a0cb1bdc83240df80c2037a06dc06101b5038603080e081c70184071408180be020280fc05f203d022602f80888eff1bdc3bf4313853a0c4a188c29d06211e1e37b87868f031bdc3c040dd80c20372039c05d00e501b602e806c8f0b1bdc3c240998542026215ac29b0569407637c901c8b8f1be42e3501b8db2406a0d2c29f0349020e02f8082a04f017c813406f80ba01ba80cc6fb2031125e37d8496893f1bec24f44998df6126224ec6fb093902162298084916f237445b50bd80ae03bc04790bd00d545262dd86c8a28700bc24491418b5e0faa89dc44b0851433625e90cc902f23c440b809ea2671074278512f84920b7246fc8b911bd449e2cc85a70d9144963b3864692e7114425c855d12e5448e22982510cc1447e01f891ca1eb017487a51198bf2191a88bc44f09721574292510f9142440e02787f990ea1fe2402c80510ea228422d50f984263c12878c56508d943b639984d8a1cf15240c041cf83f60b720e3c1cf0036071a042c05f0086094c04250d582ae0b72866c4bb0d9142268668435086e3fea82fc4c31c853b7e3af8a069c8f0f2430c46e19c8e04043704e479a9603d47234e8185523cea431c2bf10fe218a721c7e1224e1f8a410c8ff104120ce8b68832915342244544e2b8bea17cc2be85c69a5320bc0c047018e021f92456c05f098a056c4564cf999f2351c69880ed1b1933e667c80e9020639da67cced101ee390a630c7f10ffb23fc3fe4c27999a333c16e4c2387463db25a6c0bf133123ae01c804e91a708347b448cd805e0f9a462c4b909e122b606e801f010521be38e878290db1ccc30b484fa0be09e2426cb3916661e5459e481f890a027a14ac387052a05aa40cc819020203ac0828d369033206408680f91a5120666a680f51c910b8e208840f0e660b8a329c54f09b10a5616383cc80ef12e403b409391fe1c944364087903e027c47e881280ef048c27a406980ee10b47b180770ca6024c03b8435085a0a5403b8435085a3df403b842d086e3e0440c8077085a234c02f8069012610ac0438237223a104413b884911fe23347bf86170e5a1ccc4268ff69033017c049842b0106021c12a8077085a01040218818909b017c04180410ac61dcc897915690330e741cb8ca11f06327416e85630ee61a2438287e2882723e44624069812601dc21a842d00d20a560a98f7c80d301dc0498819086a10b40348295081b041c0858d9c852b0a5420681071b3d1036426842b0972444c209840c909b041c6d0441391a610ac208872d0c2e439446a841309e721d4427441381ca234c02f8277046e022400f80dd01e234d2206c1071b490a5619a839d11a610ac2068295082643940868ff2882736746d280f922ae131469a440d9b3e43947fc42958856444c6d290e5200101a614a8077085a024c469843509e601a47f88d9f1ff21ccc872406980ee024c14a84f3085a2064469805f04c610ac209840d19e233cc7f98da100d2200c45c884d10e209dc13c823703ca07ac0448f39002a0084021804122061cbc80083b91699103603b8093052a13cc21688d300be098c215841110de10b420644f3885a2064469805f086a10ac20984f31b3e33b46778ff921ca01a4392872d10063ff445c8569109a09dc11b80890086010434483b90fc21dd48a644f3885a2064469805f04c610ac209855d0972444c87184f319e23684034880311722134438827704f208dc0f281eb01123ce400a8021115a440a279c42d11a6017c131842b082213cc437d0e50c2e233446888ff11ba2124437827704f208dc0f281eb0112439c6af44f3885a017c21587250e5a33e487d429580ee024c02f8819085a234c27984350826104414a80770126017c40c842d11a613cc1ce8397169a3dfc0498077085a10ac8728da50ac61dcc8ab84c311d61d8436d86890fc52d36216872518461ccc5a69000984710b47fb8b4d8ac61dcc475c6890fc1234e1058f7e89e70e7421a842d0826234c6cf8ff91ffa43942b480690e4a0c743fd87ff11fa23c440f881711d63a1408984bf09e61d8c23e8ac98116027a475c413081e3b7a469c39d085a10ac2ae84b92226438c8008da519f24394456c72521f5206621b842d1b46041c208842d086e3ffc1058da3085610d47fd815300ce200c45c88d30c2a16243ff88f1102e1fec47e881f109a439420990b11fea017c131881904ee09e411b81e503d6022488c8f3a906b11c43644819886e10b4209840f063a0cbc76f8e8902261d8c045809c8a131c1416e42e3a23e185a049c077085a024c7b1424791d61aba049c077087210d4216842b0822024c12382e31fe23fe47148ee90e660414105839b0c2e233446888ff11ba20bc424886f06820a8c887839b00ba09dc13c823703ca07ac0448f37002a00841f9c5a903950b8e03b82e3048e024c03b8439085a1044105850907360fcc09788191c4e1ccc082914090330fcc216815b103203ac0828e8290330fcc097820b085a10442068617119a23fc4179170881b1ccc7bd43f3887210b407e8dff0736082c02e8437085a)))) (q (q (ReplayFast.packedGroup 6 0xe3406e5051887e4142961c72b0a9e1372960c2e50dd94afe16b8258a5734ae404f52bd8ece294295dc4f509e21b8c38a86c8a573000c027471f811e4a0a1c7c71f071e1e0295bc11700dd4ad6110905ca567229444352b188e2122a957c0c70c0d4ab626484c70b2d4a2602e815b098a020c8a98429003e093494480e28837416420d52aba3aa499440888b0901f191446f880ea4d300cc93452a98066013c3f887ef104240c493444a189420fba953c13122e54a96019927291db045c8ce4583805a23b20eec1dd0b060692951c0b9093940f62fc903ca54310ec42f512f810644bc833529f89ae4a7604f929b903a22c294cc25304aa0b7294bc15f02c20b72897c391225d4a5623c912aa52704bc04151d58a6e47528e3d1c724814a46001809ea51f08dc833528d825e28c28ffd1ff11d54a2e4758039234710d424791a2a5131c841875287897213ba92cd25911d524e609984b712711abe43586aea50b0b0c0b35283826612dc067528181f6480293fc04124fb010c16e50d582b2435293dd0c901c549e60198922a4ef00840e552758ee615da939c1390a7a4994938c17b24df44d4406526d80920b72932c43d24c949ae05f897ca4d304c48608078a4cf023c04f5265827201e2931c0bf1319498601f8439026203a492fc0792066019292ec5fd235301848d4525b89ee03841c6c38d11cd476e2d691daa4b31fc492bc7fd12c540562259014a4ab14d426a52538b4641b2928c227005601b289dc5fd2275493e1108072a49b41ec400524b8b821002411cee3104549261028066a4471b7c9115247827e42f2922c43d027e01f2921c56909e945ee229917aa483180491fc5ff0d9148f637482b8a477023c07788f0a47304bc3b15237804e022c0e282a38546028291ac3f1046e16c433052338e4a1352918c885115548be24783eea45b43343648601085148ae169825ca42f017c22986810bfa169490b52298bfa112c3409174a44f466c403804ca3f710f48fd52258d9216ec2c3522385e61c1a910c0270391487e2d688cca43b08140f591fd2089486e17982b4a4330fc485a9036a42f166c9055215840a4822909c7430d9148460a38088a41f131c364520da2b209440428151029a257c80b83c5051d163e46188b90b1d482e3178751219a10a2904c1eb0849481e1c588e6a36b03bc8da512188e64482902c03924070424900c92300c947fe6308064a3b717f410d91daa3fb318403351fb827e01e28fcd033206d47de3fe806aa3eb1d1c36451f38e9618ba8f8c1eb00a547be37582b4a3db088483551218e2e44828f5c02f0b5a0faa8f4c5b107e1479e38987868b430e3c38f87868b2f16842cb47b78f6e1d728f2c41f0c610afe46382bea3c7020c02082dca3c31fcc3ff51df88e212628eec5fd23b71a1c318519b887e466a8ecc8250835475e2fe86810c61475625784d6a35712bc8d551d3a20201928e8c7fb00c9473e34c91cd8b4a18c28e5c50d116e221a8e4c6e30eb9471e24383eaa38b22043f751c38d32168c31851c18056086403651bf88ea02628ccc68911fa1dcc8cc51bd8ee6148a8ddc08f01e6033a8dcc0b3016e00a28dbd03100f146d604780cea3671c9430c51b18e5619e430d51af8b7a0fea8d6c0e5233946ae29884d6a353113c82651a78fce1fbc02851558372455405151a58e5619e430b505f8d2223f41e585630ee6417a8d1c7ef11020fba8d0c0150105467e40e88d4a33b00b4037519b806641428ccc4230cb9465e3c387dc8b3706842cd5195917e101c00a83e8a3271afc89551918ff601aa1fac5b1091a0fd28c7c24d061d46362268045046e02228c5c19f005146261e58691051d461e30b85af883213622cfc59f0b5e1b228c2c00d036945fe81784b522fe033a8c1c10900d5460642e891081a340bc25a80d122ff003c42f517d890a13728bdc25120cd45e62478aa0a2ef112c8bac5bd0cc145ce0198078a2e309448a9516d841a019a2cdc59b22b716e42c3515984a2455e2299152a28f00cc03d5137889a011404451138066013a884c7fd00cd432638f90c5871e0c3a849c241206d422609f88f1000601e2323c5f90482191a80ac5bd07fd2a8e02288be954300fc1f74a31889a0114041497780661fec818807a929b12341f7494988a228c23b6c44f0ed924e602d90c4922f015c4a4490d885a116a482c44f1541240e227893891ff181489b48fd889e451a47cc45322ad1df6227877c91e3016c86448ef8de22532476c05d15451bfe37890148b6b1bc42da45b78de216da2d9c6f10b651bb637686fe8ed71bbc3b547698dde1da21fac3d907e9034602d80d087e30f641f840cf80b6033a03ec05900f90aae14982aa80f3016403c43ef87b20fba032c05700c901ae02b806a91cf0a7488448dd91ae4222456c4511159235e2169092917f112c4bb487f889e444a435c87f10d5223e47c888e90bb23e442e487591f222fa439c87510e520fe43a883e904f21d4413481d90ea2072408c8751021222e47f888a906f23fc41b48c191ce2302123c905048d22f648289029173241445e4867920a219a421c90d108520a6486882890e322e443848b391ba245a452c8dd1149228e47888a2910b23c4442485f91fa217a3f3c8fd0fcd224e47e88d6912323f445946af91de1aba447c8ed0d5d106e448841a911b) (ReplayFast.packedGroup 6 0x14dc25790eca803040403553758aa21162550c881206200fc5508079091a4dd230fc4230c3e13da1f8c03907e14ffe3928612a7fb156423453fb820647fa1dcc083032e010402183b8a7f311c49fbc0b909314fd62d28636a7e7051c51853f1880a0f928e9c4d923a622c29f7c09708f54fb6371848aa7ab154c9ea8460a7d7054c51853e987760a229f3c74d0c6d4bc625c855b25e14f965188519141d4dc6081937100d54f8e28c8a8ea4970124925526d808e49b29f0c15b01c54f7e019928088bf154422f53dd8972112429153db805a0faa3f6c0370fd94f662aa8180a7af227422c490b92160192520c2a914814f5697a8054a7a7011422683fca35f112c8d750d785a6435a9e8c033279f10cc7675277802a49da9e6c251203e04bc2a9817aa79710c433a845aa79304bc80f53c7885a4f162a98458a787009c0e553c18a8211629dfc4391541290e1cd8a42a77b10cc22c53bb827e45ca9dcc107276f083c03553b589ce1b8c3ac53b3824201b29d8c331066e0c945b54ac5958a4ebc5618317158d4ebe562831b06422d02579c21515e54eb601991b700a12d262178b3f8a721162562cac5167e0cb45a453ab97aa2fec09f8bd0a743082483e8f5aa7030a7414d93a096973c946c24af5a70235f2380c7490e012bce1078f0e95e32bc45a88b47062e2d2a578caf116920c8c5a04af1863a0cbc59f40af95e62bd42528af0815702bc0558028a75310cc03d53a788664e96019893300f54e8e32683fe982f00cc60b53a1823e0f0c3a78366a11340bc818843d21112096412889ca6771a0c99d539f816a00a27cdc6eb056d3c4e10a82131e253c967928f9b041e3c72792c209040a3c929cec2031ac94d1e38593470e6e22f44874a93951a2a3c2528a92875709a40e883aaa73714e49ccc42f08bd4e5e219845aa72b0834103820b1ab529be53a8a710c1a29ba960c6d125814e4e3f5890891c723dc471539190ca24029c7c423083a4e3637c86f70cb94e2e29c8e36a71300cc0285387808e0ffa9c2c04b21394e0e8189036a48b4914478d02d11e14e062478d82a6ff11143478466a6fb12149b9537b8bf210c442f53798cf6117297ed2fd08b94dde106866f0c2d4dd60978524a6e704249ae9371a0b6135a9b7c4af085e222a9b6c03f07e14dae1c88258a6d3151422c52a981ce4aa29b3c44708d14d96090821d00e54216842806aa6c7044c3b151bb896a46ea9b0c48523554d7e41388b08f831f0422e535d821201929adc03907dd49a6073808f013e204c818902f24d14d6626280de83b700a484e81db05b91c5e38a871708514d5e17f80c4a6ab0dfc3b45353802a00840e6535184aa05448a9534f823a13c29a6c56708d94d2e38890e0a69301142269066a68f1c2c3b453458f224d0e1ba83a68c9319243c05341a166142a99fc67b12194cf6219845b25fe01ea99dc5fd0c654ce63898782a66f1a5c23347b5895e1ed299ac4b92667113c21453318426019a997c68708a61982811c77320454cb6977890ca6570e543c353298a9619c422b532790be232c30b5325883e193c29183950f01496e92d80dca41b1a34906532389724bb2990c4230c614c7e089930b897e13c294fc237206d210645c8840a4af01041db51bd8ab6333a862d25711313b0634c802d0442168c7604ccd999a3d847cb8f62a0bf154c767cecf009d3f3e7ce8fcb8f824be27e4d10112cd3e7608180649f3305a44754f97885a3b662a98ed591d63b3e97a84589d8301b41f584ed0c6d39d625f80e0999b43147b18ccd1d9e41c47df919d0a8a1214072810f1d8239d2666d0c51ec63e5c6664ed38e4a13d2760c4b5011e4a7a666c039221e00e422c890d0a5e19a46668ec10a8a14e42a8804f1da23b4c76c87ef097222041f7848d199e3b5c3368ed504424c2a667c44f23793336486866908b200e42a285390aa233348f685a31f323e7408e9310999b19a40168ccd0cda43d47e54ccda0e23e646678ccd1f9e3f247e6905f241a013c0978e17236f46dc3f7531d81ee12d426b531b8dea17b291fc6370c621c5491f53198586239a98ac0ef011e01943fd87ff11023b8c98a53178b46475a98ac4a1013d43168628f60a38f00bc8a191c6a62711440a98082a18b3d8c7cb90c4883746ac257841aa6231d2c2b484f5084618ba987c6c30c0d4c3601785a907d54c2e2d193098e9618da983d30100cd4c1630085ff09124c0e24386c8a60300e449150c5807235b47589203009e3d943f887ef02d21ff4440889b00ca0fbc22c80e501de1234247852f0aa239647b38f6d097e052c495874101be431429352ff9022228297ec85f112d4bee0988078a5f3153422c483f907e235297bc89708ad4bd63fc88a0a5e71dcc29352f18e9613ba7cbc4331f2d4bbe442889aa5db114429252eb9286227c22d52e98c2a40ac03352e7a5c624327e0c4b511153e5e216842f08623b3c7e28f971c2a3f04972c15322b14b8e8848898a5c340c4423457d8b0215f4014840107fe112449f52df8ab613d296ec4c502d54b6e05b804aa5b317f433152d79022225296ac48709314b4e2039106a07f40fc0da52d183ca0a2a0afc15f01054b3e2be86c890c3250c43052cb807e4b2a966c43f00f14b2e21c8078911b221444652c990224992963c7730cb9458e2259162a58b090403e438d81c2)) (q (ReplayFast.packedGroup 6 0x488600c9220aa8f5434070809724810406080810d1dcd55161078f0882bf01040af5543896a03dc26c5541a03e54fe00f80e2aa7b0efc1b6553b884618ca897c043225d54e61269152aa6f0114518814d225d54d637c86fb008a100aa99c14701bd092610d86990b4a07e498d81c70536092230fc6370c3e18d2768c109020e3b4222fc4310ce2117aa95d52b1e2154c61268151010154be1df83cb1ed954ae1078f6a84934794a958249049a4084a96c3c503fa0a42a95d06722a60a2c0208151202d02de12891e326a217f422986870cc602dc14686c107961e0aa94c21f2a4f1d5c31b5525a5c6116aa91c5330a963bf2a90c6f90805547e10f9468aa3b040c8ea551b8c5e108c2775519886e4d6a89fc69d08a209442fe913eaa2f10bca8ac4b710bd544e34c93f4855b07dc1565511896a12bc742550f8a9a15047c2550d85420a74070550b8a82155c80455098106055c897550788a2056c04155058226051c3b1949b803e020a907c4c9241d4e662a09398a6a72264a0b42b5a6a61b9415a54938f820192402c067086220128f1c45102a6454a156c2ad038d473e228902192be478a05bc25108a617f48e7917b0cc60a2c1469153016e0e5417a9020a82b1bec05c82dca6371be498d51258eae047c4954851887644923c7c767146d1aee3c7885087570854a0a42e785ce0eaa2bec6bb0af9034602d80d0a2ff016c8bf4949946225229d8d0a12935472e21a91caa59310e496453afa7624eba923c4b7248d4ca62189328a333113c8cc528988a24a22323c66f0c8d42c602b90b0a11f0b9484753a18f3e524a8bcc43922f14cbe18a93a09e270834789507d841a41f287cc21521f1473e128932e920b086c8e7468f8d1e2412a43c375290d4db621c936ca8f70deca3d534b86f64d2a9a8c45326a10ace1a982b2aa0700b41f24f9b85e23e6aa80c0b1216d166e301859a927f1bec49f4a3d883e18ca504ca3b14121e8451e54ff877e0a42a7ec4090882502aa7dc4430ac24152a7cc4bf022613d2a7bc3a304ed53d63ab94e2a9e719bc32254f1895e1432a77c12f01c54296852865ca9db12e42ae84f0a9d716a44a04013a0f6004aa74c56508cd410e14b82932085539e25e8596a9cb10b41f854e3897e046427b54e18296131408880dca9bf08a482e5373895e4dcaa6ec55908d9536e17f8706a9b310cc9b454d788624f12412d3c1104a1c7a922c24124895356116906aa9a74dec97b54d181ba107404154cf80664b3248ec0331239533626f8428a997405c14854c9885e14cc22c53c1885e4f02a63c03324c9531625784d8a1871114861471f81ce1c7aa61c2270c69259e4b387f9103a4ae2933c0e724cd53060268005036952fe2c4903ca97b10c4336845aa977102c46652d1846e4b42466c5a9119952e6349903480a71fd402954b787b212bc21a885ea96b16241f154b382d2226c9b454b1817e2602a57c039245d52b62059336a957102c2d183e6a95300e43fd8881245d4f5e26b842f20b24f5a7e4c54526ba04242428fc8a94f1014220846aa94b1a7c23554a383d650baa50c44308d9527e07d92a4a93b159c2374933806624cc82854918d4a11baa1fc471092d4a8625792a08ccb110ca1f434f869e481a32fc665083e197a847d491211e4b028c5c049231548be21a922ea9371e1442d838906d1196e32a865b085133e638687369033206467c549985d61bb2a3cc37b28f1525e39a9391060952566bd82131f29524e36586eca9231b4415542b385da1b9415947cb8f960be40b8548f80c2017c0778dc8a91b084c784548b823e51f2a44c3930f09521e3c8870b0ed552161b3831387160c4aa41c38b0cc5520606393b490a31c2c1ba885110a61fac865887912121dac1d385370e6d51fe39b88bd11e951f63a784f4a8f71c443b541c185de1ba40e082b6a8f31c44280876aa8ef47dc4045475807600f442e5473870e0f42a38c2f30dbe0acaa37c439246951b6349934ca1231bac848546b8d3a1d3431954698eae18ca1fcc0bb07f242daa33c67508c1204640888baa8cb0d541e95463820601aaa30c27505ce09daa2fc121288951762a2845ca8b71d5436454518972110ca28545983d6081413c47ed806a1fb2a2bc035009951560228028a8a701fc01454518ab214a2a27c10700d551368cd824125c14eee21e93baa5c34b8413a544580565112a25c54d08b95126015822320b9511e1cd810521cd5116111806ca88703fc0bd544180860962a1fc56108d144762288153223950f617882b0a87706940145439a2ba1362a1bc251269150d601d813500f146de8db804e971f1e745c74915802a2452840c4ef09e21adc35f9080a867014ca18cedd013950be219803308b64bd4028542d921a4bd4822542ba21e2432a14c01520b9509e830806aa1b30efc86c5425823608740364145812a051406e542385de0ac2a10c11b00d9507e0229014a83b136482d806aa837114404154198f824d72a0bc5332731505639985f92109504e17880c2a823074c2dac5790b690d5e1ab875ea1bb114c12890dca81f10c4336845c954310e4550540d8aa64f42a05c69708d55026218845aa80f17f499a886f08515016488876aa3af169411391d6a46b00fc8188881246a01eaa01c22900e54b268bc803f259222228e5c039091e472c1f750ed820a) (q (ReplayFast.packedGroup 6 0xaa404e40b1816212720dbc2a9036d431686293c4ad534544afe56a7a0b24d820afc45102bd2f5e5eb8bd505b92f8e5f18be105b95a9641088b50a1d5a4eb49812d01b9353e2a685331a9d5a8e3b38d68ad4310c42178db0ad3f03bc73b5635a16e13c274fc0fb020e3a7a8cbc1472c69429e35b90a68d671c1418082b90d661b948cb569d81ae048ab4dc6010f01597e10f965eac73087c34e9638ad33038c06e8111061d597e34e965ead2f1d5caf756958e9e57baa2dc74528b55a4e07180dd068e0d34148556182325582b48cf7504263c1aa85c54d2a1543e62a78ff095970cbc5654af3a1f22bca311c62309dd5a3e17b80c0ad1b038c0954c8598a2040c642568b83e24882b44d2dd01c12bce5798f68ad0f2294255568581165382b09c1c72442584a0fbc43f236d07c60fb81f105b95a0e0a483092bc95a061a380e2acff19c47b6567daa8a3d8ab3dceb1041e3a6aaa4c21b2a9159e6001809cacef1d2c2b4951aaa931a640fc85a52a92544a130c2c504c1583622185592c1959d685787cb0331098616182608ea7087c31b8753247d59ce39787b4ace304cc6e2566faa520c3c47386010c5d2ed6247853b0ece2ed29f3c21f27cd59b621184f6acd710c471c51478866451ab34c43d236d23162ac88c482e705cc8db5667a72e19a48a352d18eae18d28a3d38925a2451ab32c69923c9598e11b81e505112cde3b38b36aa4f1a64a93461f8eae187ab30c13925951df6abf915108bd05760ae877cab1316c4ac4565b8712198a91ac439089e48d2125c24b2cb517ce37c86f50be5597e1e08290acbb0a6c14f81c4ac630f04b18565b849e0b72b27c041070e593a31ed0370c7a4db2b2cd0170515595e1098e9aac9f4c6cb27565582e21c1c36e84f6aca70eec1475651876e0a3a77ec48f1df9593eaeb81caac9b14bc23755d78536575ab25c7f92225592610b811924421d8ab23c8810ff559063519640ac8b085c0e382890782488a0f1c04303c5590e3e49222a17742ec032564187820a22b1fd017051158f686294bcac77585444d563987820a321a0c72d073e0d02b1bc14701c558d6088818eac6712b4071563183f21a8c148562f8e4a0d92abfc72d2afd0ab610b82acac5b084c788562b8d1a0a2ab14c5bd235e4e1c32e90a509321afc3c156278e5655fab12d05909b5588e35f8758ac4349b424a8402ac3f17e43358612ac3b159c27a561b820e3d8a8dbc033236d586637b865eac2f12bc26a546d888a51b2b0ac1692225584e1a580e0ac23106426a560f883a11aab06c4b91541582e2b0846eac1308546fd557f8cd655fab03d4af1c5157d61df95f4ac0b1bd437b87e2ac0710cca925601833202b40ca55f38d4e57e280ac6a3089616f480a93872be6405aaffc5f90cda185aafec5f90cda185280ac6a3202957ee90780e2abf315ac23755f7901622148bc55f5842e0a421d5c10d0755405622585bd202a17cc9c380490e0a0b74af9c24f0eea197a9bfc56526fd57c602283fc8ca7040c3958652a1e31a8487846ef8dde1bc432055ef897e046427a4ce38aca338a943c559250d57b633b90fc900b19b4402494d910225344b955eb83d6478492454c58a6e53128ccc153233157a6344877307861f82af3c22f13ad57960899552abc70e0c1a488e6aa67044c25f9532a10b04243959084aa2b10d4a8a55e1a1aa44daaefc3a3030157760d08028abb712fc0715061a0c245b2aecc4312b7913e608f84f8abaf0bb416e55d584263c0aae9c22f13a957461028f0eab9f4e3c871542180565082ae6c045089a0ffcae5d34903c24daaa68d4d12299572621d9514ab8f03cc04f55c58aba12e43be55c388a2054c04455c18ad21aa2adfc6510cb217b2adec5f90c890f261e4861aab77225ca0b54d1802a00640a3810f29a156e6895852ca5ef19b421892f6ab6f4e6cadad2ef245d56ce8a88456a843088ca1055b18df61bdc29355af84161ccc30d55ad82a621faad5c73301f21362ad4c5b12331569e4b98d74ab4b12fc0a255a38f7a0972ad0c14726c5567e44d939aab3b24fc2014921870a0962075c0eb05522482acdc5f9254156661ce8eeeab2f1ccc45451118266444438f559581fa027aac9c5f9086e217aac8c5f9086e222aaacc39b2ab1563e1c48784ab1b19b47dc558b891a4d6aac4c2370cbd561e3908310ab0b07ac797458f83d2163a9e4c0312791560e2a28460a5bf12e496f55818b7a100aabfc5f90c2d55f62ad84eea30f082c3998105230d163e2bc858f0b6523ee46388faaaf7016ca8b55798eca199a95fc2d3257d55de3b9855b0fc555d62a68fb0aae717dc30b5571824208b2874c45b21d209d2a7bc67d29ed55be16b82c5018155b61c58258a31b04bc8c6556b804e0712a9ac44d2a6921b6105886ca93711440ad949b01c5558e25a9562aad308dc9a448a9830222a426e53278bf219bc993487390e62352ab3c83d2acb05a4a60556381da135aab0c0ad012a1d8a0e7c1f3039d557e04a80e2aabb21fc6cd555b822e12fc27b555981fa06020f1c5bf03c5021e38f80e7011e021a8ecc05b096e476438f400b9072002c0da55578ece2e7aaaac1172aa712fc06f551580b65452aa8d2bb08514dae518936b2691553e0979136aa9b0e8c13c554b849a454c1c3828c9c9303bc07d81091c9155260e3909f0521) (ReplayFast.packedGroup 6 0xcb4584436b85960b0414e829b06c60dac3a683d4adff19ec2c256f9adf25124b7f8c74adfb04848ce40bd817a5bf2b80c67b28595bfe16782c1017a2274166826303fe5bf60f58980adf7080483556f9992a227462b826305960b041e682cf073602f44c556f7853a0a6cb7ac9e913e60c8c5034c8d83d63232b79c1eb18f15bc601682272799227644e95dbabb6315a8f4d1e90cbd5bbe02e802d2139576ea068c18999310ccb1d8cc908b205cc0324d03853a0a84aed4c49853a0a8462496db1a055bb63f79112add7087409356e985523252b71c12f053a0a845e88bd50272038c2628bfaaccf0b2c16082cf2a1b0b345f152dd85960b3c14e82a101b64b74a8653cd853e0a6c2d681cc9f9f0a741508c452db633f2668c2a914f50fce14f829b07e5332621987fb0ffe1ff481881691132599a44ecc5719222274b718cd10a9a0b3c66486c7080e4f4c9f284989a0f101cb674cd199a2332420393d30aa64f92668c05f053e0a846648045005200bc22a8bfb19fa322407d806525021ffc0018ee32d5a334445f95271a0e3b646814cc980be0a7c1508f9717d6258c07d92810ffe200401880031dc644d4014802f18f25ab46648fcf279a33927e7cbeb08aa10c476c8fcf19c2549c66c56e7841e3252b71cc912dc609449a482c1059e02f42c1906b043a0a6c4c396e7055231d2b73c45519995b8e02f829f05425b8c022802d00515b8e22a8caf0026325a44ecc9108aa0b2c16784fb113a059c8ac8a312dc604cc6258013187d5b8e16082cf017a25fa44ec89d2dc55b9612884530bfa1a1c330489d853a0a8425f96d101c60394097854102f644d444e93c0adc7150427d845505820b3c05e856f13255b8608b96d0a39712dc8e5549b898a526ab6dc4c501c55b6608c96d0adab122ca814cf98daa33e2b69c29d053626a44d38317135501b6114806cada312fca8655f1a47e1d4431b543b808a113402f95f107fe24fc2e0943aad9b0004027528381d24a0a000c001000e4deab51d6a31ac546ce2c491b309dd5aee416817aa50740bcae4800f250558f608296baaaff1f943f087050eee0b7276cced92afe004cb1e8d6ead97101c46653e3951e2a4435185749db355fc76c80bf089a101caf8855327c628c276cd57f008a113433685f9080e57c41ff85b10aa6503cb658899113e03940ba88df2bb208dc89b80b9017e126423b84711db215bc5474ed989ee3b641f156cb8cda503c44f88a1183e237c0bd918d2bb15b16092897cacf7181c21456318d7e181aabfd45300263dba946d28d02f5514e2039262a8573fdc29b8ffca6a7250c44f945ca5db416c26e5289895a10a27e8c2131009392e98d92408027392c0098fd120d6088475d42efa6de4d4a009c0131c960bbc7e88039086e013c0b4889b25f247668f68f869fa35b7c0094585807250aa177c0130072392c9b292ed086e18e402f804f0fe21fbc3fa8169102a220489a889b2a3252f4486845927821234334852f233a00b476080e5022e0bbc22884b902be437c9918523085204bc0b0871b0c0e05e436186c50b0a0e5c04c901728a60a3a177cf451d1e03ac7e840139d6a4bb47258013233a41ac0728221043a049c9448f7f1ec60f6478482a91ef63df439984af298a229c45595931dc6002404e4013a5da392c9b2919d20d63b0410081171efe00e47b180fd07b20fb431c805f0bf2476422884b908523c241548e5d002603ac40d88131286220430c957f0c2a54643928f830cd212342ad82ef0a461dc430380bf0b325b4a8ecc5f9086e0f647be91d91cb94bb62c18e4b9c964bb46b8532982b60222976d2591c963ad274fc4c502b64bb2725d3291c963a7caa480bf0072013c3f781691102226cb6d53299c964ca474f53ff91362432994c0392a925b746a84e4bada2392a91bc2172c61392e74f9329007207e401785a91f923adc1f5847d2dba00e402793010fe21fbc0328067102a220407280ef040248dca578e4b2daa3be2994d5491d3f4ca474f8ea324b2357a76cc58927fd3a7e21b80bf1d3e35042a988eb251605a46b1889b25f25b346b096d91ad13a7e21b8ed900723f24b6e93011d4a0194b718e9ea65359ecb625151a6524544b1354e78976539ab3dd6cb2dc2350c109967b2dc63f2475b56e3aa4e3aeab70d3071a855b7e01c96dcab3f567ca5756dd809e4bd4a5e56dba97a5b3421b92f91b5236dc2a9922f1b5e5b662ad8992adaf1a8c2d193e6ad8b5b1475a56d582b61d8aabec4b92af95a96099871f096e5a9230dc0fd05520844396861aada72a0c3068a7e85df0ae4374947105720ac417785ed0d6a0b142e356d1886e4312b67c5a307c5549e10f85a32a4d54fea9f8088ad9b155c3388460ad9710dc76c56c9886e123ca578767110e22dc285401380b60aa404794330352004ab63c4c502b60372009c0132d595b1692c8d70ad87273ca1e8982ad831a9c23656bf87b212bc446c88d295d587e395961e90e7087408a80728c370d04439861a958728fca1e8ac283df0bac0f756bd82165aee39984dcad7312bc8e556b78dca0ae28fec8eb042647f2b5ad24125a10e661cc9180ad671d3ca71483f907e18529e3c9630ffa22649e356b192c61ff444c93c0ad5f04248c196a7ad4e200245dc4370ece14ec2478510904f209c45d559f910a567ab56c0fd2d57))))) (q (q (q (ReplayFast.packedGroup 6 0x487c1fc848b018625cc4c8848f17f5231eb3382c1059a069c0ff94df192207ac14d96e91389227635c86c70b52122c9ed40b7983205dc655894b053602f414f82a100be00a446380b713d222744e780310b4627640d78424913b5b9c6578431113927a68f69666929747b416682cb05820b3c5f1820100ce1ffc0b4829f0542017c8a78028918f47b414f82a100be00a402288c70402086c5ef930718f1231e9e68c748c9b168c20383e682ef05dc60c864d0da6231c65548ef877e0d8a463c02f086600cc63a889d19220ddc904489d8b461a6410f952727ce47746528cb3195e152c33894188da700b4b33464d805a0b3416582c1059e2f8c0bb802f0c9a305c63b8107240119360bb96e700ce1ffc0b48ee30c9a306c15481070d7759e402746598296038a326d6e7125110463a6822a82ef32ac0169667005e005405e817706ee4c4c8bd8caf082228c409781470c9a322461c84b701de42ec8da464d8862080405e829d05365b9c65483bf06ca1d343ab8cb3194a19c429f9418882305dc05e8015005e08041bb93130b46470cb3280830bee051c02b8c97195230ec1ec951701de47421bbcc91040a31d20bbc02f00ce05dc1bb9301196a57ac63c4377880e05dc00a80bd0d8e0b3c9e984992b86005416682cb117e09621b5c53326e505de05e8015262645ec36382cf02ee113424c840707f905de03387fd1132235c22c93070a72337205ec2cd05820b3c44e826306d6576c02f817706ee42740178c8b03fe02f21bbc36b02ee576c63480451f2e33820bbc89d13d20834971889d0d7627a433d95db27961184486845b085e05dc87f8c5e82ef10ac208820d00be0b2c36382cf008a4d24518909d046e019c7228803128625d430a946104ee09d4369894b06ee100c326864b0852147c6338167203205dc06b897c8c9b0a7414d89f913de28bc18b82ab11de231c42b4377853a0a6c326865913f227bc51b831706ed252e0178c8c8d771aecaed96f9113a098c9a482c1034e0b340ff89e924921ff444c820d0cf60dac48696f3045e270235dc89d13d219ec11b85e583d6418a26ccbd102625b8a1bbc6bb05550dae44e84d9190a0ddc1b5858f12961a544f2458f995e090460c436b86d61ff444c8377190a27a426c858f2e0e315c2f28bd52db2312c22e85571965312e2078431085a3394625954f21792f562f2836b0ffa22641bb8c8509b2315c6868cea929722741b5880312ea5c1c62b94f7196517962f28c8506d61ff444c8c57129632922f2cc8506d61ff444c8d010b1e1d3462b9399100244d444e826305820a7414d8bd501ca452c1b283970bca32a42288ce72229452e642836b0ffa22646808c5727321884654910d80be3f2e22884b908512f5696f8ca886d727a42c7970718ae2274131806b24922f5407280e92db20dac1128c389a030ddc64284d918ae1ff444c8d01194a512c686c431085a4d246724d0198ae32143fe8899273232a42ad8c8518ae154c51043778c12163c18a84d9190a34043c4874d0d060a7414d89f913de279451a83770e1a1b54a4b4d018b1e227413182cb05820a7414d83d51a021d5c1b380e519665c1c4f4806b0ffa2264642910d18ad34063408d0118ae32145ea87fd113233ac21585fd09b245d2680cc5713d232145ea87fd113233ac2168433100244d426c889d19d2336460e85570746040c8a5915699d71174a2585571a01321626c858f18ae2274334867d0cea321468685fd22ee33a42168ceb1a023f2c5ea4ceb899a46a2642c6690b1e1d34500858f190a5b6444e867513d25c1c62b8c4b01d201ac3ff816919d545763c387da99d719d4b828c8d00a932162c7874d113a19d433489e909b2315c13182cd0582321467f81032e0a168c64681ff0c6e270c4d0826d06aa271a642c66909b217f4642842b085e10b4331877322ee3372642cbd50ffa226462b92f91949302607d8c5697ab27a42c79707181222724f4c2cb05820b3cb7c950c89b3163cb838c572df2227411b89e917aa1c943ab84d90aae53dc42489752262227c6428bf72896103c6754c85913a315cb83823709b253dc42487fd0b1e2f543ab8c0984c601ac92480e5190a08941b544d98b1e2f543ab874d0e4a27a4b838c572df23024680854d0206518c40087fd20b2226426c840f28952f56166889d04c60b2c12c8681059a22741318bd493d3163c166889d04c60b2c12c85fd0cd219f44f4915d235334043ab8924a2bb1d3449249e998ae1534266889d0cd2098c2c7845513d21d341668bd585960964500c5fd124927a616082cf018a15dc4c949258b4618ba447c47f111d163e44e826305960b041e68c572df20b34b848c950736163c64b892504ae5bdc313862b140619d48bb8cae924b0b2c16083cd124a0b3414e829b13d227cc9b58a31064244ecb4e96d28b1f227462b8c9507365be413197090456069c16582c1079a0a7414d96f713d227cc31686270c56280450186d90cfa0c84b69858f019204a43a58cb28b1f227433a867d0e4a10b462b96f90b1e2f546048c0323521d2c5fd8bf7298a457497c458fae0e01ac3fd87ff110205a444e86750c1241142c794e4ae132274b838c5704c60b2c16083cd192a0e6c4e95707adf22274b83966704123252b83d6f9059a0b2c16082cf17c622741028c752e0b00bc11293ccae07) (ReplayFast.packedGroup 6 0xbe4b2a45819d1e04e46e441a58b0206925bdcb7b062e2e5a2d7d13102ea16bab12d62511a15afe21a96beae57111c21446ab8d561bb2231c44508c617d42f581f50b8d244e220842891cb1da433f88e512255ca616882c303fd20ce076813102f620cc88957278426246219bc4430ac2054c0af915308da0cd419b912aa66717f4999537b81ca01ca97bc0ed22cd48ee9bd92f6a05b48ec81693baae4b52bcb91d23126c1209e8dd882729e145ae04784b522d55c867ce87ff1dc605a407d8485257146168c2809ead535aa4a07569d81fe259a8f3c0392d392d1e550842328dd2d06b0a88aa91c7156422184668e7b16ec642473987ba06743f3465184aa407a19ec4c9098e449a19bc6bf0982194429443358a4a149c2618650865b0cb419a833d066e2dba19ac32d16a20cec5a0432d86620cd41968b468d57238c33f43ad8e721aac39e43a98726479a15dc3ad05760ea25b5c79b17910c9e19c832716d55c7e223846696e3123c5b8571da12e4b0283fd07f1e055c2e18c833306562db26b6caf31ad94f069e092ff24c9469e1ec8039234d5be693292ff27314cbe99796f8a7fb1e5c9fe4cf9864633e2aeac16f0025078e0f981e2aa2b0f64a8a55cf841a5752a91c54d2a45312ea9a8c4a8c8f10fc32355c58aba5c2a1bbc11b06ed0fce01783f2918f00bc4634c6986f631a2a6ec44329b94f9e34e93e682ab0554ae25513889e573a9d0c015256d4a5610d951285d70bac9d040b5816a4a52678c0b719e14aee21192baae371c6c214502983d6492481487ff000a0c32b8cc7ff02d23b8c948d29100995c5e93c8f9ca2d712148b5929b2b8d45ae2a2916aae2b043c8ce5713a33a5c460728966ae1f15149e84b3f912e2cfab86c7ef009d5c2e25c934ea43300fc3b9844f0cc6197411b85b124314b3e21992ceae1310d401c8cdb8a72336aa50c56129415c1e21e80592062217c0039264ae0b114c04293512041576633695d8a9e717e421d94f2ab270f64ac957018ffa2264ac156f9a0fa3da2b7bc45d08fa4582b79c5dd14255ba6016864ca71307ac9c456e783d64f5299ec24126795b8eb1d845aa02b101c80a5659a2f60104128868d2a96596281fd03f2711495e8bd808524ad5b4e45f80150c995a9e0f59700ad3b10b476749678a8a259a430c5f910c240f2afcd0a504ad577e32e90a510dd576e01694aaa6ef17e49bb55d1883e18ba35ac6c30d6a122a842c2130cd617e484255b5807e480aaa7c40b218554de2208405078d4b1621f92c4a7b30e8c9ec550d8816498aa7bc3fb270f4e1c8ef4ce78322339c0ca54978d4257e2a31c20d2ba151566db8d890cde36e2a0ec1092839512e08693b69e4b42d49df46518ca20e4c3c04f139e263c92a0cc205041a3d025e5cc7704b12e86363912a87230e141c88196973b28245d08bcb28322e725d0c7930f361e345d054198f561e5ca0c4b9d8f261e2c5ce54198f422f3a9fec78b0f2a2e5a9e6c2cf0d8e1262970d2e100f54ebe09f91bb205a4b2a9d1d35d02125a9a881d10311114dce8808f9ca67712bc29c937ca65b03bc4854cdbab6a116238fccdb0e3d4be607d908d12c54bbe08b924ea59f14e422c92ef22f1490e3a59242a46716249ed5209a7b601cc31684f6a4034f6c317847d2465204603d88110a1546261289188a3bb11c41fe51bf825a4d624b3c48512cd46a69828428a34b202444188990c7a4e5a8c3c115115945d6a83815b2936010cab69152a29f17e4337886ca297110c9fe5115817e25fa85ec14b26c51f861e087e0a177056c29450a38d26529a81ac01507c9406626084c30846113c3b98683267618c432e8747259d391602e95031a63428c99a4d0d8a9a19eca258899226205d48c34653841a518c4018801128641648d284190ca534069d1903499d719ec2304ce785ee030a672c43126d1338608a944495af04c49654ad380d6200c400894320b216be2d7861895a31b749584ac5958a4ebc56b8ad106322b4a56bc32b063e2b5a5d1cce117462e543cd8bc697471e643d78ba299c31eac3d48793173133266c680f31a61322e3c58a06990b17fc2c340d38166034c8df49358972333c49a887e98ef419c1c8808298d31c441824c4b889a54da07bc0f700c930e66648c1b840224a260cc54f2bbd305e223846c97ab1b7438349c79396271c13689c2945f4cb4a7249f793ee31d44fcc02f03f20fca4fbcc19016e27d6109892893db011422683fe819f20840674659898a0a74150865893d7086c0fc85a5038d13e63ab84f893d34f2c97f919a939f046ca0149c580be0a7c15094549297044cb6848ef8bfa4cd2213c7ed10ed0dde14e829b043a23ba0bbc9f713da0c8c51240b7995605dc05b864d06ee0b3416780750096427421391c3040247b416582c112522f8a1bbc0331296599c3268376929701d416682cf2dde193402543f993ea27ac18b89fc816f02dc60c817707f232aa1bbc377084a0794463894a86ef08049e683768823104449243f987f20a7c150805f005200c416682c1138a273c0ff93cd13b3080421249cf938a0fe414f82a100be00a401888c706ee10924e2c3f9053e0a8402f8029008a0794463837712974c1cb798cb4918f0a7c14d85ad03950fe646383f92de231d21fcc8c7053e0a8402f8029008a02f435c82c10d8e0b3c5f58bdf23d6)) (q (ReplayFast.packedGroup 6 0x134616682cf00965bbcb718bd087e727ec657432984b2454a066c0cd0d2e0ca21b7c25923c50ca6655836f13f60b341f9936b09a2134cb338ca500b627ec64884b5195e325c194916c89a7134416689fb06de4dac18283f319220a7464b8be1187632948b6805729361feca5b8ca889a30dbc16589fb059a0964066844722a61b04362860700be5cac25f82cf09723fb40b343f3819a0dbc223805f13f61b1436082cd05960b3c12c8607204e454cb95801500de035c26890f707e513461b780cd088e0b2c4fd82cd04b2454c813801500de035c36086c709961454066836f099f102c9b343f38972059a1bdc067205640f21b7c0cd081627ec16582cd04be278c2c78c90819b0b3406682c10bce23340ff42e5886217e446588930dde235427990310482191c828807d04ee51841ba80010a0a51d43879404830f15e446188b90b2503364fd8c9d016e324406683f3191a061c0f5880517bd061e05e80b70c122272066cc912eb627ec33486c10d720a6c64e80bd016e182406682e5062a0dbc0d3837b046a04743b08fc3099e5d740c382a914b9133e7e18aef11e62c8a1bdc29d05362c0457f831706462c0c57788f285cb0b941b7c3f318e90b9605e8c9507860b940d380bd023602dc304829d05362f84117962f217d0ca6ac987fa85cb0c1405b40cd816e27ec17280cd060b17e465742e5853a0a6ca3c90790faa23cc172832306522ada172c29d05362c2419d8ab8819b1e2414e829b019a0b9458a8b0915721f0c3ea87cf0fb22c7458c8b1b162e1c2c36892c109a651fa172c0cd016e0c1426882e50f1219a439287cf0f721f1c30b895512a62c9459088cb26964b04a8b87ba85cb033405e830509a202dc3048789053a0a6c1bd836f05ca4b0447a8853099e2c0c59183670fbd133e1e187c318d22cf43ef8b0686df2c841b787c312025cf459d437b8f121f543df87d3164a2c7c1bd84cf120113463c4886910d623dc48492c106f60dbe59087cf06dd0dee3c487d50fa62bbc58f854519f10dbe3c48b21157e2ce43ec8cf909a62cc2182c78905362c2c55b87c30faa1f3c3ec8b13161e2c44586871106f61b2c269830527221cda066c0bd02de1e2414e829b072e0334584836f09a22c44386830510ce243c43c83a720ea2c3c3df87d316262c3429c948689a30dbc3c487cd0f721f1c5868b13161e0ba41d38877099f432c29c947a819b0e5c05e816f016e1e2433482e109a20dbc1d3887b10ee21e442a88f710ca432c45e92c1019a1c943dc87c70c2e255c4ac8b3b11964d2ca8b947a819b02dc3c489fb059a0b2c16082cf053a0a6c1b38cd30862133c6138cf92da2256c4ae8ac1187a033499344cf8c12133c38687df21c203cc55944cf92b625745608b39264e1f4c2678b328fbf1b5415581a7045913461cb80bd02de27ec16682cb05820b3c14e829b15725c0c58d83670fbe334c613843109a11f7e1cb829d017a05bcb818b1b05c21e242b48b170fbe1efc58e8539290e434c9a147df8ad21b0416587df12561e1a268c29d129e254433484d309a24bf2b81c2e10f121ee43e38b1d16325c749a15479853a0a6ca3c831b2e0551e614e829b156e0c5c55c4aef8faa1f1c59148f3862a1e2416582c1053a0a6c3e187cf0fb20f3459e8b1b16222ce4599832125822b044798183219651e4577575d853a0a6c585832316293f0e14e829b1f860a7414d831d065e2c22badc9fb1a021aa2bacc40520d9340630480b7193933a69478274996b101468049fb8cd21a34340868b0d1232d467480bd0d021a3444ed071233a41ac44e89fa99d31a2c64e4cb599e232d464e8be100ce1ff444c9525086657b46194cb599e22a8c65a8bf1260e335265ac2cd05960b041678be3196a019c3fe8899267e57b46744cb5a5ce32d24fdc11b045927c64f8831713f55d5e08d919caeab22fc00a8407235e18141f283e708e2449a50dcec914363b1aba9c0ef1cdd51a6b369468aea31e34575574f9ae63d5c1028f0aa1330e243c14e499c924262ba6c20d1ead5d2e33c86771f5136266c4872b1b091af635e848aae9303cc697507fa0fe081c6ab57479eae081c7855657acae3aeab71c4332dc55066a0c8da9040e3582ba2c38503b54d1e3c59346a25f518c83f4a9d85b244ba50ec04301051f463e883d2943714dc2998ec4937f12fc27747bb8f7651ea4ddc539153914060858f6289ff3d4408680f91a5d13f650d84ff137e13f44dd44ff89fe140450e5743870e059ab4fcae50f3e1e2c573509b833e0722664d09b19920424b4f4cc9a1363322576c55127a1118e22084629437289c50d850713792ba637a86f70fb52b965728ae90f262bb284dc10701e2426aba0c78b16695a26b4480daae7f08543998ad2ae7b219463455c7890a571ab9dcaa10fdd209e2468826ad7704c484496baae7310149f884e908d15cde09c8537298e203489a94429a033404ae64655884614b432786550726157c3c057358c0a10a29b9d37311615cce39587b4a65b00e48874623a60a188c9ed5315a62a4cb2680c045088234049a45731888e4d32b34c1392cd15cbe8529338a25312fc48950258bfa0944b7285cd22a6198c812862ea0ab111c82a46ed9f3a040c89446cd8d9a1bb2b96c71b0efd415e02f845320ad412e205904a9dfb28c4041804109393b9677e8ee4acab) (q (ReplayFast.packedGroup 6 0x7ba4aec407090e0f8a4acc38702d50206ad08147003e02024abc4b92915255626280dc92a714cc25793d692a31a942c9494f88fa52d21bdc20d06f5243e1038f5091eb081c0f584f291e74c148f9451daeaa45da265c4770a3a132a466d6571a85033e9dd813f096e023c0678808917b046473a47c7841a1f1c75d48958886130421447c78f8e08142d68e9a8f8f082410282010f8e3adc44a8fc91d692256a5d8e9a8f8f315c74d8eb118b61f1a435d71124a121a663b816690cf1fec92445c5a95e48c48d54049809217141ff48658dc611cc2454855885a123c29c850c90a700cc91347dfaad2418a279c66f28990b96120867b119623544a182e5112613cc44f864704ee1e74a0747d9820e242a3eac0332db91f4e97595fe89c713a427184ed21f51f3622996588f8f47ac98292d08f8741acb75919c8f7f111434f9055204a413a3ddc40b07cd1ee639991d28e3f57743644711812a5a2a387c25103c6114c34681f922f6454c14780150042593a385d06700820a2caa581f08ddf26844d9827313550a4e149837320760aaa36fc38910dd0f461e894730706037a155c6d5065e0aaa36ec6dd29b51b4636f921a817702ec9cf46c1ae5a428431946b98e6657fa28cd2510b5a47ac98284ed2985135e23e923288c71a94a5343e1a0d655c48ce43778242500a1b1c53b2d910a8639291d2853b17e421f889484f707e40e341cd992209ec14e89f9039a00ac1bb8c79054252849458c8885434964628429d84f6324420586c1039a00ac36286b9059a0b04167829d05420d8caf9846f294e5284235960f0e0e159c025842108c642741f084d701c2061407144d789ae1214505436384f6324436083630399135e67e8c29205a31121b1c2cf059614640b586d106c63e742a4880120b21214081829d0542547426b84ad096a038c6234363859e0b2c0b58c0906c6340c3778c47255230b2377d2a5181e1b4e38f91668da30b3c165816b1826319c9d18c651a0640b461b4519881600ac35c82c1059e110c47184670a5e157c06287070a321b446098c652b6a317a368c6d118524fec60e46d189f61b4466c8439236e04bc0988fce8a331ae416087070a5e1b4c6098c650066146461b84b526f9146660982cb059e0a741509689098a03940718065025e14643fd91af20624b3463646d38a5e00ac14e82a10da630a461981031f3a1bb4400913520b205ec09786ef2a86474cb198c0e8ddf1e943d08aae8da714bc36886d301ca03a496e8c448da714bc27d86d3025e14640bd91af105a33fc81894ce8da73f3c0988a568da300cc27d802b053a0a840818f9d0ffe20040b49135009a05ec0f2812f026217d42c485a31892084c569872b2db63132360c02b0b27102c827427b9922327405b81cd13f209ec1098c74860b16c4aec427b992207342c98c9d017a02dc13d8c3b00ce200c46f86c1192e01142269349080e45ec1ff8237195e0c142d884310cda1912360c42d07b202dc30480bd00be073402b86c50d821fec368845125ca181c182928910bd1b463fd8881016e32a4a7295150b6217dc86e830484f7015c14e82a127e6526c13d8147095a456406d88dd01ca01ac18287fb10be0f6464b45e7853a0a8426293e08b27324464e89f703991416257853323a5136607b87ff09a73b8c268c08f2b8d0fce154898686ef00aca534363985231949528cfc853f00cc901427b853a0a84b1b41cd839a09ec5f8840b039a09ec0158bf1209e0d8c4718bfb0d8a1b0416682cb0d8e0b3ca5394b908de2fac24f8c030b8e1e1c2b38bdb02d6136414f4363839a09ec5f8802b053a0a841b1812f09b22f6c332960f01c64eaa1b1c1cd04f62fc45fb802b294e11ac2378beb088614bcb5c8bfa853f123c57c8afb0c762bda14dc6c70d72122a13dc6b90d8e00b4b77827b193a01bc14d829f09d2122a14fc02b059a0b3c236844700950a6e20583e484f700aca538c9c839b1ae436380bd039a2f8483884d3192d0736369829f039a599c05e80b70c121b0435c906b21ee0ddc037876107e619b41b1828504f6478c65280bd06ee02dc14e829b18ea32546578ca905521ccc8ac853316da06145bd43f38d821ae405b86090ec2329463a802b05363254154873316fd0d8e05b80bd0cda19dc657918919650a7e1f682cd059e2f8402596ee839b160c5f040cd8cda567a015c363039a00ac0668cab040e31d2015c02b039b182405b8697193900ae06683f3019a080416682cb05820a7c167829b09a2177401581cc89a3033410082cd05960b0414f82cf05360714015c02b17c50fce1068caa86c732443528d01019a5bec1b18c75019a33c41098be086c732740668201059a0b2c16082cf005e59742c181e517c619a44fb942d0da103362828363019a1a646784363819a1344352866907e61a8c16586c113f61e041b18c9d0b26179c01686d1938a325a2c9ccb307b245446528431017a0b3416582c1059e41c44a584e5100a2fec5eb84b70a7e016ca6944e588a215740a9911a86c7033426886a30c12017c4fd86c50d821ae414e829b089a4d24141827f0c0e164c1b2836309ca1d622c9c6090d821ae414e829b0eb6164a2f3c80517d5164e5788c948b1f25dc03345798f2e2862282c6a50199134606686a5193a03344fb866909a22f8405e90710d721b1c269c4072da9) (ReplayFast.packedGroup 6 0x44c44409201295e12b49998ea69cb710b472a486b9d6621ac22a8eb71cb6161433a8e6196f6479a72dc42d1d9a3956a59904690d73acc72a858510d6390a72ac0711d49390e75586751d390fce15c83f2963717f4229805f1636482a3bad257051e07f480b92970eea15bc72146178e66185c17195b29c9f14e49e84e2b825e056c8dd8e409b9b11546e5c0131d65372608984f69b8f07240e381a10dd61b226c6d28b1b3d342ea688d709a074a2c6c84299852e0a643f348358dce20d2680c40713da16eca1d434b9cea0d2caf74cff8f221e5c51c480f8bf219bc407492f871e23bc42d46cd8f561b32278c48709e121be437971b0f050c1e151806a81d324bc0748306925f24bc7204305808a4d242268237060a100a39ac32f0e6933f6a72964700cd243e108890e85cb17e4172861495130b1c54446ad8b4a1ab239ac6d505564e4c39a4cf9822a01b25a8c26d16a11ede38986db0f6d336616482d50799334ea958d78996706348204caf8cda361a5a5cf691e264e745a546f78dea1bdc3ee4cab9eaa09046ff4ca9a25602e42944ca588464c9263ac2cf18e92b0e33e8ac28d5b18043564b11823e2c4264bc21f28d5255e2ad89568a335bc428c4333888e5b02193c333064d319e079916a8a3f1e246334253888645120f1c25303c511de23b851e8093112c0244c958712568a359c2c30d653236b02957e991310e490c4c79889658a263ac2c72c4131b69f293d298d317cc7154c6788aa259240fc0ff103d24d62ad893498cb05bc76c4c5f81ce444262dc3d92b21315e211954698a304fc7204c4d869a4322624c5e90395311e1c2965a84bb0e5412e4c45858a41ba155c2e1055531060338c3f8ffa447a61ec2bf0b6518f681888810c7930ee0ec85c6986f14bc5504c338dd60ae2616c00d036530a60f591a6984f083460ec0672066466a609cd0b28b53046228805f0387130cb9a41bd837a070c0144c0f858e431a5add2b309512b2e69a80f31b392b0e33b86711f750cb64fd8f6d065a2b1c5658ac296ab2d5c5aa84a516b5302603084bf2275300e242854509512fee0888bf782964d6234dc69b22712fae84992ff27952f8e9af91b496ff039466484c707192d965bf80fd16c914160848504939b3db41048f5e9383276c4e0826b13992f86a57964b11110f26a81906d08fa16241e484da97b719bc106824120c12f5e20391ae956f2adcba48d808d9b0ba4366909716a12f461cb866904e6271a5bfced116ca042c6a64b7b9d8e15147624b6d81fe36025b2cb6501f603fc6c64b659da2351a5b1c4c508a242ea5b0c387070a454a5a9c47508e60e32055c2fb0156030a5a8c37107492d3e25c84f48c935c6c3244b3d854634da59dd27f01112ce617c8bd483c319740f08662966717f4340865c901f466c120843f101d2c9634a93088d5b1a5439f862e8b2316443568594928b25149984b23964244bc6bb4b21a25e41fa505c5f91eed27ee50589fa963f10742344b1d8bfa114c9c690cd20ad2c6ea73905695ff13dcb368afe9293054c4a44b19844a18da58bc2252d692c5625e871709ed2c4e5df8bc10f422e4a588c56928f92c36921869516191f063e09248961f19ec1069524961b539c9884b0b8ffa22645a44b09a06217e442f800720a105b60b680c295671074b0e42a3956e0a8c07d80ef1c822acc72e953722261fbc72d960d25163982583d0cd2aa12b0637d86f907f52ace07782a31cba2adc07d80ef1c82159c5598ac11b7e2c0e3528b01881611ba560cab701f603bc7208567099d2ace55b80fb01de390408380e516062b04559928b160237048928dc696031a5cb984ac1956e2c0c07d80ef1c82159c560840b26ce2c046e44b03854603bc72e4b01841a249a57fc4bb097a165c3174ac1956e0a8c07d80ef1c82039472e80391567159c5598ac11b92370c57dc697088210242334ac18ace5cc49b38697081239f2559d16d1006250c2b3840b26ce430c6088c0f1b86372c55c8ed326ed0a8e07782a315652ae625d84bd224e0f8c2448ab8957f08148144ab9883a108c86685bb0b0e00841ff42a381de2ae47328abf020e03bc55c82a31cae3964a938e632dba084c01c8e5b2d96393255fc0ef1572399403387fd1132041c07780fb1c822ae415180e508622014a04845f08b219a4297853915822afc73891251cdd2b067b48f6d0b464c4255fd5271d2e255c74742a39cca57ac21886752796549444c889b0402083440a8169009e0154001803903ca0a8c73e96cb1ca90a8e72691eb0b5a11f415181c6957303ec0778e41020e2ae44948067124e1ff4980803111322afcaf58ac100be114c45f8c3f1882393c57cc02f15ef450c2d4859b07d62bbe86690b8958322fc6e14abf957e45ec6e08b491b8e1574892895715de57b46e64abf9b7e017c5a48e6f0972570c32d84e4957303ec0778e41020e2ae455f8ac10a7210bc22c889b02d2013c0188e5722f636f2577cdc922f639c2560ce571cc24b946de4abf88664f448db85510a7204bc733887f1cc12ae610095eb041a39347318e590bfa16b49684ab781de2ace0848e5e94bb1d3434a863682d70b1c161816a9417282c5a8878b169d282e3cb879116c127ee5b28b530f422d8a4fcc75728d127de257872b24a9214e0f5885292ef1c5c885451f8a3e4fda0f7c1d104d6)))) (q (q (ReplayFast.packedGroup 6 0x168c310903aa083168c5924fcb80ba3f2a81dd30505920b640ff931a995f19ec65750338116207a0dbc0ff23a9003600681b6a0571ccc016950307ce11f42c48e472c7940a608a919ca04b12bc96b96608d73084435c4ccf84a223fa644c7731912108c6678529091a04bc9ad90b525953fb6227938f21bd3f3e29494150a453aae4408d13245e3aaa7e1c44f0e2e3b427e0c04f1dff18f43f74ef79f2e078a779c2a9090a0292772c2a901493b668878460990b16e46424ed7889e369a611c39b18453b46227938d20a610a2755d46f089e358a730c05b1f8137363ab862e9b8f086c8f585ad090e4c1431a87431b8d35564db96b7134d353eafe8ebc9a8f165c8f94cfd898a5a044aa4c95aa463bda637c22527e931ae7e48ef491e71a0482b94e711e523c633a933c907f23c48fd4417822e025c92d41b58912169c9ed40118022105c41f81b498b3082c39983c8982317f46084c378e5e152ca1c93bc98231a0c6444b1b902a20dc8aa488b8d2a47ca435c1fd2ca51c3e2d4870e8eeb22ac77180a48a43094434685990b4e178c86e865f219a457c147860508f6495c2909098851717f482b868108a601744778b1b29ce16e431791f32e5e2cca0f1ceb303c60a2c8fe8d4311161dd4759886b1ba230449678eb8982300e422784b9009e1fbc61b91e680f300e425c887f0ab601e4667486b8eea21ac445868d00ba0a2c3048eb3007210b405e915922f60944229801500824e84037910f08b214bc608816705aa0e1c1ca84e3051e197c2e793da982345ec00a806f00824d94229825122b21a3402e84b91822058486f90fb09c6405c9ed828f0b4e495c3ad47759116078c759877518b11c2e385829980720f6414c4c5998b2374214cc8970532225c0ea88810de2539262cc6391d6e1c2c02c803907b2225c14c8c5880f304bc2468079216a4d6a62ccc5903a91dd6435888b0d1a0a2c3048eb304a231ac3ba88ff8df258623bac25108a623fc05e89df043a45ec020808522b21a3422a877498d7161433b8ebe93bf50a48bd488b8516078c4358eb30072222c6e696dd007210b46f096e30cee3c0401692cf123a3bec40a804f0fde479c44084a113be28b610e93b293bf12e476b82a9014a028407280f101164b7c1c68e4091170a2c0f18eb300723734b6e842d1dea31ac637837d1bc10a2e44581e31d6628b4759828b13be2f7698b8201260d277e445886b13be0a2c34c85fd2a3e078c6a381a7124a02fc3a883f297b317f434c84532dca4e342dc8b1a8517222c0f1886b1d6637346a193071d7a1a641008dd10b460a2a4efc88b03c63acc4ef8a2d9aa24c1c0d388cc93bf222c0f1886b1d6600e434c85a317ba18e498b85fd0402087c49289df192a28b45ec8cfd00ce10943fd81e51da651bc32b87b70bd933f66a78d4c992b3754688930127712f7643581e31d6637346e88bdd040232546a191092349325677a854517b12f762d18699085a0a2c77a8c6b18de0df25ecc42d12324ef45ee8bd903aa3532516c42d089e3224a3787fb112e019c22c8d4d0a9635524efc42d2dca16c4a728883110a1ff444d806708b235346a7854b227e3552145c0390c6e33f431e87ef00a207941458291046e32549d4880b110a539431d89df035a28b267ed42d13b606b4514488b9cc23aea2bdc0f1019d0df69b481d580b200e421683d91132225c44d9031110205a481b92cb29ca4d6c02881d506fa02a40f6885d10c620ac46485b30af6222c9b784b5028528be1109316922b49d429641e390d63acc7558e9b1da21a348ed81e31d76350c48a8677260e085475f92371d61245601c890d145e225c11b9031275237420f1c86b23b61a340fc8eb303c6094422989151a8628bc33b8ed90b6233f410082151d7e59047584ed990d609442d481f90d1a098c75984550bda59146668215260d28be2d481f9145e4b9c2d882150bda591475849158b5207e498d80bd1aa25c249808ef900ce080413d89150512022417692969da321ac74d8dcd1d7a552475d94bd113605a48898dd09b9b21ac6e68ebc9d8f5b9498b85b1040233f2755c86b1d6639842c180391d521614334866d0cee3aac7568ec71b9e3b44b868ed3807240c444093a92b125392768c773259e3a9a763cc55017a09448ac808524ae04bc14781fd252e43547538e410a72472a730d1ed10d51c2e21693688433086412884530e1521ae4358eae98e312ec24393ee90d721ac730867b1d75317625c91bc9403443c99f486b90d63aba479c22b264121ae5008eb3243a350c02e8eb3085a280482387ef11024d6c0b4889b03d621aca1693cb0cd219f447985fd11de168c8f98ee491e702f42d188f327b528064358eb3017a280474e8c5d18e235142d691eb2286121c58b8e43a6023d44639c10700c931c662e85191d392806759886b017a161433486750cfa28042d691eb2286121c47985fd0b3647cc3178c73242523ce63888f31e012806500874b1d5928063348a011c8539862c28eb290d73acc43584551cc121ae759886b0b0a19ec74b8ef29ccf19ec33a8efe90d73acc4358e671d2f15148f34e679a9a3b1c3e3930690d73acc4358e670bfa017421684550d02168c75b8e5b16f64da444c88972262220490094af095a4ccc7644e6790d63acc2fe805d085a475c34085a31d4a15149b48899112e) (q (ReplayFast.packedGroup 6 0x4c1c1078ccc835b06b49838213041e3da49678291027a4f442a894948523255c7c641f58552041c05241ad8276098c0e681f50d320a445ec9527035a4c1c100820f2a564104b3f42a58b461a6413181cd079659dc4459605260906b62169525285a08040d681ab2a5a28a484189ee8523549c983820f1bf507d609d82a50b0a19a413181cd260e5c241008213041e54b47b483bf05220a340fa824d195a473c7c6441384a223fc90642a5a60e084c70241d5811e20fa09dc13b03aa08f609e8d6a83ab04ec0ea823d054a3f247da42a58276075411e8f1f07da3e5c983970903c6083c7dc8de7224a3d4211ec23d1f9204f4ba79306847b04ec1f69709047a3c6c01c8f972602078c032855d2dba0a8c0838f1d2d2e3d4211ec3ed1dee04ec2168de70b460a94a928201041e3d4408f823c854b168c64886690ce23d7c59296772076222a11ecc9125a2187c649930484730aa4b6141438e7e1f7209dc13b243a07547888675265a502209dcb1b11f20fb477b81d502760fb477b8675027a00e461488532b6e1234ad38d14827705bc09e842d2d4e36d401c904718521fbc246848f092240c44408db107e244944b98d8f1a4a080c03d92cb02760a9411c823d02861bfc209882a963723e409e8e5b1ae523e61f68ef703aa04f46b3867511f235845f58d13007256dc6b18973091a013c8e2951891f304f46b38675085a4cb4a2e41d591f22c6c0ea8bdf260e08041098be497bf04f47e48f1917be379e09e8b23260d075658d88f903aa379c983820104264c5c7094b1b963623e272ac45300be0f941f384890b322bba58dcbdd2602518c03348f983aa04f46b583ed1dee04f473b805f11f22c6c5ef8ed51caa25cc27284b92b5a157432d95c3008242dc840912a9cab04f4b538dae97bf182405b88f2963710b45ef88f31aca19ec99f959f112e358c440958b12e523e61f68ef71cee114c7558ed511f22c6c2fe8681262e080409e842d03d6411c3fb87ef02d225d4440889b07e216c4330823704ea19f49b48dac96375a9c58d48f99caa054c02f8689233223e4b5395130b72108c26184c1016e2c6c76891270e8e18ba72ac13d085a39546d34ed5891e30a2755c13d085a35842a28ed49cef04f468a4c29885a411c8e2935a98371e940c04be7885a2c3a58dc13d085a348c6d781eb208e054ca1687ef0cfa22046db95a907e11c2e9e381e287eb113c01f9031110201ec9658237025e19841fa911683ab2c6c0ea870b260e08045f2d3171eb52d4e10093168e17573c62041d5963607545a9921d07da1c2c33e8f97259e4c040f180670402082498b8f691e9a255c7a24b538cf61c2a58dc1d5027a2c6c5a98d850bfa1a0498b89250eae08aa5a9c13d085a5b8c96786771b0601e47af4b1b87da3bdc03a81d5007e2c6c5a98b1b027a00fc21681eb208e4eb43f7812f2062220403d935b046e123488b8be50bfa1a042d189251da6222c3a1933921325ca44e34be5a45e36ba5a9c13d1aca17f43408eab2e192c6eb538b0d827a355a45cc10d2ce510961e1822a83ab075445c970f084a3ecc464cc1b262d109601f921d0e163d0498b8201084a019c13591f880a3226444d87fd02d2019c13780508e1710b4a16890d2a4a225c132938283ab22e431c813d085a0fb477b816f0e1636146ac8d8117ca2f9c0ea84592992152c5868d828e1722e409e870b1b5235842fe868127121fbc440946f22f23b5a385c63907da3bdc0b7870b119219a433e8b1a8e1701643854b1b827a35946b485fd0823104498b48c987da3bdc0b7803f00b201d431c813d121a225c14c8d650bfa1a0475548c382de3bda45cc42d11722c3c4fa95b51e3122e609e88b92d4e5c3c6c048b9827a5c3c6b048a380065ab2431c45315ed1bc69458fb88daf1d0427a45b3a5163eda2c6d1a3208d0a9e85e93350aba052c05a864e827b0fb477b971502790a5e2fe8681005a168c49283eb0dc62d4c24541b9a0e2078a0cdcd312b8904f61f68ef720e22c6a09dc08f00b610b482381eb1852214c3f887ef275a0a5c0ce819b102a20dc440813d02764db437885b31186232445c8863054e06e405086d70b1912ae45184aa96370fb458d8ef6987b098c6084b1b805a5c4c58d94250b063c2c8ce80e52e2610b401c8c3d1cee0aa402787f10fde479c40a88810942029261ec039011e46740728f65055250c40274b1bae2642e4016971316364ad47c34b1bae26397cb89802d1eae3e1c0478c3d1eca03c458d80711e152c6e0f5904704062c6a81fc10b12cd336e0858203055230b410182a922a930f608d806c8dd31ba49ed4b1b85522c6c3f84c11aeae535241fc03f107d2c366088f5e8de710b466d42a590a610b49c481eb207e1fc43f793ad052e06740cd8837206222040dc903726b65394152823d0de602a461e4ae98e962ba45864fc3889e070c7e1875d0b724b1a870c54510db1cccb08886c8387113c0e150dd898610a2863c4512651408e3489022a17710a48908924a1735bfc7ab50b589ae58f216dc2db05aa058c8714dcda592358a479c4530bfa1a045ec9057271a23cca738dcca12f4a2c6d7507fa516348283cd28b1b0541d634a8574a0df17f434085a3124a4f6c276919ca0c717f48f95061a74245ea82ac5fd0d020a2c229938ca0a7098c1f04c2398463d7c1cf8f50a077) (ReplayFast.packedGroup 6 0x49640f185850cd24c04032806701ca523c08382a304023da443183bf055a07e4144931b04a2092cad28e3090c700bc7d98e13198a218a500c0a11402257c7b4930118e5280603c859b0b5202dc74b80a1007200bc21685850cd2014433e89ef08b214bc980806505463e1c1f595ef090e1d3c60949ef8bfa08948e6495f97ba0282486c263039a00bc0fc85a926362bda478d14304c607342d6823d043607e434c8e4b2385104e2d6841291870a2411b93a6900f09bc1339045100e40da43fc21703f258aa3b7d1ff01411bce03084bf0851187e5e59066892308247b544138eae2c620aac9e304d227f209dc05f005e218a050c3ed118604f4216813b0c7212440aa861f265a243422c86770a5e1bcc25c841301411bce01c970d092210b499684590a5e187c379813d121a19a433b8db307da078c47883cb0e0204ec03c859b17fa055413181cd1da61dbc36484872619187e0aa86f3092204ec09e842d265a243422c895f0cd219dc297861f29b236b230fc44f191105563798039092223c413181cd027618e41f681e3027a10b44f7932d121a116433486770a5e187c9728d27029f05541e5960518ba21fcabb814f0e0a092ca0a85bf2045187e30f8d2093df443c22c897925ca4da468f46f3a59e04ec478813d0de600c48bd8d1492bf04f4a6c8da68923124401f813b07da078c09e89ef12be2804967849093df124409e895f2e1e36a24afc8f10276476c03c449191e204ec03c91db11e2098c0e6807902760fb40f1813d1a462ffc972825122f6456404293511b5e0104097814712be07c469d83c5051e12dc3348490929b1a0c83148f191e2253494589ee940336bc027844f09721574b9d49ef807e5c3409d83ed03c604f4818888125964efc097848d222e35d2478c13d11e200e44f78a011a2d27be478894d00f200bc09d813d00be4cb499f8c9117d2218a478c94d00f2450c09d83ed03c604f405b88f1047a166c4f748f1827a23c469149ef8bfa1a0449287430d922c745e9494d827a2534b878d72929b00e409e894d1d2e28046c0494d827601e42cd813d016e3a5c5fc8d1f1b5217f434091eb00be114c85d49058a66585a14cc4b52b5504ee09e8d7902760a62478c13d085a00e4945804f1b5e25343f74299adbe0a6241fc1110616037a11ec48723d504ee41f813b047a01e42d28609016e00bc47881f90d324c6c6e348f1827a39dc5f58d6a847b04ec03c85a507da00bc4f7823d043627ac0fc82498d32241484d85ff0b8e17b491193e70da108f601c88f1047904ee1f681e3027a10b401c813b04925c246d88973091a440c9ad4b0d897246a248ec019278504ee01c813d085a092409d8daa84930fb40f18079049204f42c286751ad5215630090dc88ff120c23f8246907f04f46bc44918a7221548598460882721fc62e812f091a3c949654299827a35da0d6c973216e4bc203cc079082504ee887936880f3124401c83ed035a3bdc0b7813b107e2c3414c869900f22c6c22785fd28de5c321bec74326050a66586883f00b212441f681ad1dee05bc09e842d00f25b8c48e837d26ea19dc14c437d827a10b46038c0b06fa36b248ec1ad07da3bdc0b7883f161a124403c96e30cd200e42b18b1b123a5c3258dc13d085a3004602837d1b5524762278b4680f3157425c813d00f22bb4050c0391b72113cb9d804e80f3247440a8039027a10b403c89571b1e013c15491b727a21fbc09788810942029405080e501e2022c4aa8d3c961b20fc01c804f0fde05a431e93fe907f124409d83ed035a3bdc41f813d1cee4b946bc4a298972017c97291e308a21394214824d2d3523e625c805f25ca23e241fc1ad107e00e409e842d221e4da46b949ef827a3a5c68f483f892200e41f681ad1dee04ec09e883f054a35ec2a886711db120fe25c8639107e017c47cc45102be25cc272842922561c6c987483fadba348a14cc2991b5112460d6813d092235d2415c4bf071a139c00c83ea897b12f42144491a59e1242385c66d0ce236da248c1ad027a1244b848e971b4d1246248813b07da06b477b813d20fe1c2c945861e8e170fb40d68ef702761a6409e82a5251636cca9386711ece0aa44f7943d13310a962b482a4892312440d6813d212d1bfe2b68a208c3f098c0e6861e89235b7c01c813b04c60fb40d68ef7039a04f424886f30c3f2ff49068db0892306b401c813d0de63482209cb0d035b4f1c0d642a780320e320d6c1ad0276098c1f681e3039a104c153930126ba3c2a153d30100ca4b3c30f849126020194072892b09724c1c100803f07da4e9c02782a3020e08dc3f796e300c20a9c0a59359028a19a431e8c8f1e4e0c241a4963e8c3f4c0403292cf007e0fb478696dd054601841538f1088270fb40f181ad08265c24980806501ca37947868f0b115a03dc7264413ae124c04209806489233d14a9381071ecd104e07283ed1bca3c3425c855d12e6057cb1a41ad835a04ec2098c391f920fb40f1813b260e0804107861f0d32168c98b8f651f124f9c1df8f8b0ce2124230fc2131f0d1246216845b285a225c0f29031253e0a22209c1ad0276104c74b8263039a11548fe8f870d32168c7639307040259947c48ca72e12004c7c2954b2a5a4c4c0af927c88273f2470042918d1a104a0d6c1ad07da1c2a0d6c13b04c611541f681ad2a4e))) (q (ReplayFast.packedGroup 6 0x1e47b1828b04c6073434385fd052e389c6f6810d276e1fec440925d2c0d04f607b80f500f23d8cb3e810700d6497403c87fb027a56d47f8413d910252ba07bc13d01ea01842fe84bf085210ac82b933500f23d8c07b967d2c360ddc7148dd91bda01ac3fd87ff11023b8c24788a307dd0dde8c8803f00f240c47be92651d690c1e25f83e707c60064276838c81ef03d403c8f632cfa2b5c25f90570bfa018499a80791102581c01f84bf0226490c03085fd085210ac1458687206222049659037025e08dcaf2892f23d103d603c80f51a6a0c1c741930101ed0c1e03c8f6301ea34d4728820f0516098c0e686870bfa0c1c3708e4100d61fec1bb8bd91b890dde8188a00860f01e47b180f51a6a3944107828b0d0e17f41bb92e51b8a0fd43fd8306852f114c9c6920c81eb01e46b880f519920a5c20880791ec659f403587ff1dc63c240758eb48823113c03c828b0d0e17f49728d712cfa01ac3fd946f1bfd0a5e07a8cc90516098c0e6868700f217f414b805f04a2114c9c692d9241a1d942088d9f1b3a352c21a85372d49104603c967d00d6200482c84911ef503d62fe8377266a01e47b180f50dc2048c48d40f586ee01e46b885fd266a017c03c8f6305161a1c07a967d00d61fec6ff83f588720fd21bbc28b04c607345ec829780f237fc03c8d7100f259f458e428b851601c4208813c85170a5c03c895f051612fc92e90571c1a2f946f6428b92be104403c828b192235fc82a8e0c8517257c2088079027a0ddc63e8c81051637b21bbc411027a0ddc5ef4be580f238a42c6c0390b192f7e03c8f63007207ac72e8bcb811e03c4154943292bf01e44af925d25163df24afc5fd082204f402e933500f23df44af80791cb92d1e09c8c50963b3df49238e5c95af1feca27495f807e2b5a36fc41d0dbe198a461d21711e5104614b803900f217f434089250eae3d8c98b8201020e230c027429780f23dec20895b5052d104614b935d0ffe3b8c03c895f082213446e24411852e4d7440090590212114c02f841092bf0a5c03c895f24ba4e8c714495f852e114c030935d1002416408484118d0217f420844918212104649284290e4a12b47de429780f20a5c7bd43f383863b4214bc411168e0a5c4af805d0d0217f4227849108510a5e8eb86810bfa01e492e8b1d07e6043c98b8229052d0fce2d1892527b640a405f86e307e63d8a5a3c6810bfa01e45a38d35011e4ebc6cf844f2b8e51bc4094b4780f22c6e92e8d8c882301e47bd8079163610445e58bdd1c1a37b45a38dc497bb1a042fe90570923168c9ed847309212f2e2088b1b00f235fc6af8d35168f07ac592c08f2b8e3b7402a44119636104492e8079164a2cf69458e28964b1a042fe9057098e12462d18490963b01e49458f36882301e468e8d0b00f200e46af8d7f03d61a042fe8d4b01fe01343fa9135183210446d24b1b8d0217f403c91d71a3a017c2298b1988522494432c86523d52b5eafb91fa81ef03dc72e4a01a46a280252ed72322f128ae03c8f54940300fc03c926515ae3a124afc0791cba4ebc7be490da5da4d72461cc6100d5218e0818ea2900f25943c1c56d141d1dbe1028f088cc327bc8e491ea8c23205441b8cda8b0b57e43304529898e117c248d3db27da18ba22fc061255a10a2156cf631846566476241738a922a1a06dd25d0f060564328801f01b504f603c8d7081431dcc2af852880f3028409e8be700f210b422a83ed02e616a41568c3f18820194b1d8201042a039422d84590cee183c308852f08be07e413d8ccd24420d2c151445f9ebe41f43a78a2a855b05cc09e8609007202841f692810b0a078c33682ad08be381cb8488f91f1d117e156813d0b0a19b40508be71eb90ab609e80790b52161433b802f02e60fac1f6845f055a382449a97091c05117e09e80790b52161433b802f02e60fac0508be707da3d7c49a97091eb10ab602f868d08a624320b9c0a1027a3a5c03c842d07da0ab461f8c4100ca58ec100821508b61164334867702e6078cba681f92a5e230a156c0790b52028409e8be7039a3a5c1f682ad03f23e5c0f1876f0b0a19a4336931b020e117c90695f51f99117e74b8e00855b028409e8e9726025d34033413d87da10b405082ad187e0194b1d845902e6078c297806708b6201c10080e5016e01e409e845f0b52041c1518f692d0612fcaf781452c2607e466281ce88bf3a5c7c3813d87da10b405082ad187e0194b1d845902e6078c033845b100e19a410080e5016e01e42d691eb239a17f409e88f126224c147af845f198d04f603c91eb01420ab461f8067040216b4216963b08b619a431b86e3239a18042fe84590a5e019409e8455091611c423a8b7f14ba32944b242ad816e01e401780a107da16a44af92590b0a078c3348a01092207e498d876f01ca041c1518f692d0612fc10b82ad028a426c16e449194020fb4050925903c616144af849110c62b0c2d98f5f260e255c9974a0192be3a5c7c3495f80f2124405085850cd2257c47884131c85257e03c85a90b0a19a474b80a1007204f4216845507da4c04983931500ca479c1008b3d01ca041c2a893f5264233343a6961303f23d7a248c8630922161433a8f9289233a5c050803907da49642c281e300a219d45a493071f1e12448928f8890c702dc74b80a100f20fb450085a912be) (q (ReplayFast.packedGroup 6 0x5b4c4f7860913ce012c055c4911f85012e2fe8681124a4c5c06b921f23d61b8c8eb91db01ea5b4c4f7802f0b36169430489e704ae09ac356819f06d607cc2eb81bb0096068c2c286c9084211d40a18b7f015604ac4be436b81ea5b4c06b91eb08fa17f4340892504d61ab498b82010dc627bc2cd85a523ae18244f3931b0bda1b24248847516322dfc32b87e30a5e0d3c6ca89531b210d3e4858fd503975abc7e9419f81ae03d4b6991d723b609ac35685fd0d0224948f586e308fa27bc98b921f005e166c2d2860913ce1bd42f487b70ba61b2432f86d106d6219423a834f03962dfc0cf86ef215a5a32135c0d70bfa1a0449285a5034e182431c866112ca15b4384871313fe289c50f88f306ea1da42c888751221095e2088fd5087a386a0d1c2d504ae23fa0a1c6c9012e06fc96d95fa80971cfc2fe88e72192068c83b82d305aa050c21091e5012e012c0df41fb84d627820e3d22302e207ec0e349f19ece3d8c4518fbe8af32eac2bc8b8c93cf02dc66a49c383c63b6a4e0c1532b710dae7cf8d7d06d63e8223ccf6108f23d4a4a9c9531b2511e61048d6e817711e405d449f9432127c9fe8b8e893f2ebc5d6878b175502ee05d849e83c3311c0f040db81b627044e190f91dd127465a396711bb1272e1388f5e91932efc4648bc08f431e844e587a50f5628e24e5ca050f3e281a3d7c7af0f52281206dc0db28563bba4e1c5430a6a3b9a4e0c5572a4614fc77849a3828e0372192c9c1064a272c13289e49343286c2a09574929b28cc51b878b1469247e5e18bc10f222e4a479c9ff14421e6c51343318f521e6451d432584de099c4e1431b803255aa18cc31906360cc419289f28637274418d89d2863326a44d18319135523263c58bc2881b10347b1488fa4da00a23d0ca3514661e84501449180c21242426c84d15b22af41348ace909b2134136826b1575213655a827315991e8e58987a3178a1eac5cb47a38f4a1e8c3cf8b948f2f1e343d18b988e8f09a44d04703941233fc6458a048d0f2134ba08b308d070e5443746518d7e12622e1ca17142a1e2c50c459782b219422c3c6fb2a41050e0a191f50fb907860f082570cc514a6b7a89f1063a0cbc4f34377974641cc5df879717250ce656f879315c1092e1258af1064e2dbc18f8b8285432dcc5ab83391759092e1cb970b15e1036ea858c9481af0a8406b906f0495035e1bb80f501b6035c78344c98e460c3a1bbc1df0495036e12580db03bf08a483540db81ae03d47b8824b0c1202dc26483770bfa01742278429098212b40e1925d03be035c07a8681271a28042cb862f1f861d1c7b0852901b607aca17867d1ef1036e06d8e688a53382c71281eb0a960e7433e90ea86ef17f402e844f0852070c3438221271a0dda264c0d701ea3dc4340824b01ea17f42d1892527b61c9423e8f7307eb0fd4a6441df97ba092a06bc5290496035c381925d03bd036e7af80f9186d035e381824b01ae036c0efc05d2276112c2fe92290d02077a06dc0d70e06092c30480b700ba44ec26384c9089617f434085bd271a577c2cb80db0c5d132e2b789bb141d068e8649483061d036e3a381a3241d035e125804500ba44ec265824b0c1202dc02e913b098e1324a9a844b0bfa48a434085bd0b2e0954990862f16660c3c06b80db00ba44ec06b86830bfa18b43a3888e86ef0ddc2c341df8b7a132c0ef85848a53092c02e913b0a520114265c44b0b7a2ccc201871d0995161e31890952a7514a6340824b0c1202dc22585fd271a0174294913a8347112c2e1858703461612447c44b271a483c2e18587003601ba06bc0d714611c0e8f6824a892f0e5499c424b84960a86b69888e849f1e242b6424b81ea182405b82a104965b4c6ae88f3119237aa125c703092e1c0c1508609016e17f422592290d0223cc2de8b33214a093c12582370bfa16140eb891f03d64e9c68b424b8b7a112c30480b716661a042fe90a5049e0074201848d004a1d9491482371812092c6ba842f129a00cc59f494d885e343c25b853917cd1c0e381842f0a722d4c48c470381ea0a84b698609016e23cc5a986810c1202dc2fe8703089e23bc9c68017004a24942d187510e860fac64293028e0724a470f424f8bfa1a049c68429280e539c4a6424b889617f4343938d245216f41278b3318ea100c3bc90170496124c2cb85ed190a1c0a5f5c42f17bd2f9e9a08458967f4ea48188b3e97cb10642854b3d891a142a150d6d3054203d47b842a1967a125c2a2868108a6017c2fe810905412f7e1028918854310a449284ad05412f66219936925ea4e2259ec0f51ee203d47e48b1d9a365c3c6c9486990d2020a58dc1dd08051786b2f85e10fb92b5e2a48832945f0b141e64a019e0e3d841018f52920b3c1c4828d6e92bf4dd47f4491b845618da07bc2a9020e03da482c20f1ec1228e29984af22c2505a447c0f51edd0dae1b58fa2892f03d46b744918256332448d4411885e10cc70f43f5913244c4482438d8d7e02621bbc5fd089e406421442978906223a145d43f092e12ec27b413d883a0e3431740f7985a028a07ac0f5145e0a2a07ac28b23b60a2c07a821f262d03d603c80f5163603dc07a80610516098c0e6868700f217f409e8297124a497459e825108a65b9482b88ff25b21c5c2dc84c721921b243a3812d01b50a5e09e80f701ea) (ReplayFast.packedGroup 6 0x2e64161831711ce2e2212bc7891e760aa453e8b7d16ee42bc3c98b78849f071c0b982210ea2549c7b18ec104c6073402587890f32168c30481830ece2eec37e824f0672578c84f831e83073d8c0258cf71b4608a40c1952b1d020ac2110c263039a168c49286372a364c1437a931b0a760a143d141c78f1225940b9859b0ece012c3c487990b4608845dd81c7043e086c7b18257050a0acc59a8b7d035e3c2212bc78906722e6436d94710eba2df438c83171711071e0b985a300961e243cc82210b361d9c8e186fd0c02071c83585a317761e2412b90872cfa2df40d88d5e84af168c5dd8bc30f121824127833906b20d4c1df825716fa06c46af88631e69093e3e5922317322df480d86d90362215c4608594838f168c3c489eb069e071c1a9833884434a5431b821f1ec608843b38bc317762f242e9879f0e5e0a145e38f35166a51c40d78b7c844308840258ff51b46012c10f821b1ec6129479d42298b5a08f491f41bf8b3605ce3c48229009642840df878f00f21e24114824f073e06fc0b9842f0a7e012c31684e723d6341c253462d8f1215b412745fd852a341c22691a88a0b4fb468344a79e6236643e08fa6885b3cc41548fc4873f0e7c316906a873f00b41f584e70ad9093e0df86de8453249402587890f32168c0df81730c1202dc36f8575129a15b437a930523d64f6cb36811f123506fe0b98789009619f433887990a7e10bc0df824f1ea21c9403c82291f4e3ed4b748d071b0e11f427382b589da041c39f424f8e4a1d5c7da822980f23e9cb7485051b0d06fe2d18637037e1b44b7496cb045506fe10082291232361a0b9c53f0f1206fc2ba81731441060e5ae95f1047a334a0b9c789037e15d40258799094e14fc1278671085e14fc0b98ec10f3a060c2d18789038e334c15a417383061e2485385a30a7e182405b86f50db61f2c857923f040208843ca87971b1e36ac1cf8172849f012c3c487990aea1e320dfc4a704c614fc30480b70f12012c21687670ce2168c3cc8bc3037e093c3a884eb09ce2b9c41591eb1a0e41dc15c8ccd17160c845c041bf80961e243cc85a304c64a544928637084615b43b4892508462f3c37a9471260a2e0468381bf173e0cbc666442d8dfe47b4217853f009601e43608201085a1b7c12785fd09ce341c6cc442d8d82012c3c4879900f21bfc253853f0c1202dc510842d049d1bfe8f684a7085e14fc30480b70f12012c03c86c10dfe1e643ce842d09ce341c7bb442d8b46086c4928423085a1da65ce82850ed206fa216c60108461bd4a3893051a0e10b40df8fc5062214a23cec2010f1a060c15ac0790f9624646cc840705691bfe3c4804b0f3215b437f4799ae5a428449246ff8a7e1bfc3c64795885e24623c6ca270f1a28922e9c5d316d62e5a360c07923da129c217853f00961b0412785a30c6e139c8f58d07120a24646cc46c18f12012c36085a30c6e1bfe37f81828ed34c6c98246ff8a7e1f2c47944a7894e1e543c4804b043e1b0429f86ff0aea1da2253c04b094e1bfe3ca87890a7e1bfa3cad5270ce2012c3ca887300f25ba47f08c671cfd1e563ca87890ae6012c10f86c10ce2087c29f87970b4618dc3cc879b81f603fc6d5479991e60d643e582568f2f354c9d18ef48f2b19c4025816f094e47b4025879518d6354a3cac7890a7e15b43c4804b043e1b041df88f28ed3087c3ab953b0f1213bc4648b39123d1cfe3c48add04ae2b6c36e8a488e3b045c03947098ce63d5218fcb89063e2df237ec6c116bd1bbeb96877f0e3a10a236fc53f14411b4603c8fa685631e2436082b116851a06625821f2a5919862478bb68cab0a8c57345fda5c611722cdc04b1f01161e0f5944c85630ac4a3882ed1745132692681f4894f1e243ab951f023e087c1df953d2e5a488c5ce44a5a772416c45c441da48248921bec7b10946142a1bbc4a714d90d3e8f591cd0e2a472219ccba306ee0ce43d6879d17990ce61bb8ba3173e1e545cd43318222037a15acba9171a1e6c5d7426985920ad42c3425786721ea43cc8aea83f728ac7a941e1938e07845e881fa83c3280c13489e4837f13bc0c584f6827b086c9fa40f5899240e4030842881af1e944e540ab80be073c02081be8097035c340804b08a617f4b69860901ea279c02f938d0caa2c62025d6d30c1203d44f380d70b361a042fe91eb23b62494371814306fa1a042fe892501ae47ac37191d713de5b4c30480f513ce02ac34085fd124a012c06b95e323b6050c3e59317040247ac37191d713de5b4c30480f513ce166c2d28257287e0cc43de873f03c21b2409e8d6f025633244d789b5094a0d3a198c0d70d0217f449291eb018e19820c1c183066228cc3ca8a368307289c5118793144104f620e809701c6060c09e46cdaa6a578232bc4230dbd195682a88c2882f12ec20b434b82320d2a074c06301d1188e0a98e2a8177006405d45d38f4a1e5a248c6fb106910b625f8dc8884309b436641f3859a07ca208c42d08210db642c892e865b0db4196436b80b22c2219bc60916410a4e1708292853b108c3114295880e2ae2135c059053907ce16b8a9c83771bf4b4f41a3883e19520cfd3eb066d060e0c182948097035c2cd86810c1203d4b6989e70bfa476c8f589250dc6012c24387430d92050e16c81a2809717f4340892501ae47ac37191d701ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0e9834f066218b603c8d6e8ba74a8c77e4331885e2c3a11cd4af11121fe4822400b80163dfa0a4d1e100d5026e1548f348093052418483308017074c0248239080e540c04d835320e2002a08dc569052a1b5c893400b880e41b42c496cb05ee174c08d84af00e60804005843d1f020dac465903c801737b40058e2c823712bca81847d01ca046c0878f6304161ccc26d83c9114e19bc8188e89277638b22e9cf351fea23d4713409b880e41b42cc802d013613cc95b816513a226e2279d6cb080e50ea04dc4072a060d4c27984072a0611f483685892d960bdc6ff919d20d600cc07282012556026a279d6cb1e6a3fd410381eb056a13cc713459b89d246722cac82f106220540b492b88b2302fc4c944a1895e14c439984d4879f134494d93608473074c9458f6e839703f4520409b81363bb2005c43b001506de07f91d5115e22ac41e8ee32309026e257843b207a234482c800b036e3a8a005c66f03d60044005404981365b2c2c883cf0136074c0248bf11abe36945fa81eb0396367414a8b111ec608d411c41cb97ea2fc420384af0a62072c6d191af0896507c45f85bd2eaa123468e803122ee197421e82370eca20420e5c66f289a347422693d313da011424685b10396211c67441cb88762244449850d231a53ca024c5910136101c0e9916d0ff640c402481cb09420a2c8b687ff02d238b49c48f3a89430f3c337919b13b638bc0cc8234839745b43ff8ee31006237c203953527a62a8c9e6893f052a56840e590031e763a2458882a3011e5aac7b141cb889a101c4f685b1008a1652024d16d0ff6015c20384a1039601247c041cba062072c8cd8e26894345b440188df079e101c4f68aa30b621284022844d0b2b4a3ca794591879e02fc1178982851722fc1a99034839719bc2fc892d2541026e0e98d0303a6026c2c885a9005e45b43ff81691dc6072c1f5847d05163f6c95c82a3020e12fc5888f628397074c8b687fb041a072c44094af03a506662b4811f07861d3cb0081990fca0bfc061459183a6340c8b687ff02d20a2c79484a783d601521aec5eb187617d2005d03d10c2002c467409b83a60d7404d80bf094e15bc2c2c53d1325129e2d4802f07d614f44cc8993132a139c306899c8137074c1ae83cf013614dc266856f2bcd12960b289d113790d766a589c3051752a48b6409b879e074c05f85850b2226644c18235013650fc4c8828b0c1a2674276874f12fa03ec6d2428b891e129a04dc3cf017e260c11a899924c60a2c4c789950c1a26741ae8361130e026c4be428b817e0f3c2c485e30bbe12944c789991306266c4c08235094609cc3a7899113160d541454591a516270a2c2d28b1fa5129e6c88abf1e5112966d28abf1e791286b578ff48177009c05d43cf840e08346af42bf817e2a9214ec47d2571074e7ac82bf03a63df403c829d202233c46828fe50ad20e7c14a84072d960f3c08e934f20da13d42438741224d0f3e7a28f670406101c11a89d48703508c5a2429d857e074c8388f7d053a19ec03c82b307010e7e9c08b110786581414a43818cf6365470f820d2c050a767be81d3057e01e414e84072a6a5b2c9e993cd052a0e046d995eb1e910e0633d8380853b365466e8cdf053a04ecaf58f2c87032c4411a939516b10afe0e98f7d057e0e04802839f1c6e01e47f296cb17b23d121cfd00529a2319c74743819efa0d3c13e4353880e16f4225938717ad0bde0168407138a41b4a8193d30b32031c24842bf83a63df417b90051b5e01e47f28407057e38dc18fc03329b2014450942bf880e113455193d3201e19d42188d05063e0afa17bc2f7069e3df2024c5bd08962f5c0248ac1279a5d542c2434f880e19ec509431fa79a16a44a08471029b126416382d3029a4afc59d42f79efa19ec03c8d951fba5c048b642bf9e8a15143e041d39efa074c15f8fb705ee01e47d18cc300ba02f40da8407052a540c05f848722c6563454842f79f620bdcb878e1085ef0ad403c8fa2857f3e347be867b16990ad62268407008a0ffc2dd96cb005a50ea0e9cf591efa074c6d782b51c6e01e47f296cb1e8a49243ff816927110ad603c8fe51b5e2a8c80786752d963d14158c1eb0fbd09f603c8f7283a73df433d81d304fa01e4158829d0567101c50942b18562011e20388bf235e005402392d507c90ac603c81e3281a387a13ec27d00f2095c14ecfe71b2a0a66106880484fb017c33d80bd08a62a8c03c8cdf1b2a08344ed90d115f23cb212bc4072b99074e7be867b0ade26ec510403b841a19bc2fc8241087e0dec5ed90510c8e424c96294610c8a074ca08803b07020afa127c2990942136a051c0a304534a6c26d4221809216120e3c76107ae45020dfc263039a086c8a18228830705cc3c4804b0f32071c0df81830ece08843ab824f0a762aaa127c789215e0ce417b8ee1079d08863b3853b178619cc0e68cbd03dd060e0df804b0f121e642d1817319ea33dc29d81ef0eae1d447b181830442089c8f58da308fa0ad2110cf630572095a0c1c04b19ee33d4318829d030507be2d18925260a546a0dfc78912ca06fc0b981c700961e243cc87670e122f0a0e3c53b038e05cc11087512a4e3d8c02587890f32168c304824f04360ae412b876717862eec5be82b1178e0ce4142827d166a2da40d781ef10821642158c7cb02e2) (ReplayFast.packedGroup 6 0x117e920845e8dff1bfc9ae47758eea1e4c3cb969d1d79034e4f6804500be00b42c1950300de07740698a308f2f1dd4a1b87750f261e56b4e81e28f271e3c7e48d792e2a319c73246818d321a02217c42f0a6653c23c7c1cd05211dd6b8787748f1b11547b681731ecd1de6b4889188e2300641f343818e22112c2038ac107011c46346844f080e2f5c2de8ac1092a124cbaa865d214a1de480b91270bdd167e0a584c529c2438c024c83f012e167c10b84c500921c44a704775ae261dd43c6845500963f2469147758f1a07347e4877487031a34203901507011dd603c8d1b17a6112c2a287750d1a101c5eb85bd202a5d5433b8ba90cba145c63c478d9f9234923bacbd3202a349a3b4c2151a291d766338dbc8e83558c94d92668e7f101c83685992a0601745eb835303861242391c0ff0eea58f2384d71100e51abe53487310e4e1aba079c4851515033e07980ce8dff1ff444c8ce48dfb08dc43f46df8e4610a236cc3d31dbd1b5e08f84b91256157422790df28b51b3e09795b08c8b14cc25786448d8301e46c940d381a600a2171c7330a8a0b8a35ec72d0e5e3eca0fdc42f03f51ac610488d28c2f0aa4083809c86d710cca0b84af06d6225a01dc20d0076019a03ec07d0bf709046bc403b900600ec3fd445780f23dc2171c61705c61064a1c84568bbf1cac2bed33110024164084917c8a8310cc2178d208a6f01e46fe450f8006205a1d8c3bd07620b72279d1b307d5093e39983d9096a398442f8883114e093a252c0791eed0e269d18f7083f710ccb3540f1811e03c492241d38236457201ec03d00163d6a0ccc1d3001600f47d6842f1b0a06648628eca833300f40058f5f03a607ec0cc8fad0a72361421786b10fb23d420fdc03d00163eb40e98fb30a6612bc9be8d8483333eb403c8fa4807b0664016805d0016074c01e838903f616021c4c02d00ba0e240fdc045080e41b42be84f2807b066401681fb0016074c01e84a50a1e374c95b88251b7d143e252802d0a1e04e495b81652229143e29c842f005a11648ce92b7112e03948448e40894b3b14706853d233a039408b96bb1cd500f60fd800b007a0e662c089a10ade0dfe2038a0e82fb5aa42a088a2807b07ec0cc800b03a632ec65c8ec51f52383429b803d1ec615bc81484a4807b10f429b84af21da00f445385f92e0d00f609c84af21da041445388b120622244b838c1f24ca50d403e850f0bf605f401e935506fe0e620fdc199001607ec8388f5683f7002c0cc8f55099a07ec17b84348a8308049bd4435ae1e37e21fac40706a6540a1c4d28b1f3d066600581d3086a10bc0cc83891a8a150403c8d7d08b2225c81894c71a2e0fd45a643898332074c21a800b2d623aba0ccc00b1ad60e240058f5f0332177a358c569073d177e21a85df03a5182e5f193608bbf10bc99d85392e9a24622c0c0791ea514362688823236910d60058f548713002c1c481d287eb2a8c65743899eaa0e246b543e98df210021c4c42f1ea214e43ec403b92ea237c818803a869f01e468d431f81ca01ba182c43511190b3616782cd27090b968cd92ff28cd0ace286848d06090a2e225958082371f941c487da80a32c2c033400b80a20b9400580791ee902ce08b830b2aaa39d41b380b312b10146028802d05ca33c400581d30566101c83695030b320d4c279811b0a72467495b84e902ca28844de8e670266160208dc40720da16640169503090e13cc1a9811d051619d48098d0902350a2e1a984070a722ea42308569112e40c414542b380a20b9400581d3080e540c1a9910705ee0acc18f86751e962f6471e431f880e441ca81835305ee0acc23e86c0856738c47a0885320150a2e71f919b20250146028945284430114226936b2b9656748c5405185ca33c4005840700a219d41458bff1b6a5d542258aa30b7a0882145d6cb080e0a2caf58f4a80a30144b6582e5056636dc6b28569073e07ac7b4823516960d3a159c0512d96002c17281d3085e14e43e08a210ad23d32028c051080e132c0054051880e0b9400582b30cea01446d48db515460d4c69194eb17b23592028c2e500a23da400583f503a610bc104891880a3002c159867505ca0fd40e9842f0bbe01446d48d231b6a0d4c8ca8bd90b523592028c00b05ca074c217831f1c6200cc0288458863f19d4203842f063e0fa41e1891904e227f21f4cbeb1e990c7e203802f0b520fa41a9831f1c79177e203941f1b6a5b2c5ef8f4a87eb002c29c81d286631ac435e42e58662002c0e982e507ea41c40f1867b2732228460f85410bbe0f822f1d6e71e0d177e0f1807928be55647b045b7a22637f21fac2e50662002c33d81d30c161b5c0f1807907ea5b9c79543f583c619ec2a084af07ea1b6403c867b2a06177c2f185cd0ade25c44b78bbf165e2ef45d9923b0d9e52640f488fb0b6d1b6623e80ff11450fd69ed847d0ade0fd236bc1d300160cc4172860b18211b465ec8dfc87eb25c44b783f51771182e2d493db08fa1b421fac3f50c160bba368c0791ee219ec360d1ad11451916b7b93da85cb0cc4b6583e10c8a5b2c198800b03a6101c83695030b1211f41a9867b0a720b9445180e500e60804b5486479c0e2f6478842e58cf63804651974705ca3e22322c2b50661135ead784d710d918c66dc85691b550e06baa8c78869f2c1415483808663)) (q (ReplayFast.packedGroup 6 0x5b2c6f24287ac122012134c00704d21f547c7426983f65b8c0e0c669169214e418341bf8ad21a8c1cf400788aa06fc0e082691a4a348429c8007050e15d41bf42878cda101c3518a12800f3484692866d2736225c448889f11be14e42fc81fb023e0c4c69387670c8216c420396dd0062001c200957b091a24fc68792390a2109a60df81c11aea00cc14382690cda4f046a94287850e19a433686770c620e7c6dc41c1838234946908d190cda0c846938313017e1a8c4cc43218ed21df2189c5390cda15a420386a3175107060fd8033038219b46d885391d9d07060e082878066443c9cd426980665be43ea8d5283831f546d841bf83f635cc0df866d2d96401c7a185392e4d06feb718e00819b1ae40df81c10199098637d83e88383115433481c103f60984143831304d2154429c901086271c2c6da426188aa19a40e081fb0e9e0f0437b8313052a2c4413042699232080413443139a4636bc14a8b112cd235420e0c21f0826547ca948757083a107c300854d29ea27e408f8575043e0f04b1c81c106260d92066c66903f60334190426984d21162190cda9200a38c422f8b49060f24641008268850f38f43388e3e837f1ae414381fb064206fc7b496cb060e4e2c93c8c7287f3248c27f430792321164107889b2c2a37ca134c89b02d2225c8189146837f19a40df84071a0e168c36f8489090e0c1c3a1874b05721bfc83b878d0bde0a141fc41bf843616b40df813d23ca09a220ec637147a18cca9d854d09dd0c8633483211ed2348c6da8daf098e1c2c20396cb1aca0aa4b348d51079615a438082b916e50c8633484070c9a341c2d196cb0dbe006c244848709ce13b43a1874b060e0ae43c69077064214fc20e432193622e141908b728dff479456095f08a9b153498242879f0e19a40fd8d73050e14e47c242878c9a00642d18919040218dc4858b7f0a09098634093d1218a377a0e0c1c12106098414343698b424ec43a683688d731ae40fd845b113605a48898e048bdf4c6c8a485ee8dbf168c6838407124a574456093048d73101c34c8a128a7f2ff429f8c0c8d0314e42a98ef88a9b0f7c56044ff85460192263c5391b5d117e29c9004886b14e44bc442fa226348a1ccc38b01e90376a70879c815302a406e8435073201e42178c671cd110bea688794873301e47e48d7c829b000c82f40dd815210d455180dd080e0e642a68c6c81bb101c9e9848d13da16c402284cd05ee03740a684c7086210bcae1823709fe4da2217c4cd085e08dc22f84ff956e13fa217d137025e117c44b889112ce10bcba98d8289ff226444f87fd11be01946c395d91b09053606e84cd05ee101c4f685c127a611340229535039a341c063847109164fb437584ff029a570c24a83b12e22521227fc4ff12cd037620389ed0b824f4c2268045028e484481f8f5102220374ab68bfa88bf117cac140dda57e03722d5d5cb0805153626684550a990e6622a84cd0731131e6338e7281bb24fc24c84c701b915362a68b7a886b02a421a44c18866115402584fb0a6612bc24884c12b7514a6246849089831154334867703311246818889100f6142c11b957888bf11543348ac303310f160ad8a308633056c81989548283183426e40b1992e4f9c2d5924081531dd405481410162034e20380d281631dd40a080a9039a0c6405843b58e421b7a18cc0a902820c64b4e8a3119ca22644108622863311540e680a902820c64266856f1376164218cd3eb18960b1c31c838d09321b0c35f8a3108ee113402f83190c1259ea1c6c40727a50c669f58a31025e10c4246838d0d02042418c9368871b4fcc34087988633226444b87fd112201942178dae85df16ac22f42e3880e4f4c05c89ed0b8254d46838699037a11c40fe9297093106f62038d070b462b442fa40b1816213345b2896681eb0c3c39080f481634fcc02295312072312c1e2805f099a332409580b1135626a41638319062e0c744d38d55136e0abc0de821b071a1d820a0c14105c6087438442e382825c3c171969d207e3752171d7150eb9069615c80c709220cc424587610622492c23a8529034a0ed41e2888e82833f240a042bb9fa237920a0d70f1a29033634c84071a0e19342d1821f06620054b3291dd0ea502a622a8797098219b435c8013015241ac016806f2eae5c5410080e505c602c66338e5881531ae43cb845500260f64260866d0bf21bfc21880a9019a35d48f1824d0f3a51746968e61113102a635c879708aa575400984c10cda17e437f84310152319c69640a9877e0c5403a84cd08aa073406481470222465c456819501620bbc2b687890d4625b44b0894705760dcc054887710520502177c3d905de0efc266845512f22ff423092fd112e12b425a88811a7253940a38111232e20fc2d881951346051406182fb05fe15b404b86a3224e17b235cc7970dfe13046b7906b043a160c33684311e0e4d4c22a86b91999130637f84550f26004c26091ed2e2a319c73144c188aa004c02f8639099a35dc34c85a30f5211440a9941b23c6057c42a8015049a0fac85b87ad084613049f689248f5b054c22889490a5a158c3c047a99aea00e4917848f110e2294601479d82a6506c00f815f08a21314a4d969921921afc4e0479998ce34ea3c9c6ff0f251e5e3cb80790faa37f23cbc6ff00f21e4e7ba91ed1add) (q (ReplayFast.packedGroup 6 0x2a60038df9000e027403c80a90382450c0e696cb0b5232dc6be8fa5047a2c5c93c847900cd070603c81c084fb047ca7641c1ad961f547d340a980f202a47a984b9039a11242038ac104d23d6a054c0a91e0601e41098f530c12069620395d281531f546c3409d8152001c7ab4051842a513a003c0a9000e014404e81a508ae01e40e68dfd0d1a00b402e845304a245ec8ac88ff003e467472a84e327b6173429041a5834a115a04ec06500a3001c054805120d608742c1845720e201e404e8f0708aa02fc4c382a91999027615c84890dd1014600380d3000e02a40288457013a01e40e08ec11c41070603c81c125de3dd20e0d07103c601e49548ec11cf9027683881e300f200b451681a51c4638542188553029a4f1444c88a101fa05d440a8c1f01390696838940d03c505ce8cf80a480a3001c054805082c704c493892a6813b02740b1818080a30734016805123b243d405f802d145a43d402e8ec1080e441c0da8f6920da540c15c8487080e29ec0b98681151e139c2748a95067629120b9c407089212e45608429224e1c5c3908a9506462a120a7c29d23d501460a78051005a28b487a8407220e06d415c80bf02e60694a0681c11be9069601690f50cda11542a993e282e700b451690f502e61f547278efa82e7373c6688dd480a3053c0e6840720da540c2c4847d00a2543c0b9940f2d52226444d8201102a05a403980e52571053e0e6814e82c70cbc19595fe829f053c0b781a5017e101c83684491582540c243912700ba12e421487150e4200b451685a7220e0ae40b181c114f62a1454a83231e090706a068a7b055238620b1c40702de41b42248ac12a06121c893805d097210a438a872111da1c6c2fb802d145a169c88382b90b1219b4a5e889902ea57f4309820100e613a49ee911b092a436c0b182d1070e07041938f6d0e0e155c2bc41a5880e053c0b9866d02de41b42d384492a0602fc245849307f617245484173a81a38ca0a7c05111da017422484b90852101c8368ac12a06121c893871b0e2a00b451685a7220e0ae487a814f0a5e4f7488d849521b6058c168838703821c1c24f8f010faa378a0a7c14f297a4ef46f0414fa0da162444c81730402053a0b9d50300e613a41508eb0829f05d46a740519d6e5c54203906d0b4e1664a8191070c1200b402e9757034a385c3ea8fcc800f001c0a7825100a20734148817303c6154c94093c925f107be25c805f0386114c03c84550096407c871801f002a04ec698969107ca0fac03385cd0bb6449c401865f08f6250c28b84f282e7001c551814f800e01940a781e3281a14da0a7c00700ca01e46fe800701520144032845700f2115402581ef029e393c7f2414f88aa012c34681cd0aba053c0b941ef80f224a410a81ef1ec21bf49d341ef80f21154025969082e72bb47ca40518152001c02894370c59014622a804b039a014403282bb02e60d3c0d6c03300f2365429c93ce82e70d3c21980792dc646dc33b812f2ab901960e6838080a30e0436040078152001c032845702e601440f181ad11e201e4a93890500ce1ffc3fe81691dc62264a6b80fb085a1aea0d6c1e3035a16a4882847d12c603ec940850f0ffd06b625280790862154c3bc405188aa014447881ad11ba01e41529527120a019c3fe88991692257a028c0791eee115447c88dd11f201442d481f9220a0b8c13e82a30a72242a028c07900a23cbcb48880480a323e403c81ef2d2201420f7c0791fa23f920b9c1cd08ae0acc0b988f100f235746cc8bed00be549c2d18699017e362c15483211b361d2c44581ef2ba24c142ad828707d6048c00a89872a12508c17686b2864319c44cc417380f205ca0d6c15f035a28a20b9c455054a1a645148d9b02e63652159c4550566078c03c8d9718ca3662189d5c911950ace22b82b31af10c1ea57848f16b50b8e25f81132b42051c0a29649123a504c848818e85670acc15dc0791b2d0ace47c8d6f0cda567c6ba40ef8992019a032c007015207340778064850f1d2c34e828709ee2c54b3684bb1a8d0a1e2448487260a48b42ce91f281df017ca9a84070bfa03bc93141c18d46156c1db8c8c837f31946bc40ef880e27b42dd844d00be54d414a842927a64fac62582c70ca2181a032c1cd00ca3e1c226804505c6020a032cf8908aa319475b8065037e4fcc33684311f0a14e472f80ef292506fe22a8c6527d63ada032c4551b5631946a693eb27e6369c69b84b7146204bc6d3866d086210d49cd889f112e237c44882b2800f02a400384570a6e01943168079037e23c47ba41bf80f23dd4a9389051251019603c87d51eed001e00380a9039a01940df8e01097211242038ac104d238120dfc0a9000e01940e081cd050e12e42248407158209a493196cb1e1e4f44494855115e606fca4a428780ca07040198449080e3e1c32685a30d3200541fe8493037a14140f289d90c6d01960e081cd060e0aec703843100ca43146e84065a97a22643fe806508920a1c2cf82a285770aec703430783825b2c3ea80332c5a249a0e0cd1503821f546bc41c183823452134c64d1a0e005c8d441c19ae635e4a2982690ce20702134c033009e05a444d84610aa207066bb82a51af5001e00380791bfa09f429c862d03f607040fd963b08b9033603c87d51b31001e05481cd019a001c1348e071fa2) (ReplayFast.packedGroup 6 0x1c03c82f31c3a214c79542f3800e01e46fe854505c907be0038079002e19ec30484550b52441423e81ef284201a422d8899112e44c40ba903105c6466c70e914f1c290b8e00b80070cf63f848708fc483df01e400b80070cf6182422a89c3289201a47b08d0d1ee102de05b81ef223a01e422a82999386096c130c00700f2098212dc00700f2005c33d860908aa16a4a2f910500d211f422d8899102a3d840a6959483df11440cd8007002e19ec131860908aa07bc0a993132eae28748f1906b00d230441008237002e001c33d82630b52441412c90e9058607948f79276839f270cb4e8f70833701b403c8d6f04b6073c003801704c6182402e84b9089e00b416682990aba437c0cd4299805a12e4227805d07c24adc16d8af684b701b403c8d6f039e447405e800700f211544e180170cf6178c88e89c30972113c13185a90276517c88290df017e332c66c84e901fa290a0e7c06d0c5a115c12d8299039d0a8600b80070cf64de444c913102ea135a0e7c1cf000e01e43688f06853301e400b80070cf6182422a85a928424f6c034847d08b622648988175002e001c33d90e11ec1096e03c8f7104b60996003845500f2270c130c0170cf6178a12dc00708aa01e44e180170cf61824a2480691a1a3d820e7c1cf03df01e43ca8f70839f02dc003801704c618249a8815f089e054c8a99313182222742d493db216e0cc494c81cf24ee0bcc37595bf0333122c239852c816f01e46b7806d83de02dc0038017041a019c3fe889900c6066433d825b097243fc0f18007002e083403387fd113201e433d8609272e01b458890fd1c49096e05b8007002e083403387fd1132018c0cc867b272e01e4ac18e1c816f02dc0f7c007002e083403387fd1132018c0cc867b04c6182422a81ef0aa200f412d868911ae116a12dc079002e001c33d939b1fd107be0038ceb002d06e60038263002e182422a851f12ca0696344803c816f001c00b820d00ce1ff444c8063033201e433d84550372069403180b70b5200bc02f819902a607bc2ae914312e64cd41f595b1216e11c4167915e83df06940318007002e083403387fd1132066403c867b0c12116c036846121ca14bc39295e90a8a43f47f141a580c6001c00b820d00ce1ff444c819900f219ec22a81a5037343fc4e141a5800e005c10680670ffa22649e581a4830f16648ad40b7816e066400b800722da1ff444c867b030e017c00b800702a606940dc84b909ca25cc99a865b0bee570c0f78041174106e68b687fd113219ec0dc85e5046e570c0189214837301e4ac18f2a834b45b43fe889900f219ec30495832bda01b47f089571fdd066600380172d96083430482630349061e87f81e282ab061c2da40b7802e0a64003406d88aa01a4191401780f2005c7ba8079002e11540258f77000e02dc0368079002e01c4783867503d64f540dc40b7802e06640038675086201b403c8017016e098c2d18155047a450c64c8b1708f254946b7406d80f2005c22a804b00da3f8412d845500961e5403c9757207e3f12036c06d00e2096a036c00704b6005c03c806d1ee2168c33a9409113605a42188079094e3cb48d6864480db01e47b8802d0cea01e4a048897113640c40b4919b04c2259c08580e500da3c82130c67500f207ac8f893d51bfa00c498981e284b7005c03c8d6f00f23f247b8419988aa012c252415580f235bc03c8f070cea10c41029524803716f4baa86890542066200bd6cb0036055400b9053000d066e02e819a82ab5b2c00d801706ca001c70280b70e7e27a419d401bad96005c00382631646069200bd6e9000e0d940aa826308aa012c12d80b7080e19342d18d07002a005c00d895d0912098439e86c9248248b43a1842b0dbe18d4334820104ca278ca9285fa84cb549468a4155add25b2c0aa8455080e132c68385a3080e055422a800704c60d94025825b04ca07941928455142650bc34a8e0105c61e0a192c40708aa012c33e867504c6278c133826d13aa27f41158355078626b46dc81092019099613184550096096c1328695100d099613185f5064a078417c842517a90556a2996cb000e0d9405b844904c61154025825b080e19346838ac1002a0ffc1fe85c1092a124c568850506d2284c2e88265076205544e442659392098c11589e304ca27521b4c5a304c61154025825b0cd2246c18a83b113c6284450a842113f90d9602288bf04ad0d3e72496c484af001c1318256867738f47a58bd920150c9e6b38bd91b550c8e35895248543113c15043218ffa45b2171c5330a9638ea15dc11f043e1d5ca9e90d91f3613e2159c21f06d21d3434e85e127cd0a9e018852885431dcc344865c844312fc08b92b7054e13d2054c11d125657142ae84b900ba113c86f8977015224d20eed29302f5070634c94ca817301142268a3110d202e458d91b88153017499a860308960474ae2855d12564aec4bb849318b900a60168d01005a011402f84072a0627b49e9848703ba125401488ed01310276016805f27d60882003c0a9000e027455185808153027400382570b01027600380a9013a01e47a981c11bf201e47a9802d0c9a0a847ad4287805a193414342a18faa3d72143d6cb07c102a6003809d015216040e0c1cd003b22fc5eb8407002a007437d83e51a620d4a054c0071bf202a40038e4f1eb1)))) (q (q (ReplayFast.packedGroup 6 0x26c0b6825d0816494c35294a108c618e4205802d233a0f94af9846f018e50fc7c38189030a1dfc5488a8d14ae2a5c3358507201105b66b9809b813605b20fbc1eb064905b60b681f71ba1084609f943f08de176454941f792663aba0b6cd4304ae0516352840b08de04fe2cd9502813741c404d81ee8193084429240afa0f235f2056d60d2e19026e04d94bb2a6e18d40568d171a3634842c68d12815b18d43228567081654dc1e38b1f08de1a8434b857b023e58748999675287e02b4318814519ce04bc0fb40ad9526032409f80af015a05b22bdc645046a18b42bd863102260514a7c9675093a2c8c5aa46459b06214c6b146358816452a318cd2f10a634aa316cf5110a6356a04dc56716050006000809a881b000420642ad80020ab22fec0012a2117be000876e8bcb000465545e380022b2a280c0010a01178600088e48bb7000435545d1800259f22dbc0012c3516d6000948c82030004080459f800255122c3c0010dc116060008c428af300047ff456d800233ca2abc0011ec5154e0008bee8aa300046d1454d80022fca2a5c0011b4115160008cec8a83000466a453f80023bb229cc001193914de0008c248a67000463d4529800231fa290c0011a95147e0008d348a2f00046d24511800233ea287c00119ed14160008cee89ff000463144f9800219fa27ac0011e7113ce0008fd689e300047bf44e380023fe226bc0012001132e0008eea899300047d644c780023eba260c0011f5112ee0008d9c895300047f944a780023fda252c0011fe1127e0008d9e892b00047fe447f80023ba223cc0011ff511de0008ff488c30004801445f80023eaa22ec0011d89116e0008eee88b3000465044578002397222ac0011d0d11260008e88886b0004728443380023a12218c0011d0510b60008e8a8857000473c4425800239aa210c001193510760008f54883300047b7441380023df2208c0011f0510060008dfe87d300047c043c18002327a1d8c0011fb10e7e0008fd4870f0004794437f800236421b5c0011fa50da60008f9e86cb000466b433b80023f6a19bc0011e6d0c9e0008f16864b0004751432380023c22179c0011e690b960008d5e85c7000479d42b5800231f2159c00119010a9e0008d7e854300046ec429b800238a214cc0011bd90a1e0008c2084cb000470d42618aba12e408981450296339a12ec0011ef5096e220802d2e72467212bc0011d69084612e852283f735944078d1283df00046b841e3aada038a0e7c72f0db106e60828ef2835b3d4435e8f5e829b12fc0a6419b8ad206520bec4852d79053608b84f4823b08446b640cd88a6056c48a8e9e817b121425440a3890a0aa43914093856615b203cc47f0fd101b615484b5011e1214051406988962f5c2de82a7117d005e24c847709e1001e3929572800301e4036809300d2000405e8007008e06b468d400780da01a405e8079163a005c003809300da01a405e8541000206e49bc889b02d222640ba88970cf6098c30484070b7a112c45f8bd706a62b04a758031091a4f348ca97550b12033408e849109821064a0c8614823b47c468940cd9a42358c5ec8da6817b01e4036806900022a8c6b7400180d201b403c8017017a00040668d1a80035b2c2038001002e001c33d806d012601a4b5080bd023a11541318609029a05f40f589330a724f545098a0f2b8234420bec7d51a25053605e806900da005c003867b1a4a528c6b34001802e001c33d806d012601a4b5080bd023a18241328001283235842c38d1e8003005c034806d000e19ec1b584af282e344c44b889b03d60004186411d9a4236c46b180330482081c0f592e0817b01b4034807904ae35ba034c069012602f4208800700f2005c33d845b113605a42db40bda5a602f40038263002e18241f040bd880e540c0498353012601a420392d3017a41b42c4811d029a14e4003801705ca5aa41038dee829b540c23e906d0b12005c003867b0a6605f208ec19b03dd02f60fd906d0b12001c00b867b08b6226444b889b02ea40c40b480bd207a466c1038df0817b38e49c48f4680d3078c229805d000e01e400b867b0c1211540168aa3023a16a4882847d039e41c4a2f89c3017a01a457b845b199622640a688152b29073e08e85a9220a11f40f18aa30126001c03c80170cf6182422a81b9039e5d5c8ce806901ca27c41508f70839f115403c81e31546073a0f1c1e300f2115401490710531078e04982b511ae001c00b867b023a116c4508c1f113605a444c81752262225c2d4910508fa01e422a825b03c65d5c8ce82e301ca27c48a78f7084b701e400b809304b63dc47b984af2d99096e03c8fe71fc20b8c97b8ce11cfd047604982b5000e098c00b860904c230440f1409381265b2c08e800704c6024c00b840704b509961938d2484b7182419b95d2823b024c08e800704c60a1a014d6cb00510476049811d005a1cfc203829b07c907be00b80070cf63d0ca518e328337191c003411d8126005c304802d080e0f9c2d3859907ca017422480b7818e122c30384730851024e036800700f2066c05b80931a3627a46cc409383de066c00380170cf6024c252843104ca0474039892b04021c943e9409383de066c0038079002e19ec304845528be096c0348f611416078c22d820b023a2264049892a83df02dc0cd81ef094a) (ReplayFast.packedGroup 6 0x1992127c24f2eae1242127c4910aae01d40b7806301e241acb8a82010a0213c43168033087e01642fc87330c321624836840708ae093c20c462d919e3b8c314c4d108ad17962428420892305bc03a803e881310f424840b980be02e206ec3c501b9071e01781c6860b0f6418240f7841e03da1fdc40907f502f62a480bc8a3b23fc28e426b8ad209aa0f9c4050cf9002e131800a830713ec0c140bb858a07ca011c02301750d2e3df804a86171a14025427b89122bba135c69515d100fe01f8249a97600ea0d0c7170eb100fe01f81a08483083427841a1887e0c2a01fc03b007e5b2c20c403f84c60734120803b005e18e41f685a903f200fc10d824913d500feada84f1007e06840e4cbe10825068612e85a9005e0fac243855d03f210fc1358217023e09ec0e4922112560d2c0d082a328b61b3c92f426b8aae08544944241807652ec0f741f5890a151c39584208093131402494e081a31ccc08584db114e22ac42f8ee3001e027a01dc1f5007603440fd8eb727463ae2068c0d1088619fc0fa80d1007607ec12082531d6e3aec8428ebe8483094c7528ead1d5217e4335872b119a42fa0fdc03b1a8506f65d8896b0e2e1d649da85a707c500ee13580d103ea09040fd85e50076081460e403b9e1a4e8c205803b0066466ca558697101600540b48885295e3cac026844107fa07940de45e581a207d4135824103f63d649d18f5687bb3c649d18f1a86fb17e4109866b128907ee0fd885306f90f062e091df037a0b1c0ff437d86fa53f4057437d8b1a360c29884af081610fc02c8d850bf25afc6be84411f8e3d7c6c4866b0ece19f42d8864111b2236c89888b711660df44fb41fb8b1a10fc6ac8d63095e14c48cd880b101a221445b94af1aba110420281fb29564cdc00a856b07fa5a8c59e41fb880a35640fd85b10cf90906068826b03ea15842218253295a0f041ee824110a63d7c8428f5a8483158422194ad087e179412094630b1d17962b08443295a102c233866904a63c747af85f90e562c8c85f43dd88861584a568d5707ba23d46bb43dd8ac2110c12994ad08160f047af8d890a8e0f72210c4b509a24a6c26a43dd88ce25a45d687170c521d6437183e28783158422194ad0b1a00ec4298f5680773d0478c8c87190600ea135c26b01a207d41e043a98fc60ea43f243c1853e1a9420594a7294257cc235841f07ba1a9433691c3078224921eeca1307ba4a2c7ef866b1fc50f76802866b201109ae0fa80d104d61a7c20585a30cda57cca0595d12cca0f06063821f239109ae0fa80d10b1a0164352840b294e11bcb0595f304d6365c6d78db7095e0d8a135c4850bf209ac6cd96bf1b6509ae335872b174a52045d840d184ae07d40f780d104d64d743fd903123361072135c2f310a61302068c1ef03ea0c8c13580d107b6087c34c84850212168cb6b863708221c942a3890c81a30f6c18a848502120f04278842104264cc406896af0ffe115c2098ee3159253821edc4850bca1ffc1bccee3070909ae0fa825c81a317e4242843f09a212d44098ee3103a09ac068917f11560f741ed83790d5e136a2f2c40d276e155a1c2c40d1dca155a0fac38503ea026c35c85e50cee19c22f2c0330c2e214c7a8840b0ace047c2f2862d1eb517962b38033087e17e4109933110061fec3ff8943206205a47719173009a04bc2f292e90c3219a43928ab308cd1ae604d838503ea1ae474e8c53189e19dc01d8ea88d73159c35c86bb0c5a24cc78e46bb88161aec34b94ad11c611044998f1b25163c5235dcf1d1e263da48cd810728ed1ae66138f028c5b1a5c2d194ad0eae57421c2c1f5070a214c20e438592660c9a0fac09b070a1a94205949d017e098c0e6862d001a27d40fa95271d6107d6352840b293a3aea006c20f2772200c3ff883d1dc607d44a7800c8c5b102c471863918aa3a9c9458ea108820a5467182691d5a3aa433587670c590e1604d83850646549c2ab80330c2f248c9dc438581360e14191400d801a185a2f2c589035e0f8c1f3847d003202949b182a2870b27d4278430b8bca4e9215cc21500d5084608b85570422072a0dac0f1036a163215bc385145d084615c86e50dd6556a0dac16f0d5605ae05f82108167045cb70840b2a06121c01687bb0b3206d4893945b06160534aa9855902d60adc059425b81fa4a92108c40b2a0600b43dd825b22960842359d2a908491aae01692b70d4f4aa422b4681888619fe205940a8b1b16346b9467d88820ffca7b801527e116360f794bb0b1919ee6cd928b1b6519d69648d748cbb1594b4a4645827219722c6c1ef01e2345433a858d0d2e537432246778d2e102c33b4645acd2191233bd40b08de168c33684e72ba119d60b7858d0ce302fc1178b23130519b620596ce8cbb04c469c4651880a238a323c4430ab252b22c6c58d1a2918c6204898c8c5b24ec3778ab08b1b16340b7840524c5166e35394e88b1b118c352803302de102c05f857b809e2a44b3487ef0c7a3652292cdcd1ab9141e202914a88c71a94a6e4325ac1a5bb20b6c559169d03c604d8eb7013605b412e83251c0252ec205802d0f765d5c332914d247a03c4205802d0f760f942d3848b08e20fec332975724a6141c23143fb8882529c2e483fa8a0f214c7d08f5105522dc2231cfb111ea4012078cf191e7e3c8c0788e52864b)) (q (ReplayFast.packedGroup 6 0x118c0168a2d007602fc9548449022e470410882e2828304d408e805900ea02fc47681650076467407292a512fe04c47484135823a01649ef8135017e00ec2a885590886444c3f7960d1b321014547859b0aaa36e209ac03b2cd236c208ec135028204720a2c53d0aaa12520a0c6ab00b104d602c8145023b01649ef811d0a961a4c2a59669222636bc3f788e32c1a10146cb411da7be07bc9ef80bf00b201d4349811d026a101447181650c8a295a09ad3df00b204d49548d32826b1a4c21c94dd0816430c29792c91a72039c0b1411d826a04740328d6e823b1a4c1f694dd2976102c1198525023a299a09ac6930282019409a96691b2905063498675026b5b642da40598282016409a96691f6104d602c814127be360401d8fb5017e032c26081c31922102c39f82532186540c7d08f5f276a14bc23e88eb152a12443fa879f2d0d01660a0841d028206e402c803b1f76152406580bf01fe20ccb9b8e711f6e070c016840b04a61eec2d38759152a291408a81ac80b300ec05f813500b25cdc7dc40ed8e2e071a02cc445005a032c64894bb08161cfc3dd85a72a0600cc2c4848b08fa11cc21485f700b25cdc7d1405987b210e402c81fb1e3639bc07f80ed022a291209ac0bf019600ec0de92a901fe12147398173026a3d4408a8581148d06f6221840b0d16094c8618f5f0e56090c0de41b982824f7c01d904b1b0d06ae2a480a3064505060a08f8702824f7ca86854b0a9220cc22a88730aae041424291130fe21fd48988815226a13740dc80a521ce1ca43978734817b15244198d3b00c200ec6da8075017e10bc24880ff090a5cdc3f887f51b5e44c489a88a5038605cc26e944321ce02f409787a5091a068c3478db6828305049ef904b0355090e24280ff0a921cac96188a911561eac25541ab8076090c33b81ab1b5519de02e802d00de417410e81270c8305cc2c081af8816540a0d5c243007600cc24292691a7a01840b985f701fe52ec1298d671b721cac96188af1156250c0b48ee3009a02940d781ab0c31090e01d82431b56401c1efc02d063e4a92121c03b0486160c016806f20ba039410e92a50a923d1c0518f66848700ecb9b8db082834f7c121825d0a9202fc4c9898d01fe12148898577131e1fc434883df226226640a08994848700ec2a884770a9200ec12188330891090e43982428af73b8c89a857a8c7b1a2ca6e4613a5523a32308cc1b0c3116d603081190ab223147f68d308b1b423403545818d6a4aba2bdc81f011611be2668549025a05ec1a694ee887f00ec1f4441b8b6a019a1ebc4cd02062db2195c697081619fc33685a30882574433b846f0d6a15c43e4835c8623518c035423da28608f422c8b1684bf55bc86b825e82e7110c82640ed9ea2243c399810b055205cc30c403b81da24cc01d841c85270e8c124403f8c2e3d9a01dc03b27be00fa124c5490dd906d62aa8549094d01ee9078912807f0c4401d806300ea092201dc03f23da00ea01fc03f007607bc21f80750b1a06d407f8485017e1a7c266898f12fa04b410f807b0e4a28f431b83df294901ee2a48033090a03fc45484dd072e229c455903102d201ecb31804c836b00ec8f6841a807700fca86803a81db00fca86403b89e20c4401d81b5065603b481482438aae04d62a48b4102f903b621f8549238203942bd8135034e03b42c08485274a444c12187f10fea44c440a913509ba029414990e686571524266803f017e17e430890290aae04143998613080e540c836902b08fa031c91e88a907ae0cac54146138a9205f405188ab1f320e1a308c43f0a9203b422b41b580ea06d412e403b807652ec03a858d0c2200ec01f8549099a02fc4c980ff0aee25f491b812c8c2300ec01f94bb0a4115ee938917281db03b40b1403b807e02fc03a858d0076152430886a50c6201d401d858d0a9200fc05f84910af6184c3358d971dfe10ba2bdc40b04a615ea309c0331f82366a2bdc075007600cc2bd4611817e01d42c684cd0066264c4c6804f0aee101c3f786a306fe18f44cc4491933226342328992883700fc6a14311807e095a127cd390abe34fa02cc3d900b240920fdce6110124bea0d8c0ff0bf219ac39592c3115e22ac4a18ee32c4e184c0d880a4807f05bc03a8311049e00fc0388490807f01d4127803f02de576c0fd431789a210ca01fc03f1266107201fc16f00ea0c5c2c1803e862f093c0b7807523da07ea188c063007d093e20d807502de124403180f1099a093c320802d2eae45347b483110816441c3dd95030b4e122c23883fb0d760c5c8cd880910162214a578f2f03d6184235dc9331f6d0c5e35e8fa48623106c248824f2eae3da4016914d233a01d40b7806301e213342c1840b0f76540ca4895f3247a031c0c5875f06223e543978b75170e0c5c5c8441b80ea05bc248806301e2093c320802d2eae4674835914d01ca080420587bb2a06162423e94970bf210fc02c86bb083646ac007929c8d93234482c817c8d83159c23346bda75e39c235dcf670e661864468905909ba136c2a384b51d251ae60f58322801719a4854800a8d0b166405b46418c821a1434b94a08d5f1214268929b09b91a1649984910c8200cc03a816f00c603c434286af021e493c20e46afa3da1092342c4d120f61eca33ec10b013d19c68a787332c491906127862d8816) (q (ReplayFast.packedGroup 6 0x9f42448d31090e457c01281870dad047623e809e817b1cac2a3806982121214976918280931adcb1140478296098c0e68048803b1fec55084188037412c00d84e3003a006c2a584e3087a33c42b683812eaa011c2038353099212a4a7584af0a6213d40348866803b4a2c279401b803a02f400d811d006604dca5d813922da1ffc0b491f11e1904e602c81370d16111420586c11f4656d47d8413784be117a08ec01b017a007402c811d22da1fec44094af026e1114345840b0d820e2209bc0bd003a006c08e916d0ff62204098d4af0831047602c811d088a1a2c20594bb0d820f7499887fb110252bc9d18fa0823b2f841b4401b817a0074225811d008e101c5eb835315824f348ca85890262117c252820d22da200c4a191b100361252098c353232a16245eb93cd0896101c560975529d622fc018848d0b7a011c08e843d026208348b6858f0ff608dc448851d0cce19a4344876525d225945f2413189820c9c2578531266210243fd411d8b7a07ca059c94b016500768258413003a4e8c05e401d80b20074a3690a31f0a4a2c7b8401d84ba098c0e6801d023a07241cf411d84c6073400e80e1a516106205ed04b03dd02ce030931f00eb1bcc301827a80b300ec02c8ebd209601d203ec03307f101d612b805980ea01f405980bd2bb6016205ec03b2552112203ac059016600b467c807d017a01d401d91131ed6032e2a4848501fe1fc43fa9131102a44d426e80a5065e439a05ec8ed016702f405984430cfe0162060c03b1af102ce01d807d0166154414f8476816702f402c8647016502f603e80bd0656016201fc03f1e8d02f601d8551293e11e2059c43f00fb0164039c04b088a19fa02cc0c100b202f4059807d03f60e6c03980bf04c6262c12983d280fb0e6c01d807d0196038203ec03b00fa401a070d737201d030603980bd018102ce0fd816b01650326462855908862a243de87cf0a46238c20290b6818300ec7b540b380b201cc05980c100b2098c03980bd007636d46d58d8f0a921ccca23839b041604140d688a9105e08d423e85af0b124412059c0b300b201cc060c6b1125102ce02c826300e607ec05e803b1b1e0e6c03e8db108861564059855521e236e2059c9ff21de264a03ec53d0272531c937817e80eb00ec7c4407380ea01f40fd80bd00b200ec05980e10c2615242428ad71d2a01cc1298e98816703fc0738e8c80fb01d40fd80bd00c201f432080bf00fa01d40fd80bd00b200ec3cd80b3072e49ac1aa89830182152424289930302157c41787fd26ba36d40398db88183402c1068daa816700ec05e80750f3602fc03e84c503f60164935898b074602cc2a489930abe36e480981c71f3902ce129900c80fb01d405e803b1f125cdc7c7407583f601f4090805d017a01d4059811d088612e42ac816d118a0b6c3a78745019211c4060802d2eb2050c893411d8166038605f803b017a01d40b2824312fd02ce05e807d03f601d4a2f803b196202ca060c4b90ab2110c064811d245642da03ec0e101820e5c0fd80bd007601f46da8e9524c2317c7f58507201d01f601d80bd01c208b4060839700b201f48b68801226a05e409882cc81c303040fd80bd00b2098c01d84bf0232197460796552d1e04dc32e8119097e5b6403084430ab205cc0b688c521be03243aa834908e242dc58380e1080a15fc3884137981e046425f84cd062a01d4ac7895901be1d8c184834506920d0c1ea82f506362c8c5398a5314ea29dc3658137268d03060fd80bd00b200ec03a80c11b6a084474a813124c23fac20280bf12fe452c0b242119b6a03ec32e82110746404a060c0c100b202f412d42cd8076399212dc25b04bf0834494425b80764aa469e407d807608b469e813102f220bc41688212062430403e4243826204e4748422d81f6039c69e40c183f602f402c803b00ea08b41d1865d1b7203ec08c826312fa558412f80c1134a0bec3a3422d817a016410880fb04c601d44c5825f0bf62782108c1191355032e0828549090a032a0fdc0bd087d070e8988733216a16ba0d6c9d313ae1f444ee41418aaa070a09ac061225102f602c8141035a04d410880bd045a03fc24280bf131e240c0fd8f95183220c40b494bb006623acac2804c83f707ecbac422d826a05047c340bd842204d40a08f872e2e02f2108c13509e107ee373848b0d8e1cfa09ad04b0269071e10687ff100215ec4c141c38cf2124209ac14100b204d48ce80e504ba152424280cb0aae40a435341bd930606e610681ee835b050405f904b02c715bc4c9853d0a9212920a1c02b0ca20b320a0d04b0d5604d69ef81ee823b156425c90ab28a1032e1cd959680e70e8c39588a880b3016408e813500e600ec66384c7019632449548e73022e05047dc855902e6231424392bb0afe5d641928fa6828300ec9548e730066331c263807524e64a2c07e8fa71ea25b2c059407380b204d408e8c9100ea01cc25c844f11da0b6c359840b1c8901ce08e813500b201ccb7e807502ca02fc0a081630272050c2b28c2307a629520b1d2a91cdd050e29e813914b101ce08e81350282111402c807500e6517c3458143016501ce08b80cb19223d44039822d2286058c12d8cc282c712fc214860304f6105c8af414187be117a09ac11d00b24f7c01d82a71b0e59a431e8d82823b016408e81350282) (ReplayFast.packedGroup 6 0x12840be840f096a11fc2978e410c462d8c74f8765091a446411b913726b6270a02cc41d04ae15242ab8105073606044188169105e205402c85a3053a4f6a02dc53f229e132a019c063025a00cc22e854912c64e8c9be87ff08be12d47718319084900ce2ab8209020201ac4009135288e095a000c25d000200ccbab81ee80a34a2c24f40338066000420e80510af245b4242810927461ffc23c8ee309a2027cb42844880a301440d3831502de13c42fc866f041a42fc39887270e5601f4106916d1006250c81e88df12ea17e433790bf07da4d2411b827504ee51840f481550c8653cc1ba876b21a64d12028c051064e1324109848502125abc8c1845f0ffe3b8c268809f2d0a1092028c0510af20b8c8b681eb090a0424b8c405180a2051c278805b046e44dc03e405b841a45b44018943207a1ffc77188df12ea17e433790bf0e561c9c398920504ee518413a81e903d6055429985290c8653cc2428109013e0dd43b5808d23010146902804709b2115421a866f056100ce0008033139e07ba019c073083a17bc03387ff1dc605a419181eb090a0424948400180ca000412e83e90aae014401982a70992534424285f9084a027402d84b506d210dc068403389e2155c8a788d120b244f44678ee302d2232c449866f04161ccc0b7862929a2051c2a68553081a12140be81650cfa136c2978547093e022c001808d081e12b45b180e30eca0c0c88c8033067d01462ab805f021a014426385790e6645b401787ff10023b8c82c848527464814268867d09b611e41d88449011612b40a98071269101462ab810d015a1324242805120fa1ccc3ff88012d5e01a4771905908be14bc268867d09b6054c212808b095a49ec5b140ad8aae1ac402f806710061ffc4a18ee3229e00bc24296af240a134433e84e309e61154045815326921314038d18b03c500062ab8001015a01c417185510af25344399810b00da1122056cc11097501c62ab8071054e0c9c26494d102161ccc036842480e330442ab854b05ca453c2428379119d00062ab80631e261034000807107b60b8a000c4c105e6000403581eb0ffe05a47719679009901c6031840d1e26155c0358803128601c48a783db064d01c603183db09e90196032807103de01c42ab807309820824206806b0ffe05a4771814e80e701cc03ed205083101ce017864c80cb0fa4032832300e6155c03e84bb09820daca6881eb00722f2c218407d80e6155c03e94d10832107422b803903d62f2a03ec2a706fe07ac24290451dba0e12039c25d03de113402294d127d6572c22b84131462100c21d8531025e209a032c0650646107490e841880cb155c12e8323083a512c0f588030ffe20f47718d0708fa03da02cc557025a0e6c4d590ef12f900fe262815c80771cac2a78ad280670b9c026401d8992132c2ab839b0952073c26b401b8aae1d7c1e980b3140d001e00e80070182006c02c803b006601cc34b840b00ca00fcb05810e807f52ec20586970b461b0447195d10eae00fa039c01d00660304003801b00b200ec056807300f902b606080070d3e0164a5394fb021e007203ec69f294e53ec2b382bb007f01f4945803e80fb04d479840738182001c34f8059294e53ec00e85ad043647949a6810e80cb52ac00a94bb08161a5c336844115f60ffc1fe86c10ac20f0200ec0070182576c0394007800e016431680c0800f001c00e807d00b202b4016806f01ca453403240ad805a5d649f885a725620fea03ec01d003600ec23b8479000e016406797150891007600e800680cb019400d803b1f1e006c01d8a5d1eed019600d803b200e3f840ea8e8c800f006c01d80071b6a01f47f580652b6a402a032c03b0036001c03e8feb00ca00cc05680c080fb030402c807d00cb006c01d8007201e01949458fea80cb00ec00d8007201e36d403293a32015019603280c0800f030402c80070ac2102ca4894bb00e62c8c4944007818201cc0b58007006652ec00d803b029645b43fd888101c248547a340e1a95e038209ac6171f89001e01994bb003600ec003813522da1ffc0b4804d03d63d1c9d18f42826b3ee49d18fb4800f0164220840b0d8219a401994bb003600ec003916d0ffe05a402681eb1e21001e02c8567003600ec7dc8f1f205a084c9988e73100604d4a7c8943000d05ae20580590d4a5274a53810f803600ec08795b527463f9a0a5c6f11f4d043e803928b1fc1038600d803b1eed030600d843e80e7030400dc073003502a69118c488037412c278904b0036043c02c8c3d00360164070814b039a02a412e814b0aae1ccc087801b00b25c54280832300da115a0a5c01b2eae0162087c01b01c20164838825d021e0164a1085570e66140422b84b5090a08a4268410fa842113c087814b0cb213145fb8955219214b439f80b481c303842094165890a1282070c01b07ea03820a1c6690cf200f209cc789034904de945838681671cb439984a6803b41c402c401b803a006c02c85612a9d01f6202866480cb54dc02c402589b2115200ec4f1003600740f780250066480c12f84c0804b0164130807c803b006c0f7801d004a01f2023c4d90855009622780590296131487180250aae103493c82b8804b0164023927908350076131806500b2073422784b90aba437c05980250aae0a8c00e82b8804b113c2ae84b921be))))) (q (q (q (ReplayFast.packedGroup 6 0xc5402e86370c6616742d6923d2b0e14e40be42b58b464f6a08bd5db009623b402340fdabb6012c0238117097e4824b70907105364c1407e84fe85671134a9a91a8853700b4a6f95db0aad0a1e1c9886e84ef5374093426588a22152130d32b0f0e096e1c99152843f01142d541678c3e01040b383288363576c0b240f982ca004607c8011040e102c0f581b1207a233c0b488392981078e002804c83631624836401183c6004416680ff01f205bc205950308fa06c47af825303f60acc45388ab0012205a0f1c01102de0b34266821f04ee004431c82cd01f205bc266860904b619dc0f1425ba1da229c45580091dc65ab210fc8730f8503e6007826480230044016914d0421004616680110536133410f80f92eae09da10fc7c304b503e616680f90e6612d42fc906b040200b420587bb050e540c2c4866908fa593415a4011859a52ec16d866f04c200448a788cf10723b8c01681eb19b50046103866f03d600b420587bb0b12004410f428788160f22130c28704c203e425a840b18b10b6ebab8210859b018c078c0f102de543215bc8e30ab21774530429dade6272210fc5f904c2087c103914d0cca40f414e83131ecd003ea5d81648013003c004959a856b391c26a42b384b647540fd40fd817e03f44be424185660ad492080871f960cda107d3732a39080e120841c81df0adc49040a5aa6a0d9203dc07b03dd014e10780ee80070aa407e820303d6000c05281b320f600140294003907620f483d87f72d5a000c02641438c12050a003c00718550aee0038e308573001c61742b1800e14da122c00704890a860038e20853f001c707429d800e370214dc0071b790a660038dc2850f001c6dd4277800e37ea132c0071bc909860038de884bf001c6f1425b800e374a121c0071c6908d60038d14845b001c7034229800e385210fc0071ba9086e0038dda842b001c1504211800e3742105c0071bf907f60038e1e83f7001c70841f3800e37720f1c0071c05077e003829a83bb001c71b41d5800e38ea0e7c0071bad07260038e24838f001c14c41c3800e37da0e0c0071bd506fe0038dee837b001c70241b9800e37c20dac007182906b60038c348357001c14341a5800e09920c3c0071861011e003804682ff0a9c0dc854a82fb28f41258cd9245905e63a794e32afa059a073c0e705461482073c0e70546147a0b9c98f0946266a0b6c39b024626aa0b5c7670876150cb524165800e10020aec449002610aa02dcf9d100244d402d415598ca0ec20a7c47f18ca11e209ac08508a20944348925722a60a3c0fe92968257001c0258046822303fc0738430821f22d446c88bb093602ca086c465174d042e0038e0081c3038421441058cd6186a080c5f907d103de3398b3681c33294067852281a31afc26180cf1952148a067c4c32e35032e45388cb2c3e253c4fb40c78ce6555a059c5f9016501ee104841c80c3018403d40c18bf2085482440b38cd62142058d3052a3d02b62ab84f1042a07ba051c1b508b5027608687b8808f1004000c00104b900ce25b83048003000401991ed01a6011ca6880730b0621cc2ab81ab011b15e400984f2808f00040198047000200cc06991ed00e65d5c2ab850109e21ccc22b84b5090a023c26d88ab1dc619f2023c16f0f8500ce0008033008e024c04680731f3a1ffc0b488eb0762319427940938a4206fc2a5408d889a01140468549020602b2046c08d0001011e0198047013a5c840394047808e00cc13181cd008a024c2908549090a03fc05880b3218e093405140b38aa202fc2b7849f1536031c518932b15561d9c28b869d0e9a1f82058c0bf008a04b45248a470ade031c0ad90c7231e46fa049c08d0206024a056cf9d100244d40ee40a381465b5c2bb40a380be113442a95351d3e2d8c24980b10f0102360198256808f00cc0468073008e02762a8801306fd011e7ce87ff1f32011a046c0331c920234290851f00e31524038408d811a024e2a48f9d100244d4946408d89b23902039cdcb0a7d01a623f84792baa0e7a02dc54902f500ce019805b00e64fcc08888ad03de0424034407380e64fac0f783e900ae115c2788419096a1344ac9881280e701cc28f85e3079e127a039c10900ae17f4039808d09c60e7c18b88132b2611e2046c48526c2171445584d3085501ce2fe8a31025e01ca019c05b077e024c0a38111011a00ca049c05b03de024c10f83bf23c609340af8263039a11640e040938212024c0978a3100d1024e2fe80738a1a115a02dc40d00b601cc046d1e32626093400f80dc80e74fcc034405b881a155c09581ef00b6054c0af8ce70a5e158c22b84110e5e1aba02dc05b00d3104cb92841880b74fac518812f0bfa104c30584568067024c0ca400184ba1074000805b006602fc12b84f100d240a412b854908ae01c6242874080d30d3c0b188ad00ca06f202dc03300b6077c0f74065869a526c092405b84ae040c03180bf24d6058c092805988a245d2019c059006613242ab845d0a9205f44558ee3090a028c19388a7098e17e4399805f017e108433e8425001e0024950845f08a2131407684290b022a7a019c0590066155c02d854900ca155c03480cb11d60bdc2794069873604142a4820b038634a2032c54b0aa21b248a7405b8a7e132c02d866f11962344242810b205e220444990590ce2) (ReplayFast.packedGroup 6 0x21c5b185770d121f7467e812c81370d449034087800e003c262815b0cb6455a02fc65f0b9a0faa02dc00700be016c000845102b645c202dc00700be016c020801f08a213140ad90e30bce00840b082270d4a405cb49405f800e526c45680d9000e5b1c08c815b098a038c22880a880b7541c00340538042095a007c05f000f003c0858053000d003e0078053a0960592008c03907f1003e007809b017e18c40b2400f8136003c00881f32516073a008c22d001e004401c8053250208d2029d28b03b9004604d80bf045a003c2668165002203ec078401182ca52ec0e081fd081600443dd83e320da006423e8235010e014c14c8229117a046432e885b257a0722008c1652976070420585890b460a8400885f9046a084c02d800d122e0a64114866b0cba072204dc1652a6e082c116816f013602740b2800f251607eca5d921d037102760b286a502ca0246205949c801f003c31e816480f3289c4cf84e70dba0634381405ba506474201bc5a109f900d65ce893710dd003e0b28021000e08b401a8635053e086c007825329760aec12181bf002219bc1d1820703d608d44278066806b001c231810a801f110c0108007045a1a5c34d94dd08da090c14f821b0a5e19cc1d1849122d2435c6594007845a03e411a81a50362001c00790850359001e003800f899a011c0d8800f2976070a007c00f0362069407c8235045a19ac1d5803503be3d9c0dc81fb03f21a9410b94ff006e07ca01ac22d034a03e411a8035006f3e7408188031002250c82c961f258611f42c484cd008e102c1f14007845a069407c8235210a001a01ac0210421001e00781b1034a03e411a822d01223e744018943000e00dc060858b000e02447ce880120b21ffc0b481030a92016c02a804f04920274b1e837303ce07b401a84b300f1001e0d5800704a6061a01bc0f9046a06c40078091034a092411a80911f3a1ffc0b4819d03ce00dc026419d846a024408180a706e6016a053cf9d100244d43ff8169100620f40818213000a01340f683a510f621e442e854902f6029c0ce87270966474a0cec0571f3a1fec39c81030426067414b9370833b084c02b841509621f9c0ce81a9048e1cc456940918122077c0ea81f303f6102caf9409180420854129825e800b001404881ed05c206ca048c4270749003e0d8822d034a17e407c823522da083433790b1217e200c3ff87310e4e1cac4a18975107a05a4771861503d2003c821945903d6162c13a823f035a02440f181b2812306d408181bd048e1204048809e835b0ac415c8253035906d617083a710ee071c15c80210369071e3f6804c801f0694116866f01f208d410685f9217e1cac0d8800f0387071c0dc8253038507a611d81e904e906f61d094570fd106960d281b181f206c20d2c1bd034a03e49028234834b0b2c167868103490b3e26694fd008d0b2e0ef94fd03f906c69d1823481f308b407c81b103790abea71811928b631c404b92a30ec509f616482d903fe17ca0fbc6792a9907d62ac928706c20dda0cfc2c705a60b5c3248fce83330b1417a8c68827b04f427391ea8317060c3b384eb15a906263798c71260a0bbc1f5415380be5caa06ed25d22e902a607a81590716454a010c62d0041009625c844321be231423892ba804305940108025033d00869f58021008e02a44b98025004211440af919303ed02a601084e5008d009601281cd04c60b2c010815308a228741b740258ac6054c22880210152011c88d877109720094ad8805f27d6057c1dc912b2a021b0c978967a81572a1c1748aa68153158c3508c1680fb11c402f80b5216e0b3c020871e804b01f4012931280fb158c0a9932300420ccc02340258ac6054c2938777004251048f1402182a64b949898045008200940018c11261a42dc182807d004a09f40019313008a4b94608930d06625c1435a8041216e478c0a9845100be008483483350c9e0fcc37386eb24ed01f61818538804300948ce818903164c4c0208003008a00549728c11261a42dc13e833126a2478c82e8021003e054c2289705220e02ac2d480a9060256fc1578198804b09f49898045003e4b94184819f004a4d4406e4025809605fc101802500fa147c0fa85168407080c25d4309a6260104022815311fa44b4182c56325e50c0e481819e84fb25cc2ae805f11de12e49898041008a054c89590b70d6e09f43b684ee804b00942a542e78db61d6216dc2a30bc5080e983836a82ff080c0bf42cd87060d1c07a42b5881641b482785dd2961068e21488950986449a067c44700be108c0d180cf0a590a9e34b859284ef111c1e3425ba9360e3c5b14185830a46820b0c1612a71090613f821d04ed089e223815b2936461c1cc91528143111c262815b014107de3c0816104b507760d880f903b905f66a282a70c1219747af80bf0aaa0534a5d822e829b0a9c5368559054e08d42238cb50ba62bd453540fd83ee117202ec2c50c3d000e0d895db0096011c838805d00061c7407e862b1f9641d40a64003abb6012c023800308b21462001c29b2bb6012c02382b50912121c23e81b123da000caed804b008e045e838825680bb576c025804720e2095c0d891ed2bb6012c0238117056a0174113829b0912121c23e800388ae0904001841c80bb576c0258047022e0ad42448487233a13b483891ed0536)) (q (ReplayFast.packedGroup 6 0x15d44df4075800e016c49f801f014615d4226803700de000413181cd033a44dc24c91df02b2405c04185c10d9a024c03a89be8127001c00080a3089a00dc03784bf04c6073413440758d7e1adc00f875b00ea4fa2041c007080e27b203ac6bf0d6e1d6c49e88bc806f001c00f82510d1a00dc02285bd226e0a2c832865e806f001c007826301460734128868d11fe114c0ce8001009612fc00f805b00ea024c32f85bf015602b401b90d5093a15d404180bf077625dc54c40ad800e02ac3468251003e000425f805b00ea024c05195e3010715d419c80828157001c346825108a6007c00084bf00b601d404986630c0a197c47f80a30096098c0e686db0baa457c3ad8097023222f4b2a893d0511024e42d8497006d020e7c8928b067501d6003868d04a2007c02d8001014623fc2ba8007001e114c25f8263039a43ea01bd541000d000602d8007014600dc000406f8216001a01bc00700de00dc051801f01b615cc13181cd08a6012c128868d11fe067432b80750cbe16fc04182c307760bb43af855701ea05da041c01f04c6073416e83af025a0f4203ac00704c6028c0e682510d1a23fc025801f213201d41dd800704a21a3447f87cd0e1e08ca037c007006e007c13180a3039a000c041845304a21a3447f917b13be02140ce8b61002a08741ab95d70aae001c22980db0ae601bc16681768107001c051800080eb001c38d8263039a114c891877b0b7e061a024c007014601cc00f833b0306023201bc0070146007c06d857304c60734023863908a6012c128868d11fe0674024922300ea4d5c5528a79150e29f401b8aa880eb001c22982e70e2601d201bc371065e1e9401b4049800e098c05181cd008e1a3412888ff08a60674025801f01b615cc024809301060b7c06280aa81271a3415f40498f460ce402493390e26126486b87590dc62a62041c0070146011c128804b0c72007c06d857304c6129c7c884d709f212bc47088430106176c398848309aa229c44094af286e0cea041c263154e2e545b3852b06e22cc40e8824480eb1814331403789f22384474884310fa091415e8b50803f001c13180a3039a007c023869104a223fc229819d22f645640d28159202d007e0078007014601d400f84bf0336016c13181cd017e020c01b869d027a037c08684e9056602c461980690aae072c09b4037800e23b40518083033601d400f805b012600dc94580fb011a02b4b598a3108fa04bc2ca9164815b02b4297855700c650042db803710024a2c89a817b025e0354046c00702aa0232056c20120d602b206fc01f0146000c34e94f5027a037c2e881ee81bf12fc3a584f701ca028c00181ef0146020c00f852f00d61ffc4008169226a23ac0bd812f0832035651880068107066c051825680eb066c0518257001e001c22984bf0852180c0cd80a3017e098c0e6869104a223fc03a819d20c2012c00f852f00b6020c06a849d02760abc63882330aae16dc056915f28021d244008a75226a06041cb832f0512508c53140d5800e012c02291370b2e04bc0bc85570b6e02b40bd908b2801020e00380a320c207ba01bc007029e138a00fc0070352066c02d80a3003e046405f8557006e037c2268a3101aa020c05f8257000e098c0e680df089a02eca9a83b7000e264c4c589890a7a0c740a7899d0e96138a06fc00700e616140344037800e098c05181cd08a6012c1288691010a020c47f9153076e056407c401f800e098c0e6801f02ae056401b82510d2245ec47f9017034900de003801f02b2055c02d8263039a00dc2269535269202ec1db86a301e100de00380a30336016c03980690a7a164200fc007097e066c02d80a314621d8c06f801f004645ec01b80688337001c0518147079645640008113033506a69b28220834b001c0219650833b001c16382d302ae2cea0c6c00702ae557a0c3c00721aa2cea0b2c3e900261062086c007014a004c667850e82170294009850e811b023400340f9851e0a340f8823281e30ea4b02850881c71d9c247810d1769020e003804102ae020a06cc00f084615fc07183b50c0d035e1538006819f47dc44140cd8042021c09240c186c2049a054c007019a008404380a9018211448a98083002a417403781270482512406b80cf1cae01c47ab40d79c9a01c478540cf800e07ac15a40cd800e008404380a9018211448a98083002a41740378127048251240188e4100423a6c75b8eaf09a207ac8b740c18152467400384cf000e021c010812701520c5414d851502a606bc8258580816b26644c58273130102a601080bf0042021c1a740a392a2001a050c27104e6052204ec007098a054c0ad84511d3e14b4067855f071e54fa043c03f00b3016c02c8006807f001c01f8087013a0954050805b08a213140ad802102a6192c06780b52d8e038c04d82cd01ea0d3405f8983133a262c06b8998813b0f140034087800e056c228915280bf36047af8d890a9e45f201fc00708a200fca4d88ad023202a201fc007004213140ad8451019a021c0168aa3016a5b1c071811501ea43241698255007e42dc2bb95030d12017a043c00724ba016c010815b22ae05fc26280cd08a2438c2f38aa3016a5b1c0718087013a15dc5b18c4d0406275c2a380a2813b001c382815f2531021e003802102b6455c26280cd154602d4b6380e30136) (q (ReplayFast.packedGroup 6 0x365a039c0010cd201cc04181eb1b063d7c0408d868107359c6b180e31ad101ce00090f31af9018e02d8d991b2a364c6cd872b0196256c031405b96522cb45958b270f16016a037c007001e102c9b384472096004c2d185a70b3201bca81813f016d01be00380010816004c223846b0b9227b4a5d80571a8235146a481eb007201bc18688ce80df000402b94bb1a82351400985a31aa2081c82594bf1aa5015e00780070026111c02b806f0042102ca5d85a70b463f1c9b3904f04ee176401b81a10a5e19a42e489ed0ba60a745068a150b8607ac2518f91060e3cca037c0130b463aec02b80130b120dec75e8007081652ec02b87c7283e01bc9838ea080df001c205941f00ae45b43ff816903d641147594057a096015c00380011d9a004c2c48447081652ec2d1846b1d3a3b2c33485c90d42084c2fc89ed1ebe185476188cb11aa05d401c84371102440408783ef00d63b24246914b013a03a202bc0070002004c223802100ae01bc20585a31f8e11ac13b8fb71ebe17247d989ed095e0d8c7d2406f8002004c2d18fba80af001c000844700ae102ca5d8fc708d209dc78f8f5f0a5e177c7da4057801e001c00086090042004c2c48447081652ec2d38fc708d211ac13b8f5f006e14bc2e481a113da174c02b8fa101c63ec202bc0010042015c395961f1196018c2be8f1a80c71cacacd876712f501768ef8a928027001c223840b07c611ac35087bb002a409c825805d000e000463b8e7b00250176003800100ba2f5202dc48f1f2101260008003182100de00780070d060a1c8a94035949629343068a4e804f000431b891b006e0d545ce4013802617c2011c001045d004e63b90ce80235154000c00712a2001c008834b008e0004a9385568003003c0038023004202fc0138011069601bc228804704c60734586910d0972004c0318001062a161c2cf812309ee189c51f4023800e00441a58047006a1d5c2ab874b21421a64013841300260004b5b82a30046112421a842d0552062a011c00700921134008834b008e00d43a58413096e106401183e88093003c0038011006a1a64024805b04c6073421480bb0c4e552ca968459204100d6003805b0092004434c834b008e098c0e680730b46574431b808326360b5437a8511050a00d2041c0070b465744492930515fe13bc0c283ea80e7001c024801106960a94023405b80221a642118925000e004434c834b008e104c3a584df00e5012600380110d320d2c0238263039a01bc024842329ce020c3174049801e001c00884130696016c214844d0091016e0038011069601bc0238263039a020c982805a8107001c008869908260d2c023874b0aea01ce0c1841080b7001c008834b00de1a640238263039a2bfc00380110696011c00980630002549c09140498092001c008834b00b601ca013c00700220d2c47880468023028c013801100d3008420940118146095c0088007014601a4009806318ca0fa2008c0a300221064019caa3000d004600980010021009e042808d0146106405180270106004c0348057020200ca046c007010a098c05181cd18960b1ca1b804709f6001c0079535089a101c14a93d313da10a424c85bb2c610216051808300b6095a041c0010146115a040c76701c61982036c007001e111c2ac84b901c101a605184f080b724e4009403783762b94ba88ae2804f001c131878e8027001c4a88012803f009c847801e804f2ab4539860f155d007e5318a7f0c1e2a02009c01f03de009c003868d07d2004c01b402783de007c0138007006f41ac13f93490831009e00f80270d1a0fa2013c0210826000422b84b70d46008e1b18410803f07bc2c1800108ae001c00f81ef004600b487b94250aae13c48ce80e504ba1ccc03683228047001c00080270046160c01680b88047001c0b28007004e043413181cd000209448ac917b010a008c02082dd2e860e54147865f0b9e175c8364027804e001c01b81648093001c000815c806f034c003402789e2001c000917b002a114405d810d04c607340b0815f05ba094410c886b0aae0c7c09a89df0402104412b8457064603ac154881b10e20d02011c2c72509007e00181ee802f003c3c3871b097900060038263014607340008291008e001c00080a329a207bc0038037002e0004040823727e60084ad08023003e54cc42d814704c6028c0e68291004d00de00380170002020412695330b4659ba013c41907d213c420884130ece015c33580b315fa2edc46c850318b5005e0038001014653440f7800700020204ad08019028e044c141818f012a065406182c904c6073404b9533002e001c040827f050256840138019028e044c141818f012a030c17881c505fe007c010953310b6028ca9e85d10659005e2738719224e0faa000c001006e005c0248699000e028c039801f00b615d403481a925160232024c007006e005c0518001003e016c2ba806903524a2c0244017800e005c1c640758a7a116a00bc0070002007c051805b0aea01d434c8a3102ae12648ef86b70d7e020c3ad8119002d01d6003805b127e007c0518575089a000403a824d0126020c04d84990d6e1afc98580070002007c0518037089a01bc25f8263039a0464134875a8137001c25f8157031a026c3b14093800e24fc25f91df02ae06343b1811901e9020e00f80a300b6) (ReplayFast.packedGroup 6 0x2d8400340d3801e5332065c00f2e890316000974a8177415c00340b99d3e001a05bc9ed000d02cea99800681634f4c00340af8002573400340adaa6a001a055d5a1000d02a600092be814f541400340a3801e196a04fd349000d0276a0f800681370004a324097801e427204ac00f03b5024e4568006811b419c00340438086001a020c041000d022e22980068113003c214408580021aa2041c00104b101fe03f8006810300041e6407380020f4a037c001046101b6000822a80c7000420e4061800207fa02fd153000d016e0a3800680af0544003404988a2001a022c44d000d00ee223800680230114003400d800e00242668013081600dc0b78447002200344f685c908ce02a42b8400d801213340548007001e004c2d38447001213342d18011034200dc2a48005001a07ac024840b02de15c433d971f2a9e17642ee86ef0d0d004600380570816003400889ed04a6111c4988789001200dc00281eb099a012400985a30b4e05bc2c480bf0076122c945847308ea36bc59287f3040e03fc127883114ce11bc5224057881600dc004816f017e03ca01dc1eb1b2e36541038485036d004600985cf081600140f5803702de02fc52f400d809252ec6ab4009800e001402480130b4652ec205803702de111c004800d1aca358467180bf028235a2006c007000a07ac006820700120124205803702de004c2c480bf004a07dc0088dad01521a846d3928b1b262a8c6d5866f152100460038037000a07ac10380130b12012401281f70816111c67180110d16507c471867a8023001c223840b19c6001410380490026168c01d8679002100ee00384470816338c0098589000a07ac0128049006e09e41d18d7a804b212442588372ac90036003800f0012001402480130b46102c01b816f088e36a467180bf1b6e155415b8daf2516365c55189ed1b6a1bbc2e785c901ed002600480050092004c2d194bb006e162401294191e8203ec03581eb0019009600380130b4600dc00294bb0816111c67180251e9a0e8c2aa80fb030220bc3fe8310804b004c0028589157d003640195670ffd002600380052976102c01b80130b1245b43ff880102d244d4004941f001a4dfc55f88eb1e6603ec9ec400d957e23ac7954009800e00148b68801226a004c2c4837b2976102c01b8447157e3d0c07d8ce327b23d3a002c001000e012400985a30b4e1664a5d840b006e111c648800d1ebe338c350893104a609f42978025000a360478c8fb10076084c07d86d315464f4c2c68e6d127e04bc06c8060800b0004003816f017e09f41eb805f1f3a1bb4400913502f604bc1b9800500b611f41f280150112000402b8001001e3e7440090590ffe3b8c3fd83d702de32442d194c50e4e0024031822f164628fc53881250bc20cf432d8a7680c700040a54005800e00043768f9d100244d40bd8373025e41643fd8891072e1624b9f8f5f1922169c2cc8aa313da4f4c2e5848d127e001425794c502661c943ee87650b42142cafd843b1ce500160008f9d0ffe05a4401883d1e3632fc6608213000a029c0f3804c80bf001c00083d71b064d8405788a711562a8c7718d870013002440f405b8002083c02bd3fb1f4500ee0008d811e3247f47d04025800e00040068f5f04a6111c2058ce30092004c2d18d851f664e8c7db400d8002001c02480130b46102c01b800d004a00ec6c28fb31f763e74a0f87ff1f323e9201dc025001a1e240248013297600dc0b785890076553c2b88025015100ee0008f1f1b0e3ed41098103007500960038001001a0124a5d840b0026009402b88e30b921a2c4f68f1f1b0e47f47d34057800e0004007800d004a324402480130b4e1664a5d80370b12111c02b8f1f1b0e331c7dc8213266243342a180fb100620042148943226a17dc308861480af001c000800f001a009420587891922012400985a30b4e1664a5d803702de1624223868b2a9e507c13e852f017e433413d842907ca17dc8af822f164600640a6806708f6200c24e8943058e0b4c60786190e0e21bc39289fa804b001c00080130b46102c7dd868b283e238c2d98fa4801b001c00780010f12012400985a32976102c01b816f0b12111c31c805700b6017c6c28f1d01f600347a88063004a1bbc7db876702d639c408c80bf14a10096000800f000e102c00985a329763c740248d85006e00347a884470b32169c6488cc5219a0094214405f80c6000401b80130b120124a5d805f1ab2168c02b805b020a3d4431c878902de01b46c1816b02fa34ba036c001001e001c22380130b32169c648804917d24334214840b006e00960b788e30ab201b405f85d90b9200940cf81f513da42da031c00100260124a5d85a31645017e000866b0bf2004c2c494bb006e258c40189432b9e185202dc0011b023ecc1be8f1880af18e400980370b12153c02b8f9d1006250cb0f8485001e001c00080130b46331401b8f9d100241643ff8ee302063244223820f263a3edc73881a302b6027c04580d880af00043c480490026168c2c48d852c3e234482c80010092004c2d184cd006e2db402f4049800e003c8ce840b0026111c9b385a70b46540c274904b0d0900de03780372976012201bd04b001e001c06b844700de008420593670ad600dc009904f0bb209dc02b94bb0b4e17742e481a113da174c039805b00c6)))) (q (q (ReplayFast.packedGroup 6 0x18c09480bf016a266413689850106075c030400f80020f0c18a829b07661e2402580630eae182426680bf133a26641d68907120223dc86580132d2e039c4be83551306099c137800e80271f5c3e2899b133e0bac31f800f930203844c2400980d2095a000c0030002002490f85a301f100260018001001224942d186f50bd203e446391c680030054000804b0e9600240b880830e960004004817105fa0784031400196021d2c26f84e709d6003c0008f6d0026024408c80730c4e0024b21817126322b12009cf912516341c19d4001801e137c05d84eb0ea21d2c009803b0122046400486f502e20b1416180f518ae0002009c7430e96137c05d800f0efe13ac27380030aae01ec8f5806d002600563e580088027018c2ab839d0052041c563400f89d61d2c0108559021e01cc07980030aae189c03d80870b6e2b1a004c00901a6012c001800f0e96005401685690236004c3ed402d802a003c3a585570006012c004802d0c6618bc2d2806c805b107c30085ff015e04d41ae87dd0b4a48f431280ad01ae03c200ac00f0e96000c02580210ab62d3c02c8122801f155c001804b0012003c010810f00e603cc2ff807b015e274c312835c801f002400785a30be9003e0018009243e168c1f180f90bd6139c0ec8061058e0bec02e4009801e001402580030aae002400a80210006018c2d184070bda079400b8209003f041c0a44017893e08e41bf401581e601cc0318a03002a15443398516802b03cc0398a030aae018c2db820900d626ac4008123226a00544ff812f0f5e01d47c8401580c614bc27587a12ab2116a004c0050aae000c0258063001e00242b4855b017e265c4cc80170b6e02844be898b09d200540748173008a12744c8401780c61544290863b073604a43e2899e802b0014004855b0ad2000c2708123011218043a5804b026a1f7407180ef01ae027c046808102160054160818880131d2c00280030096046c3ed801f002e00840048076803f1d2c20f89248027074c00b86ad00da28f2007c00500261734025800f1116107c00f83f70209007e025901d0b8e010c046400f8096004c2eb802d0b8e007c1688781001e1e12016c3f70096041200fc0030096018c2d8901d0b8e037c00f8b9d067213ac42685b70053155c031839d0aa2021c063849e803f155c28b80db0676118408384370051004e2e686f90b621b0c36285ff0b7616e4af8810f23e6080400988dd0006155c00f8517005a0cea00fc5b90bfe043c2e686f90d861b142dd862f2be2080400980030aae23742d8801f093e0e7c016c1070053033c1f8401f8006060c273910500d9004e0098118801b00340028053001a001408b8005001a095c002801f2e2a5d5c2ab841304ba115c29887330bc9007e00284f0801b0014278800501ee00340148103003e00fc0b78063017e03ac016898103d610d403882f2805b03ac3448773007e00b401a865f03ae018438282f5233a41ac06087dc806b175c2e783e6803f00fc045816f00c6441c2d496cb261a1a2405f89350222007c09380ed0069007e0d38789062a088ca228a6f06b20d7c06485e9003d00a60068005005a00a4b65930d008e106423e9143251623ac20987f10ab62054068926700fa02e422b4029800a036402a800500c60fa433780f7001a03643fb897504f20e6c2ab804700521d3c090841925164b7c20940d98d72018a04dc0d92d1d0036002816f233a04340068115021a018c04d83a3094e01c4216409b82de41ac8ce809b025305bc422410d82de41ac8ce809b0242155c05f801b0736262a07bd6fb000a0432078c081061e092a064ca7114ca09cc52d4087810e0084064800500c614842ab858702d9032601080e92d1e03242ab8587024625f2064c02101e2048c01080730ab612e40648b4e81e303c401080e92d1e04a440c897c81e303c401081291032006c00285211486155a078c021017d020e16282c3010501e63c48078801b03cc006407d8df601f2032c065025902b617c81988093022c0784037809200da00ec0ad0039034602480d0805300a407b40eb800603aa092c0ad0529041602281328207012c082400b8016018a06ec5ef00c5034e01d940a814742a4031405f824a018a01bc5130a36028c02f401d808a0a54134401b800a018a009c42300761a5ca73846d01a618ba006c01b0039002602480dc800f0c843f84005800a004c2d194bb006e1624004800d02063e74400913527b22afc0038f4d04a64e8c7a24007802616240068005001200dc55f8f9d100244d408193d929760dec003813700663d3c1298f46826f004c2c4800d000a002401b8abf1f3a200489a810327b24feca5d8f3304a63cb2003c00d27460022000c00102ce001a09ac261000d04ce000821f000d04be12d8006814b029400341258002050a077c00101dd04660a9800681fb000407e407b800201ea087d10d000d01f603e8006801f003c132800681bb000406e800681a3003c068410d800205fa085c5d3000d01960328006820b000409c40c980020322076c00f01d90076000801c8037000400d410180022482014c029000d03fe00786ee81f3000448d40f785ee001a01ec001007903ce00082ac81e3003c57c40eb80020f82074c0011511038e0008cd881c3000473d40df8002311206dc001139903660008c0e81af) (q (ReplayFast.packedGroup 5 0x1c00580bf0402003c4be80e7012601543f887fd002203ecb6580168023018c000852122da132a007c007017e002c4be800f0022148498396cb13850046003800b017e25f400780e7012603ecb658012801f018c0f582e501f603f2005c0010019001e007930d002a00140088019000e003c0178487001613a408980830152030c04c83910129002e0028011000200840058007003615a42738085007a52240418bd51299006e2438015000a004400c8007001e00bc04180a90186006c04c80950196015c0c9401b80b6064200ac00f261a001c03f80430082004408080830186065c274818e802300140078021003a004400a801a803b003c0178005012e006e00c8048800f027c838801b004200140008013003a00e4945804f000e138a00ec005083100660108026802b15149458540801f0014010800f00be41c400d8015003207ac172833722da4a2c401838711be004402280b7013a16c404682e3046e10ecade4019800a00840079071003600640228017041a4c1c20c4019802a0014010800f00be41c400d80a7003208348b682a30ffe509c0b48237009a00c40464019800a008402f801b05ca005c10380b101aa027c9fc823707c609d42c48024802b003c002907100360054172802103d6101c00b4015800a0834af59307080e0e1a007c00120e2001400d802109c6152c27a81eb040a4a2c279801f0aae003c2038001000a0084271928b09e633c404e812516220212007c001000a41c42a584f5003607ac102801f0aae047c01084e3251613cc022803d0f12101c04e80b10af2002c07f893f0ece02ac32a4001800a005405f80010d2a003c2ba8993028a11fc29d845a801f000c0078015017e0004185802b021e016430e862101ce260c4be80dd047a048a00ac0010d2e008400a801d00324a2c209401980020c2c01080b30b4202ac00c86950d2e0e7c1d8833b0b461d9c29d807907d5007600086970832000c00782a300021a5c01c928b009e10cc3f8808f102a047400e4027814a4a2c282401d8006003c8f580dd00d61fec440813108250056000802b0039004e028837e801f000434b81ee8003001400784110096003c000806304ae0fa41d186731406026c4cc40018002004c1de804b0042003cac7831505361d5c637801503de00a42d18bd50c6e009c1a280b30545004e01480150026003c0008757173a121c24489250dea2f5416092408053003c20840158002047c3ab966d1249004e000811f0042003c025875706da4ec407f878506ce0894ae882c32105003e000800f023e4e04135400f84ae003c0008063009604a405f80131332089413889828027) (ReplayFast.packedGroup 3 0x26cc0058085040201ac40090590026003cb9980088033002c0f7820100c6028c33c800e802f07bc0848012802b00cc1014007800e004e000825c800f00040958006801700040954007800607bc0038003001603941008067100241643da80bd09c5001e001800b000e1cac008d3a309c5000e001800c801f00cc98384f2801700040108064800f000425d872b0a9500060028007000202fc00580f71305002e0058007000202fc03184cd001e00440d3806f062a0d841aa834d06b626744c58989130e1b5438682ab0fd6242439b873b0f1219e43c887a71332267c4c98085006e15d2008c0010045003e00580010046))) (q (ReplayFast.packedGroup 2 0x129c08180468013001412b4007800a00040958001001212a4031800d0976083406280070f12276c00a80848013003403180090a96002c14984ca80170024006854b00420042004c00d0012095c031865303dd0026395800d01ee01a429a84af283a07ba003c0030026018c0f782930f1207bc00b80070032) (q (ReplayFast.packedGroup 1 0x2fc00380cd007e0b6c4be40078002000c0b78005017e058a001c005000e000c0f740078002001c00480210016011c08193a31f21002e00380010042) (ReplayFast.packedGroup 0 0x20014095800d0002000c002816f008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34728 : (runProg 6 (evenMask 217) (s34728,get4 s34728 0) p34728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h21 h36 h38 h44 h72 h74 h85 h98 h102 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u68 := (R u4 Z141 4)
  have u12 := (R u44 (R u10 (R u4 Z580 4) 10) 44)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34728 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,Z7816,(R u1 Z8 1)⟩,⟨Z1095,(R (R Z4853 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1815 u97 97),Z6093,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2734 101),(R (R Z7101 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3642,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1234,(R Z4987 u12 12),Z1234,Z1234⟩,⟨(R u10 Z2124 10),Z6372,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u116 Z2886 116),Z7369,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z685,Z3873,Z685,Z685⟩,⟨Z1446,Z5315,Z1446,Z1446⟩,⟨Z2392,Z6670,Z2392,Z2392⟩,⟨(R u116 Z3089 116),Z7488,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R (R Z803 u8 8) u12 12),(R (R (R Z4735 u8 8) u12 12) u72 72),(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨(R u27 Z1572 27),Z5649,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),Z6976,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,(R (R Z7610 u21 21) u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R (R Z4885 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1897 101),Z6137,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2783,Z7142,Z2783,Z2783⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u12 12),Z3696,(R (R u10 (R Z483 u2 2) 10) u12 12),(R (R u10 (R Z483 u2 2) 10) u12 12)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5029 u12 12),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2224 44),(R (R Z6420 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u116 Z2902 116),Z7402,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z717,(R (R Z3990 u8 8) u72 72),Z717,Z717⟩,⟨Z1506,Z5370,Z1506,Z1506⟩,⟨Z2427,Z6896,Z2427,Z2427⟩,⟨(R u121 Z3149 121),Z7513,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4752 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,Z5750,Z1623,Z1623⟩,⟨(R u116 Z2578 116),Z7013,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3277,Z7654,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3509,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R Z4908 u12 12),Z1158,Z1158⟩,⟨(R u101 Z1985 101),Z6260,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2827,(R (R Z7294 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3780,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1378 91),Z5086,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6475,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),Z7423,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z745,Z4182,Z745,Z745⟩,⟨Z1526,Z5432,Z1526,Z1526⟩,⟨Z2444,Z6932,Z2444,Z2444⟩,⟨Z3187,Z7554,Z3187,Z3187⟩⟩,⟨⟨Z924,(R (R Z4784 u8 8) u72 72),Z924,Z924⟩,⟨Z1647,Z5848,Z1647,Z1647⟩,⟨(R u116 Z2630 116),Z7057,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3298,Z7700,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3577,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),(R Z4945 u12 12),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6319,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2855,(R (R Z7327 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨Z669,Z3826,Z669,Z669⟩,⟨(R u27 Z1395 27),Z5177,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2359,Z6590,Z2359,Z2359⟩,⟨(R u121 Z2977 121),Z7458,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4537,Z770,Z770⟩,⟨Z1546,Z5506,Z1546,Z1546⟩,⟨Z2470,Z6953,Z2470,Z2470⟩,⟨Z3209,(R (R Z7579 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4815 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1758 98),(R (R Z6050 u21 21) u85 85),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u116 Z2688 116),Z7080,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3314,Z7785,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,Z7836,(R u1 Z12 1)⟩,⟨Z1109,(R (R Z4858 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u116 Z1850 116),Z6098,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2753,(R (R Z7106 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z352,Z3651,Z352,Z352⟩,⟨Z1249,(R Z5008 u12 12),Z1249,Z1249⟩,⟨(R u98 Z2160 98),Z6382,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u116 Z2890 116),Z7375,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u10 Z689 10),Z3879,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1476,Z5340,Z1476,Z1476⟩,⟨Z2402,Z6704,Z2402,Z2402⟩,⟨Z3105,(R (R Z7493 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z816,(R (R (R Z4739 u8 8) u12 12) u72 72),Z816,Z816⟩,⟨(R u91 Z1586 91),Z5692,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6981,Z2541,Z2541⟩,⟨Z3264,(R (R Z7621 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3460,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1141,(R (R Z4890 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6146,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2790,Z7147,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z531 27),Z3743,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1324 10),(R Z5040 u12 12),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),(R (R Z6430 u21 21) u85 85),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨Z2909,Z7408,Z2909,Z2909⟩⟩,⟨⟨Z721,(R (R Z4022 u8 8) u72 72),Z721,Z721⟩,⟨Z1510,(R Z5379 u36 36),Z1510,Z1510⟩,⟨Z2432,Z6917,Z2432,Z2432⟩,⟨Z3168,Z7531,Z3168,Z3168⟩⟩,⟨⟨Z887,(R (R Z4756 u8 8) u72 72),Z887,Z887⟩,⟨Z1630,(R Z5770 u36 36),Z1630,Z1630⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7024,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3281,Z7661,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R Z4914 u12 12),Z1180,Z1180⟩,⟨(R u101 Z1995 101),Z6282,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,Z7301,Z2834,Z2834⟩⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5098,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6498,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2945 121),Z7429,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,Z4242,Z753,Z753⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨(R u44 Z2448 44),Z6937,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3196,Z7560,Z3196,Z3196⟩⟩,⟨⟨Z932,(R (R (R Z4789 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨Z1651,Z5852,Z1651,Z1651⟩,⟨(R u116 Z2674 116),Z7065,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3302,Z7718,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3593,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,(R Z4957 u12 12),Z1206,Z1206⟩,⟨(R (R Z2059 u72 72) u102 102),Z6338,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2859,Z7334,Z2859,Z2859⟩⟩,⟨⟨Z673,Z3832,Z673,Z673⟩,⟨(R u27 Z1401 27),Z5190,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z6598,Z2368,Z2368⟩,⟨(R u121 Z2981 121),Z7463,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,(R Z4562 u36 36),Z774,Z774⟩,⟨Z1550,Z5571,Z1550,Z1550⟩,⟨Z2477,Z6958,Z2477,Z2477⟩,⟨Z3233,(R (R Z7585 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u4 Z995 4),(R (R Z4827 u8 8) u72 72),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6056,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2693 116),Z7084,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3323,Z7790,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,Z7847,(R u1 Z17 1)⟩,⟨Z1113,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z6108,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2768,Z7113,Z2768,Z2768⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3666,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1253 u72 72),(R (R Z5017 u12 12) u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2179 44),(R (R Z6402 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2894,Z7390,Z2894,Z2894⟩⟩,⟨⟨Z700,Z3883,Z700,Z700⟩,⟨(R Z1498 u85 85),Z5350,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2407,Z6886,Z2407,Z2407⟩,⟨(R u57 Z3118 57),(R (R Z7499 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4743 u8 8) u12 12) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5715 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2564 u34 34) u52 52),Z7001,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3268,(R (R Z7626 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨(R Z1145 u85 85),(R (R Z4896 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),Z6165,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2802 u102 102),Z7160,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u91 Z548 91),Z3749,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1354 u74 74),(R Z5053 u12 12),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2281 37),(R (R Z6444 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2930 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z726,(R (R Z4042 u8 8) u72 72),Z726,Z726⟩,⟨Z1514,Z5400,Z1514,Z1514⟩,⟨(R u44 Z2436 44),Z6921,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3175,Z7537,Z3175,Z3175⟩⟩,⟨⟨Z901,(R (R Z4761 u8 8) u72 72),Z901,Z901⟩,⟨Z1635,(R Z5784 u36 36),Z1635,Z1635⟩,⟨Z2594,Z7029,Z2594,Z2594⟩,⟨Z3285,Z7673,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),Z3563,(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36)⟩,⟨Z1184,(R Z4920 u12 12),Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z6294,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,Z7312,Z2841,Z2841⟩⟩,⟨⟨Z643,Z3814,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5115,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,Z6514,Z2339,Z2339⟩,⟨(R u57 Z2950 57),Z7438,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z758,Z4267,Z758,Z758⟩,⟨Z1536,Z5462,Z1536,Z1536⟩,⟨(R u44 Z2452 44),Z6943,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3201,(R (R Z7567 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4801 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z6030,Z1655,Z1655⟩,⟨(R u116 Z2680 116),(R (R Z7069 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3306,Z7724,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3603,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1216,(R Z4962 u12 12),Z1216,Z1216⟩,⟨(R u121 Z2093 121),Z6344,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2867,Z7340,Z2867,Z2867⟩⟩,⟨⟨(R u10 Z677 10),Z3854,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1423 91),(R Z5269 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2377 u102 102),Z6618,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7474,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z780,Z4659,Z780,Z780⟩,⟨(R u27 Z1558 27),(R Z5609 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2484 u108 108),(R (R Z6963 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3240,(R (R Z7599 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨Z1016,(R (R Z4836 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1788 u36 36),Z6070,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2697 116),Z7090,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3352,Z7803,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1885 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),Z7126,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z455 u74 74),Z3690,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5021 u12 12),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),(R (R Z6416 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u116 Z2898 116),Z7397,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z707,(R (R (R Z3974 u8 8) u12 12) u72 72),Z707,Z707⟩,⟨Z1502,Z5360,Z1502,Z1502⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,⟨(R u121 Z3138 121),Z7506,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4747 u8 8) u12 12) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1618,Z5737,Z1618,Z1618⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7007,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3272,Z7637,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3491,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,(R (R Z4901 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1971 37),Z6238,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z3756,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1358 u74 74),Z5076,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),Z6461,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2934 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,(R Z4094 u12 12),Z733,Z733⟩,⟨Z1518,Z5415,Z1518,Z1518⟩,⟨(R u44 Z2440 44),Z6927,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3182,Z7543,Z3182,Z3182⟩⟩,⟨⟨(R Z909 u2 2),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1642,Z5839,Z1642,Z1642⟩,⟨(R u116 Z2621 116),Z7036,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3292,Z7680,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3570,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1196 u85 85),(R Z4930 u12 12),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6299 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2850,(R (R Z7321 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z650,Z3820,Z650,Z650⟩,⟨(R u91 Z1391 91),Z5144,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z6578,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2955 57),Z7443,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z764,Z4303,Z764,Z764⟩,⟨Z1542,(R Z5469 u36 36),Z1542,Z1542⟩,⟨Z2463,Z6947,Z2463,Z2463⟩,⟨Z3205,(R (R Z7573 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4807 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6041,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2684 116),Z7074,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3310,Z7774,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3615,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1227 u8 8),(R Z4972 u12 12),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2106 121),Z6366,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,Z7362,Z2874,Z2874⟩⟩,⟨⟨Z681,Z3861,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5288,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2381 u102 102),Z6626,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7480,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),Z4722,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u27 Z1565 27),Z5635,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,(R (R Z7604 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u116 Z1028 116),(R (R Z4845 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1800,Z6080,Z1800,Z1800⟩,⟨(R u37 Z2703 37),(R (R Z7095 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3359,Z7809,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z7817,(R u1 Z9 1)⟩,⟨Z1106,(R (R Z4855 u8 8) u72 72),Z1106,Z1106⟩,⟨(R Z1817 u97 97),Z6094,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2738 101),(R (R Z7102 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z348 u72 72),Z3644,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1236,(R Z4989 u12 12),Z1236,Z1236⟩,⟨(R u44 Z2129 44),Z6377,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2887,Z7371,Z2887,Z2887⟩⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2395,Z6678,Z2395,Z2395⟩,⟨(R u116 Z3093 116),(R (R Z7489 u21 21) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z806,(R (R (R Z4736 u8 8) u12 12) u72 72),Z806,Z806⟩,⟨(R u91 Z1580 91),Z5661,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6977,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3260,(R (R Z7611 u21 21) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R (R Z4886 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1901 101),Z6138,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z7143,Z2784,Z2784⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3727,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1307,(R Z5033 u12 12),Z1307,Z1307⟩,⟨(R u44 Z2226 44),(R (R Z6425 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u116 Z2903 116),Z7403,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4002 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1507,Z5371,Z1507,Z1507⟩,⟨Z2429,Z6898,Z2429,Z2429⟩,⟨(R u121 Z3150 121),Z7516,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4753 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1626,Z5751,Z1626,Z1626⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7014,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3278,Z7655,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z4910 u12 12),Z1167,Z1167⟩,⟨(R u101 Z1986 101),Z6263,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2828,Z7296,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z3786,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z5089,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6476,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),Z7425,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z747,Z4210,Z747,Z747⟩,⟨Z1527,Z5436,Z1527,Z1527⟩,⟨Z2445,(R (R Z6933 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3192,Z7555,Z3192,Z3192⟩⟩,⟨⟨Z926,(R (R Z4785 u8 8) u72 72),Z926,Z926⟩,⟨Z1648,Z5849,Z1648,Z1648⟩,⟨Z2632,Z7059,Z2632,Z2632⟩,⟨Z3299,Z7702,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z247,Z3579,Z247,Z247⟩,⟨Z1201,(R Z4953 u12 12),Z1201,Z1201⟩,⟨Z2042,Z6320,Z2042,Z2042⟩,⟨Z2856,(R (R Z7329 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z670,Z3828,Z670,Z670⟩,⟨(R u27 Z1396 27),Z5187,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2362,Z6592,Z2362,Z2362⟩,⟨(R u121 Z2978 121),Z7459,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4538,Z771,Z771⟩,⟨Z1547,Z5507,Z1547,Z1547⟩,⟨Z2471,Z6954,Z2471,Z2471⟩,⟨Z3210,(R (R Z7580 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z985,(R (R (R Z4816 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6052 u21 21) u85 85),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u116 Z2689 116),Z7081,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3315,Z7786,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,Z7840,(R u1 Z13 1)⟩,⟨Z1110,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6099,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2758,Z7109,Z2758,Z2758⟩⟩,⟨⟨Z406,Z3661,Z406,Z406⟩,⟨(R Z1250 u72 72),(R (R Z5012 u12 12) u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6390,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u116 Z2891 116),Z7376,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u10 Z690 10),Z3880,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1483,Z5341,Z1483,Z1483⟩,⟨Z2403,Z6708,Z2403,Z2403⟩,⟨(R u57 Z3106 57),(R (R Z7495 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z819,(R (R (R Z4740 u8 8) u12 12) u72 72),Z819,Z819⟩,⟨(R u91 Z1590 91),Z5704,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,Z6983,Z2548,Z2548⟩,⟨Z3265,(R (R Z7622 u21 21) u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),(R (R Z4892 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z6149,Z1958,Z1958⟩,⟨Z2794,Z7149,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z541 91),Z3745,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,(R Z5041 u12 12),Z1329,Z1329⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),(R (R Z6438 u21 21) u85 85),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u57 Z2915 57),Z7409,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4034 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1511,(R Z5380 u36 36),Z1511,Z1511⟩,⟨Z2433,Z6918,Z2433,Z2433⟩,⟨Z3172,Z7533,Z3172,Z3172⟩⟩,⟨⟨Z894,(R (R Z4757 u8 8) u72 72),Z894,Z894⟩,⟨Z1631,(R Z5771 u36 36),Z1631,Z1631⟩,⟨(R u98 Z2584 98),Z7025,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3282,Z7662,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3547,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1181,(R Z4915 u12 12),Z1181,Z1181⟩,⟨(R u101 Z1996 101),Z6286,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2836,Z7304,Z2836,Z2836⟩⟩,⟨⟨Z621,Z3810,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5100,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6500,Z2325,Z2325⟩,⟨(R u57 Z2947 57),Z7431,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z754,Z4246,Z754,Z754⟩,⟨Z1533,Z5452,Z1533,Z1533⟩,⟨Z2449,Z6938,Z2449,Z2449⟩,⟨Z3198,Z7564,Z3198,Z3198⟩⟩,⟨⟨Z933,(R (R Z4795 u8 8) u72 72),Z933,Z933⟩,⟨Z1652,Z5869,Z1652,Z1652⟩,⟨(R u116 Z2675 116),Z7066,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3303,Z7720,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3596,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1208,(R Z4958 u12 12),Z1208,Z1208⟩,⟨(R (R Z2060 u72 72) u102 102),Z6341,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2861,Z7335,Z2861,Z2861⟩⟩,⟨⟨Z674,Z3835,Z674,Z674⟩,⟨(R u27 Z1403 27),Z5191,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,Z6599,Z2371,Z2371⟩,⟨(R u121 Z2982 121),Z7465,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,(R Z4574 u36 36),Z775,Z775⟩,⟨Z1551,Z5587,Z1551,Z1551⟩,⟨Z2481,(R (R Z6959 u21 21) u85 85),Z2481,Z2481⟩,⟨Z3234,(R (R Z7586 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u4 Z1001 4),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6066,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u116 Z2694 116),Z7086,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3339,Z7794,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3412,Z7852,(R (R u1 Z18 1) u2 2)⟩,⟨Z1114,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1881 37),Z6110,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2774 u38 38),Z7115,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z417 1),Z3668,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5018 u12 12) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,(R (R Z6404 u21 21) u85 85),Z2207,Z2207⟩,⟨Z2895,Z7391,Z2895,Z2895⟩⟩,⟨⟨Z701,Z3884,Z701,Z701⟩,⟨(R Z1499 u85 85),Z5351,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2411,Z6887,Z2411,Z2411⟩,⟨(R u121 Z3132 121),Z7501,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z826,(R (R (R Z4744 u8 8) u12 12) u72 72),Z826,Z826⟩,⟨(R u91 Z1597 91),Z5734,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7003,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3269,(R (R Z7630 u21 21) u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3472,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1146 u85 85),(R (R Z4898 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),Z6166,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2803 u102 102),Z7161,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z550 91),Z3750,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,Z5073,Z1355,Z1355⟩,⟨(R u37 Z2284 37),(R (R Z6446 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2931 121),(R (R Z7414 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z728,(R (R Z4046 u8 8) u72 72),Z728,Z728⟩,⟨Z1515,Z5401,Z1515,Z1515⟩,⟨Z2437,Z6923,Z2437,Z2437⟩,⟨Z3178,Z7538,Z3178,Z3178⟩⟩,⟨⟨(R Z904 u2 2),(R (R Z4764 u8 8) u72 72),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1636,Z5798,Z1636,Z1636⟩,⟨(R Z2616 u52 52),Z7030,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3286,Z7675,Z3286,Z3286⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36),Z3564,(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36),(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36)⟩,⟨Z1193,(R Z4922 u12 12),Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z6295,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2843,Z7314,Z2843,Z2843⟩⟩,⟨⟨Z645,Z3816,Z645,Z645⟩,⟨(R u91 Z1388 91),Z5116,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6526,Z2345,Z2345⟩,⟨(R u57 Z2951 57),Z7439,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z759,Z4269,Z759,Z759⟩,⟨Z1539,Z5463,Z1539,Z1539⟩,⟨(R u44 Z2453 44),Z6944,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3202,(R (R Z7569 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4802 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,Z6032,Z1656,Z1656⟩,⟨(R u116 Z2681 116),Z7070,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3307,Z7770,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z3604,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1219,(R Z4963 u12 12),Z1219,Z1219⟩,⟨(R u121 Z2096 121),Z6348,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2868,Z7341,Z2868,Z2868⟩⟩,⟨⟨(R u10 Z678 10),Z3858,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1424 91),(R Z5270 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z6620,Z2378,Z2378⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7476,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z781,Z4666,Z781,Z781⟩,⟨(R u27 Z1559 27),(R Z5610 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2485,(R (R Z6965 u21 21) u85 85),Z2485,Z2485⟩,⟨Z3245,(R (R Z7600 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u116 Z1019 116),(R (R Z4838 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1789 u36 36),Z6071,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2698 116),Z7092,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3353,Z7805,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z4876 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R u37 Z1888 37) u38 38),Z6126,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2779 u38 38),Z7137,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u10 Z478 10),Z3691,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5022 u12 12),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),(R (R Z6417 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2899,(R (R Z7398 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨Z711,(R (R Z3978 u8 8) u72 72),Z711,Z711⟩,⟨Z1503,Z5361,Z1503,Z1503⟩,⟨Z2418,Z6892,Z2418,Z2418⟩,⟨(R u121 Z3142 121),Z7507,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u1 Z833 1),(R (R (R Z4748 u8 8) u12 12) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1620,Z5747,Z1620,Z1620⟩,⟨(R u116 Z2571 116),Z7008,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3273,Z7640,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1155,(R (R Z4902 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u37 Z1972 37),(R (R Z6242 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,Z7166,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z558 91),Z3757,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),Z5077,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),Z6463,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2936 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z735,(R Z4106 u12 12),Z735,Z735⟩,⟨Z1519,Z5416,Z1519,Z1519⟩,⟨(R u44 Z2441 44),Z6929,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3183,Z7544,Z3183,Z3183⟩⟩,⟨⟨Z910,(R (R Z4776 u8 8) u72 72),Z910,Z910⟩,⟨Z1643,Z5842,Z1643,Z1643⟩,⟨(R u116 Z2623 116),Z7054,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3293,Z7685,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3572,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1197 u85 85),(R Z4937 u12 12),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6300 u21 21) u85 85),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2852,(R (R Z7323 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨Z665,Z3822,Z665,Z665⟩,⟨(R u91 Z1392 91),Z5158,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6580,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2973 121),Z7453,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,Z4305,Z765,Z765⟩,⟨Z1543,(R Z5470 u36 36),Z1543,Z1543⟩,⟨Z2464,Z6948,Z2464,Z2464⟩,⟨Z3206,(R (R Z7575 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4809 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6042,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2685 116),Z7076,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3311,Z7775,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3616,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1228,(R (R Z4981 u12 12) u36 36),Z1228,Z1228⟩,⟨(R Z2112 u97 97),Z6369,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2875,Z7364,Z2875,Z2875⟩⟩,⟨⟨(R u10 Z682 10),Z3862,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1428 91),Z5291,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,Z6628,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7481,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),Z4731,(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u27 Z1566 27),Z5636,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2499 57),(R (R Z6970 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3252,(R (R Z7606 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u116 Z1030 116),(R (R Z4847 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1812 u97 97),Z6082,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u37 Z2708 37),(R (R Z7096 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3372,Z7810,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3380,Z7834,(R u1 Z10 1)⟩,⟨Z1107,(R (R Z4856 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u98 Z1845 98),Z6095,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2740 101),(R (R Z7104 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3645,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1238,(R (R Z4992 u12 12) u36 36),Z1238,Z1238⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6378,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2888,Z7372,Z2888,Z2888⟩⟩,⟨⟨Z687,Z3875,Z687,Z687⟩,⟨(R Z1469 u21 21),Z5323,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2398,Z6680,Z2398,Z2398⟩,⟨(R u116 Z3096 116),(R (R Z7490 u21 21) u85 85),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z807,(R (R (R Z4737 u8 8) u12 12) u72 72),Z807,Z807⟩,⟨(R u91 Z1584 91),(R Z5665 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6979,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3262,(R (R Z7618 u21 21) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,(R (R Z4887 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1902 101),Z6139,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2786,Z7144,Z2786,Z2786⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u12 12),Z3729,(R (R u10 (R Z485 u2 2) 10) u12 12),(R (R u10 (R Z485 u2 2) 10) u12 12)⟩,⟨Z1318,(R Z5038 u12 12),Z1318,Z1318⟩,⟨(R u44 Z2229 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u116 Z2904 116),Z7405,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4006 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1508,Z5372,Z1508,Z1508⟩,⟨Z2430,Z6899,Z2430,Z2430⟩,⟨Z3158,Z7519,Z3158,Z3158⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4754 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1628,(R Z5757 u36 36),Z1628,Z1628⟩,⟨(R u116 Z2580 116),Z7015,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3279,Z7657,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,(R (R Z4911 u12 12) u36 36),Z1173,Z1173⟩,⟨(R u101 Z1987 101),Z6270,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2829,Z7298,Z2829,Z2829⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3787,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1380 91),Z5090,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6484,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2943 121),Z7426,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z751,Z4226,Z751,Z751⟩,⟨Z1528,Z5439,Z1528,Z1528⟩,⟨(R u44 Z2446 44),Z6934,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3194,Z7558,Z3194,Z3194⟩⟩,⟨⟨Z930,(R (R Z4786 u8 8) u72 72),Z930,Z930⟩,⟨Z1649,Z5850,Z1649,Z1649⟩,⟨Z2639,Z7060,Z2639,Z2639⟩,⟨Z3300,Z7703,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3589,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1202,(R Z4955 u12 12),Z1202,Z1202⟩,⟨Z2054,Z6326,Z2054,Z2054⟩,⟨Z2857,(R (R Z7330 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨Z671,Z3829,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5188,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,Z6594,Z2365,Z2365⟩,⟨(R u121 Z2979 121),Z7460,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,Z4542,Z772,Z772⟩,⟨Z1548,Z5508,Z1548,Z1548⟩,⟨Z2475,Z6956,Z2475,Z2475⟩,⟨Z3211,(R (R Z7582 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z989,(R (R Z4822 u8 8) u72 72),Z989,Z989⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6053,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u116 Z2690 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3316,Z7788,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,Z7842,(R u1 Z15 1)⟩,⟨Z1111,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1878 37),Z6100,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2764,Z7110,Z2764,Z2764⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3663,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1251 u72 72),(R (R Z5013 u12 12) u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2170,Z6394,Z2170,Z2170⟩,⟨(R u116 Z2892 116),Z7386,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z691,Z3881,Z691,Z691⟩,⟨(R Z1494 u85 85),Z5345,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,Z6710,Z2404,Z2404⟩,⟨(R u57 Z3112 57),(R (R Z7496 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z822,(R (R (R (R Z4741 u8 8) u12 12) u36 36) u72 72),Z822,Z822⟩,⟨(R u91 Z1591 91),(R Z5710 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2562 u34 34) u52 52),Z6986,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3266,(R (R Z7624 u21 21) u85 85),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3469,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1143 u85 85),(R (R Z4893 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1959 37),Z6150,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,Z7150,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z544 91),Z3746,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,(R Z5044 u12 12),Z1344,Z1344⟩,⟨Z2276,(R (R Z6440 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u57 Z2916 57),Z7410,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4035 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1512,(R Z5381 u36 36),Z1512,Z1512⟩,⟨Z2434,(R (R Z6919 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3173,Z7534,Z3173,Z3173⟩⟩,⟨⟨Z896,(R (R (R Z4758 u8 8) u36 36) u72 72),Z896,Z896⟩,⟨Z1632,(R Z5772 u36 36),Z1632,Z1632⟩,⟨(R u98 Z2586 98),Z7026,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3283,Z7664,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12),Z3550,(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12),(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12)⟩,⟨Z1182,(R Z4917 u12 12),Z1182,Z1182⟩,⟨(R u101 Z1997 101),Z6290,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,(R (R Z7307 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨Z628,Z3811,Z628,Z628⟩,⟨(R u91 Z1384 91),Z5104,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨(R u57 Z2948 57),Z7432,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z755,Z4250,Z755,Z755⟩,⟨Z1534,Z5460,Z1534,Z1534⟩,⟨Z2450,Z6940,Z2450,Z2450⟩,⟨Z3199,Z7565,Z3199,Z3199⟩⟩,⟨⟨Z934,(R (R Z4799 u8 8) u72 72),Z934,Z934⟩,⟨Z1653,Z5870,Z1653,Z1653⟩,⟨(R u116 Z2676 116),Z7067,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3304,Z7721,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3599,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1210,(R Z4959 u12 12),Z1210,Z1210⟩,⟨(R (R Z2061 u72 72) u102 102),Z6342,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2862,Z7337,Z2862,Z2862⟩⟩,⟨⟨Z675,Z3837,Z675,Z675⟩,⟨(R u91 Z1421 91),Z5192,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6610,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7466,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z776,Z4633,Z776,Z776⟩,⟨Z1552,Z5596,Z1552,Z1552⟩,⟨(R Z2482 u108 108),(R (R Z6960 u21 21) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3236,(R (R Z7587 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u4 Z1003 4),(R (R Z4831 u8 8) u72 72),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z7087,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3341,Z7795,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1882 37),Z6111,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2776 u38 38),Z7119,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3670,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5019 u12 12) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,(R (R Z6406 u21 21) u85 85),Z2214,Z2214⟩,⟨(R u116 Z2896 116),Z7395,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z705,Z3888,Z705,Z705⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨Z2412,(R (R Z6888 u21 21) u85 85),Z2412,Z2412⟩,⟨(R u121 Z3136 121),Z7503,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4745 u8 8) u12 12) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z5735,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2567 u34 34) u52 52),Z7004,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3270,(R (R Z7631 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3475,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1147,(R (R Z4899 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u37 Z1969 37),Z6167,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2804 u102 102),Z7162,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z554 91),Z3752,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),Z5074,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2285 37),Z6458,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2932 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z729,(R Z4054 u12 12),Z729,Z729⟩,⟨Z1516,Z5402,Z1516,Z1516⟩,⟨Z2438,Z6924,Z2438,Z2438⟩,⟨Z3180,Z7540,Z3180,Z3180⟩⟩,⟨⟨(R Z906 u2 2),(R (R Z4765 u8 8) u72 72),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1640,Z5822,Z1640,Z1640⟩,⟨(R Z2618 u52 52),Z7034,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3288,Z7676,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36),Z3566,(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36),(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36)⟩,⟨Z1194,(R Z4926 u12 12),Z1194,Z1194⟩,⟨Z2011,Z6296,Z2011,Z2011⟩,⟨Z2847,Z7317,Z2847,Z2847⟩⟩,⟨⟨Z647,Z3817,Z647,Z647⟩,⟨(R u91 Z1389 91),Z5126,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z6570,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2953 57),Z7441,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,Z4271,Z760,Z760⟩,⟨Z1540,(R Z5465 u36 36),Z1540,Z1540⟩,⟨(R u44 Z2454 44),Z6945,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3203,(R (R Z7570 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1657,Z6038,Z1657,Z1657⟩,⟨(R u116 Z2682 116),Z7071,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3308,Z7771,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z300,Z3613,Z300,Z300⟩,⟨(R Z1224 u8 8),(R Z4964 u12 12),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2100 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2869,Z7344,Z2869,Z2869⟩⟩,⟨⟨Z679,Z3859,Z679,Z679⟩,⟨(R u91 Z1425 91),(R Z5274 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2379 u102 102),Z6622,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7477,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z787,Z4710,Z787,Z787⟩,⟨(R u27 Z1560 27),(R Z5615 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2486 u108 108),(R (R Z6966 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3246,(R (R Z7602 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u116 Z1022 116),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1791,Z6072,Z1791,Z1791⟩,⟨(R u116 Z2699 116),Z7093,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3355,Z7806,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,(R (R Z4882 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z6134,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2780,Z7139,Z2780,Z2780⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u12 12),Z3692,(R (R u10 (R Z480 u2 2) 10) u12 12),(R (R u10 (R Z480 u2 2) 10) u12 12)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5026 u12 12),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),(R (R Z6418 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2900,Z7399,Z2900,Z2900⟩⟩,⟨⟨Z712,(R (R Z3982 u8 8) u72 72),Z712,Z712⟩,⟨Z1504,Z5362,Z1504,Z1504⟩,⟨Z2420,Z6893,Z2420,Z2420⟩,⟨(R u121 Z3143 121),Z7509,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u1 Z840 1),(R (R (R Z4749 u8 8) u12 12) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1621,Z5748,Z1621,Z1621⟩,⟨(R u98 Z2573 98),Z7010,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3274,Z7642,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1156,(R (R Z4903 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u37 Z1973 37),Z6250,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2813,Z7170,Z2813,Z2813⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3776,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u27 Z1364 27),Z5084,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),Z6464,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2937 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z738,(R Z4114 u12 12),Z738,Z738⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨(R u44 Z2442 44),Z6930,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3184,Z7545,Z3184,Z3184⟩⟩,⟨⟨Z914,(R (R Z4777 u8 8) u72 72),Z914,Z914⟩,⟨Z1644,Z5843,Z1644,Z1644⟩,⟨(R u116 Z2626 116),(R (R Z7055 u21 21) u85 85),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3294,Z7697,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3574,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1198 u85 85),(R Z4939 u12 12),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6304,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2853,(R (R Z7324 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨Z666,Z3823,Z666,Z666⟩,⟨(R u91 Z1393 91),Z5174,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),Z6582,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2975 121),Z7455,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4307,Z766,Z766⟩,⟨Z1544,Z5490,Z1544,Z1544⟩,⟨Z2465,Z6950,Z2465,Z2465⟩,⟨Z3207,(R (R Z7576 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4811 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6043,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2686 116),Z7077,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3312,Z7782,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3619,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1229,(R Z4984 u12 12),Z1229,Z1229⟩,⟨Z2117,Z6370,Z2117,Z2117⟩,⟨Z2879,Z7367,Z2879,Z2879⟩⟩,⟨⟨(R u10 Z683 10),Z3866,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1429 91),Z5309,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6654,Z2388,Z2388⟩,⟨Z3052,Z7482,Z3052,Z3052⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4733 u8 8) u12 12) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z5637,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z6973,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,(R (R Z7607 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u116 Z1033 116),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1813 u97 97),Z6084,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 Z2729 101),(R (R Z7098 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3373,Z7811,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3382,Z7835,(R u1 Z11 1)⟩,⟨Z1108,(R (R Z4857 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6097,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R Z2748 u85 85),(R (R Z7105 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z350 u72 72),Z3647,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1248 u72 72),(R Z5005 u12 12),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u98 Z2148 98),Z6379,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2889,Z7374,Z2889,Z2889⟩⟩,⟨⟨(R u10 Z688 10),Z3876,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1470,Z5326,Z1470,Z1470⟩,⟨Z2401,Z6682,Z2401,Z2401⟩,⟨(R Z3101 u108 108),(R (R Z7492 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z815,(R (R (R Z4738 u8 8) u12 12) u72 72),Z815,Z815⟩,⟨(R u91 Z1585 91),(R Z5670 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2537 u97 97),Z6980,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3263,(R (R Z7620 u21 21) u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R (R Z4888 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1903 101),Z6140,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2788,Z7146,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z524 27),Z3742,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u10 Z1321 10),(R Z5039 u12 12),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2235 44),(R (R Z6428 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2905,Z7406,Z2905,Z2905⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1509,(R Z5374 u36 36),Z1509,Z1509⟩,⟨Z2431,Z6900,Z2431,Z2431⟩,⟨Z3166,Z7520,Z3166,Z3166⟩⟩,⟨⟨Z883,(R (R Z4755 u8 8) u72 72),Z883,Z883⟩,⟨Z1629,(R Z5767 u36 36),Z1629,Z1629⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7022,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3280,Z7658,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1174 u21 21),(R Z4912 u12 12),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1988 101),Z6274,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2830,Z7299,Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z3789,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z5091,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6488,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2944 121),Z7428,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z752,Z4237,Z752,Z752⟩,⟨Z1529,Z5441,Z1529,Z1529⟩,⟨(R u44 Z2447 44),Z6935,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3195,Z7559,Z3195,Z3195⟩⟩,⟨⟨Z931,(R (R Z4788 u8 8) u72 72),Z931,Z931⟩,⟨Z1650,Z5851,Z1650,Z1650⟩,⟨Z2646,Z7063,Z2646,Z2646⟩,⟨Z3301,Z7704,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3591,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1205,(R (R Z4956 u12 12) u36 36),Z1205,Z1205⟩,⟨(R Z2058 u102 102),Z6330,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2858,(R (R Z7331 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z672 10),Z3830,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1399 27),Z5189,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,Z6596,Z2367,Z2367⟩,⟨(R u121 Z2980 121),Z7462,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,Z4546,Z773,Z773⟩,⟨Z1549,Z5569,Z1549,Z1549⟩,⟨Z2476,Z6957,Z2476,Z2476⟩,⟨Z3219,(R (R Z7583 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u4 Z992 4),(R (R Z4826 u8 8) u72 72),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6055,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u116 Z2692 116),Z7083,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3317,Z7789,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,Z7846,(R u1 Z16 1)⟩,⟨Z1112,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1879 37),Z6106,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2766,Z7112,Z2766,Z2766⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3665,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1252 u72 72),(R (R Z5014 u12 12) u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2175 44),Z6396,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2893,Z7389,Z2893,Z2893⟩⟩,⟨⟨Z699,Z3882,Z699,Z699⟩,⟨(R Z1495 u85 85),Z5349,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,Z6885,Z2406,Z2406⟩,⟨(R u57 Z3117 57),(R (R Z7498 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4742 u8 8) u12 12) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5714 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2563 u52 52),Z6990,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3267,(R (R Z7625 u21 21) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3470,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1144 u85 85),(R (R Z4894 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1960 37),Z6151,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2800 u102 102),Z7151,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u91 Z546 91),Z3747,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,(R Z5051 u12 12),Z1348,Z1348⟩,⟨(R u37 Z2278 37),(R (R Z6442 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2929 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,(R (R Z4038 u8 8) u72 72),Z724,Z724⟩,⟨Z1513,Z5399,Z1513,Z1513⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨Z3174,Z7536,Z3174,Z3174⟩⟩,⟨⟨Z898,(R (R Z4760 u8 8) u72 72),Z898,Z898⟩,⟨Z1634,(R Z5773 u36 36),Z1634,Z1634⟩,⟨(R u98 Z2587 98),Z7028,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3284,Z7665,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36),Z3551,(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36),(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36)⟩,⟨Z1183,(R Z4919 u12 12),Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z6293,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,Z7311,Z2840,Z2840⟩⟩,⟨⟨Z640,Z3813,Z640,Z640⟩,⟨(R u91 Z1385 91),Z5111,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2333,Z6512,Z2333,Z2333⟩,⟨(R u57 Z2949 57),Z7435,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z757,Z4265,Z757,Z757⟩,⟨Z1535,Z5461,Z1535,Z1535⟩,⟨Z2451,Z6941,Z2451,Z2451⟩,⟨Z3200,Z7566,Z3200,Z3200⟩⟩,⟨⟨Z935,(R (R Z4800 u8 8) u72 72),Z935,Z935⟩,⟨Z1654,Z5871,Z1654,Z1654⟩,⟨(R u116 Z2677 116),Z7068,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3305,Z7722,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z3602,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1214,(R Z4960 u12 12),Z1214,Z1214⟩,⟨(R (R Z2063 u72 72) u102 102),Z6343,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2863,Z7338,Z2863,Z2863⟩⟩,⟨⟨(R u10 Z676 10),Z3841,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1422 91),Z5206,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2376 u102 102),Z6612,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7467,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,Z4657,Z777,Z777⟩,⟨(R u27 Z1554 27),Z5606,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2483 u108 108),(R (R Z6962 u21 21) u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3239,(R (R Z7597 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R Z1011 u52 52),(R (R Z4834 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1787 u36 36),Z6069,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2696 116),Z7089,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3351,Z7796,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1883 37),Z6114,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2777 u38 38),Z7122,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3689,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5020 u12 12) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),(R (R Z6414 u21 21) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u116 Z2897 116),Z7396,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z706,Z3890,Z706,Z706⟩,⟨Z1501,Z5356,Z1501,Z1501⟩,⟨Z2414,Z6889,Z2414,Z2414⟩,⟨(R u121 Z3137 121),Z7504,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4746 u8 8) u12 12) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R u116 Z2568 116),Z7006,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3271,Z7634,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3489,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1148,(R (R Z4900 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6234,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2805 u102 102),Z7164,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z555 91),Z3754,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1357 u74 74),Z5075,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),Z6460,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2933 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z732,(R Z4078 u12 12),Z732,Z732⟩,⟨Z1517,Z5414,Z1517,Z1517⟩,⟨Z2439,Z6926,Z2439,Z2439⟩,⟨Z3181,Z7541,Z3181,Z3181⟩⟩,⟨⟨(R Z908 u2 2),(R (R Z4766 u8 8) u72 72),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1641,Z5834,Z1641,Z1641⟩,⟨(R Z2619 u52 52),Z7035,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3291,Z7679,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3568,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1195 u85 85),(R (R Z4927 u12 12) u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6298 u21 21) u85 85),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2849,(R (R Z7320 u21 21) u85 85),Z2849,Z2849⟩⟩,⟨⟨Z648,Z3818,Z648,Z648⟩,⟨(R u91 Z1390 91),Z5127,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z6572,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2954 57),Z7442,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z761,Z4301,Z761,Z761⟩,⟨Z1541,(R Z5466 u36 36),Z1541,Z1541⟩,⟨Z2455,(R (R Z6946 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3204,(R (R Z7572 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4806 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z6040,Z1658,Z1658⟩,⟨(R u116 Z2683 116),Z7073,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3309,Z7773,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z320,Z3614,Z320,Z320⟩,⟨(R Z1225 u8 8),(R Z4965 u12 12),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2102 121),Z6358,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2873,Z7347,Z2873,Z2873⟩⟩,⟨⟨Z680,Z3860,Z680,Z680⟩,⟨(R u91 Z1426 91),Z5287,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2380 u102 102),Z6624,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7478,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z793,Z4714,Z793,Z793⟩,⟨(R u27 Z1564 27),Z5634,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2487 u108 108),(R (R Z6968 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3247,(R (R Z7603 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z1026,(R (R Z4842 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1799,Z6078,Z1799,Z1799⟩,⟨Z2700,Z7094,Z2700,Z2700⟩,⟨Z3357,Z7807,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R (R Z4883 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z6136,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2781,Z7140,Z2781,Z2781⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u12 12),Z3694,(R (R u10 (R Z481 u2 2) 10) u12 12),(R (R u10 (R Z481 u2 2) 10) u12 12)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5027 u12 12),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R (R Z6419 u21 21) u85 85),Z2222,Z2222⟩,⟨Z2901,Z7400,Z2901,Z2901⟩⟩,⟨⟨Z713,(R (R Z3986 u8 8) u72 72),Z713,Z713⟩,⟨Z1505,Z5366,Z1505,Z1505⟩,⟨Z2421,Z6895,Z2421,Z2421⟩,⟨(R u121 Z3144 121),Z7510,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4750 u8 8) u12 12) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,Z5749,Z1622,Z1622⟩,⟨(R u98 Z2577 98),Z7011,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3275,Z7652,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1157,(R Z4906 u12 12),Z1157,Z1157⟩,⟨(R u37 Z1974 37),Z6258,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2815,Z7171,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z3778,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u27 Z1377 27),Z5085,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z6473,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),(R (R Z7422 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,Z4146,Z739,Z739⟩,⟨Z1524,Z5431,Z1524,Z1524⟩,⟨Z2443,Z6931,Z2443,Z2443⟩,⟨Z3186,Z7552,Z3186,Z3186⟩⟩,⟨⟨Z921,(R (R Z4783 u8 8) u72 72),Z921,Z921⟩,⟨Z1646,Z5847,Z1646,Z1646⟩,⟨(R u116 Z2627 116),Z7056,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3295,Z7699,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3575,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1199,(R (R Z4942 u12 12) u36 36),Z1199,Z1199⟩,⟨(R (R Z2036 u8 8) u36 36),Z6314,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2854,(R (R Z7326 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨Z668,Z3824,Z668,Z668⟩,⟨Z1394,Z5175,Z1394,Z1394⟩,⟨Z2358,Z6584,Z2358,Z2358⟩,⟨(R u121 Z2976 121),Z7456,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4526,Z768,Z768⟩,⟨Z1545,Z5493,Z1545,Z1545⟩,⟨Z2469,Z6951,Z2469,Z2469⟩,⟨Z3208,(R (R Z7577 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4812 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1752 98),Z6046,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2687 116),Z7079,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3313,Z7784,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z343,Z3620,Z343,Z343⟩,⟨Z1231,(R Z4985 u12 12),Z1231,Z1231⟩,⟨(R u44 Z2118 44),Z6371,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2884 u52 52),Z7368,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u10 Z684 10),Z3868,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1430 91),Z5314,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z6666,Z2389,Z2389⟩,⟨(R Z3074 u52 52),Z7486,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R (R (R Z4734 u8 8) u12 12) u72 72),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u27 Z1571 27),Z5648,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z6974,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,(R (R Z7609 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R Z1036 u68 68),(R (R Z4852 u8 8) u72 72),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1814 u97 97),Z6092,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u101 Z2732 101),(R (R Z7099 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3375,Z7815,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34728 ok34728)
