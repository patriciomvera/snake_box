import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s21837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 806241101328810020) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 8781650068370359042084) (lf 3020201997) (lf 3020201997)) (lf 9076798001593970114710) (lf 8658083965)) (node (node (lf 927837191354310790) (lf 693631313797922828) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515699) (lf 8781650087062056714310) (lf 1515699) (lf 1515699)) (lf 140202699579551) (lf 3227975)) (node (node (lf 88521223397517) (lf 846754800640425998) (lf 88521223397517) (lf 88521223397517)) (lf 12953575599) (lf 8121032807) (lf 138548935098396)) (node (node (lf 1008911880453062808) (lf 8781388857392947822624) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 876635) (lf 1859763) (lf 6346436651858344083484))) (node (node (node (lf 4630618117) (lf 135801497845808) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 990888681219424304) (lf 11879702695) (lf 11879702695)) (lf 8255135771) (lf 3252619)) (node (node (lf 98966516727954) (lf 8117360102938608271372) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622761) (lf 1153042459476688988) (lf 12416622761) (lf 12416622761)) (lf 6510321745) (lf 3277149)) (node (node (lf 14832345229) (lf 8781650056275731136526) (lf 14832345229) (lf 14832345229)) (lf 106115557105825) (lf 8389484589) (lf 123156845821996)) (node (node (lf 99517413531813) (lf 8191237162221244547104) (lf 99517413531813) (lf 99517413531813)) (lf 1695823) (lf 1040503) (lf 8486466139891008454702))) (node (node (node (lf 13490135175) (lf 135802840023108) (lf 13490135175) (lf 13490135175)) (node (lf 1450033) (lf 891816085681651772) (lf 1450033) (lf 1450033)) (lf 12839492374438441861148) (lf 3178785)) (node (node (lf 10805780631) (lf 999876089399083020) (lf 10805780631) (lf 10805780631)) (lf 16845856923) (lf 140752589652128) (lf 3391859)) (node (node (lf 122606352326807) (lf 792718203792261146) (lf 122606352326807) (lf 122606352326807)) (lf 1630403) (lf 1144045712696787118) (lf 116561118134336)) (node (node (lf 15503581351) (lf 1071944679627227168) (lf 15503581351) (lf 15503581351)) (lf 16040714383) (lf 16980598971) (lf 8486529212276024311894))) (node (node (node (lf 112711552966797) (lf 135805658841168) (lf 112711552966797) (lf 112711552966797)) (node (lf 483379) (lf 107759119499332) (lf 483379) (lf 483379)) (lf 8265136760400524181660) (lf 3522875)) (node (node (lf 981871590655615122) (lf 8117288046444081840142) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 134155788370116) (lf 1638595)) (node (node (lf 8191210140077751713934) (lf 999883785980477466) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12027736550504854511682) (lf 8657707057) (lf 136354743648356)) (node (node (lf 12550791341) (lf 8117450188125295378468) (lf 12550791341) (lf 12550791341)) (lf 14295916741) (lf 1153060609606975708) (lf 98415820800014)))) (node (node (node (node (lf 90119) (lf 135800692539428) (lf 90119) (lf 90119)) (node (lf 11879686285) (lf 846773493948710960) (lf 11879686285) (lf 11879686285)) (lf 8120967255) (lf 8658067521)) (node (node (lf 1269907) (lf 8781343810401557757964) (lf 1269907) (lf 1269907)) (node (lf 1466535) (lf 120953259130960) (lf 1466535) (lf 1466535)) (lf 9371954918371161129118) (lf 3195211)) (node (node (lf 12684861595) (lf 8117450176030667472910) (lf 12684861595) (lf 12684861595)) (lf 17114325179) (lf 876643) (lf 102265185058846)) (node (node (lf 15235063971) (lf 792721500716531744) (lf 15235063971) (lf 15235063971)) (lf 1794253) (lf 8389566517) (lf 7084387479601361141788))) (node (node (node (lf 2617368583) (lf 135801498042416) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 1153018270220681264) (lf 97318524477583) (lf 97318524477583)) (lf 14832853147) (lf 3260685)) (node (node (lf 116560313417880) (lf 846753701128798220) (lf 116560313417880) (lf 116560313417880)) (lf 12953526425) (lf 53332555735073) (lf 3211615)) (node (node (lf 1302559) (lf 720660608143589402) (lf 1302559) (lf 1302559)) (lf 141300197695665) (lf 1639378441198141484) (lf 139649520484396)) (node (node (lf 1026915284316102818) (lf 891800694129475616) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5436465167) (lf 2023655) (lf 9298167918430513791028))) (node (node (node (lf 13423018118) (lf 108863664291910) (lf 13423018118) (lf 13423018118)) (node (lf 4362477613) (lf 103361072988220) (lf 4362477613) (lf 4362477613)) (lf 139103053766869) (lf 3227941)) (node (node (lf 12416458905) (lf 8191345237617185357836) (lf 12416458905) (lf 12416458905)) (lf 68723839311931) (lf 15772459235) (lf 3473785)) (node (node (lf 87421577519247) (lf 846761399320805402) (lf 87421577519247) (lf 87421577519247)) (lf 1459221260487139394) (lf 1056879) (lf 138551351017536)) (node (node (lf 57727112241189) (lf 7305703376888051138596) (lf 57727112241189) (lf 57727112241189)) (lf 14698586323) (lf 16846119099) (lf 882803942651101196))) (node (node (node (lf 112161730035853) (lf 130853897093224) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466515) (lf 990899677141106756) (lf 1466515) (lf 1466515)) (lf 9298167940976408625308) (lf 3375425)) (node (node (lf 1286173) (lf 9445453619753585475598) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 1099004218327990436) (lf 1026937276360065108)) (node (node (lf 10625612834976808796184) (lf 990876587396923418) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 98531217821735768159698950) (lf 2056437) (lf 6346382606463792283672)) (node (node (lf 128654538801314) (lf 891802891542118436) (lf 128654538801314) (lf 128654538801314)) (lf 16443416773) (lf 1153060609204125884) (lf 1071955127135223822)))) (node (node (node (node (lf 286739) (lf 882803945067020336) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 8117450194722365145136) (lf 103915728511141) (lf 103915728511141)) (lf 6510256153) (lf 141304224751841)) (node (node (lf 12147957907) (lf 8781370831999322030092) (lf 12147957907) (lf 12147957907)) (node (lf 2023615) (lf 1071978764487606352) (lf 2023615) (lf 2023615)) (lf 6510338141) (lf 3211601)) (node (node (lf 121508719730843) (lf 891790798524825614) (lf 121508719730843) (lf 121508719730843)) (lf 35738356162593) (lf 1958123) (lf 125354929586206)) (node (node (lf 1351717) (lf 7231970441589584003104) (lf 1351717) (lf 1351717)) (lf 1925327) (lf 16712114357) (lf 9298167905236374257692))) (node (node (node (lf 1368199) (lf 103359462211635) (lf 1368199) (lf 1368199)) (node (lf 11745419407) (lf 999895881279586352) (lf 11745419407) (lf 11745419407)) (lf 14698569883) (lf 3211535)) (node (node (lf 14429659287) (lf 882782499758440460) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 8657838113) (lf 3342687)) (node (node (lf 34636831121423) (lf 7231862351899992031258) (lf 34636831121423) (lf 34636831121423)) (lf 9445602264933595545776) (lf 7449927727) (lf 116560312827956)) (node (node (lf 6912598055) (lf 87967910199328) (lf 6912598055) (lf 6912598055)) (lf 7449862223) (lf 140754200477940) (lf 9298276011418640646208))) (node (node (node (lf 106507) (lf 122052099571763) (lf 106507) (lf 106507)) (node (lf 106114751783081) (lf 8781641074365243818044) (lf 106114751783081) (lf 106114751783081)) (lf 139103322218709) (lf 3309873)) (node (node (lf 32437673631771) (lf 8781650055176219508748) (lf 32437673631771) (lf 32437673631771)) (lf 95509714830349899919622172) (lf 1876069) (lf 3359103)) (node (node (lf 122608365592731) (lf 8117450182627737239578) (lf 122608365592731) (lf 122608365592731)) (lf 117111747322053) (lf 7449944145) (lf 15436677222)) (node (node (lf 11342766245) (lf 8781442902787499622436) (lf 11342766245) (lf 11342766245)) (lf 14698569875) (lf 8389566557) (lf 990890333708189708))) (node (node (node (lf 9961593097067773902854) (lf 1153057310265835630) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716799950966136882) (lf 1153029265337155652) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 105784551419033653416149022) (lf 3178821)) (node (node (lf 33537051025421) (lf 738668409583337486) (lf 33537051025421) (lf 33537051025421)) (lf 9298023808193998979228) (lf 108203214782563847118798886) (lf 123155503644696)) (node (node (lf 10625756967207516209176) (lf 1071941381092343834) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 7896134315035445444742) (lf 2056439) (lf 7896161310237346398232)) (node (node (lf 1417261) (lf 990882084149657636) (lf 1417261) (lf 1417261)) (lf 6376054855) (lf 115457138711701987074490430) (lf 882803943590625306)))) (node (node (node (node (lf 1335431) (lf 1112497971423395888) (lf 1335431) (lf 1335431)) (node (lf 846773498580074636) (lf 8117459201921619902512) (lf 846773498580074636) (lf 846773498580074636)) (lf 1794139) (lf 1157564759124410560)) (node (node (lf 12147990681) (lf 8781388846397831544844) (lf 12147990681) (lf 12147990681)) (node (lf 4362543157) (lf 999920070535397468) (lf 4362543157) (lf 4362543157)) (lf 6510338129) (lf 3211609)) (node (node (lf 103914654638221) (lf 1071934784022380558) (lf 103914654638221) (lf 103914654638221)) (lf 96718788228421268288241712) (lf 1024107) (lf 105564391079976)) (node (node (lf 125905424130211) (lf 8781496943784004911136) (lf 125905424130211) (lf 125905424130211)) (lf 14832738501) (lf 16443547861) (lf 7896161321232462676012))) (node (node (node (lf 13355835527) (lf 990895284127760444) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 882808886426894396) (lf 16040452239) (lf 16040452239)) (lf 53332555817045) (lf 3162395)) (node (node (lf 14429708439) (lf 8117459182130410602508) (lf 14429708439) (lf 14429708439)) (lf 12685107355) (lf 141302345474209) (lf 3244397)) (node (node (lf 88521357615247) (lf 8781388854094412939290) (lf 88521357615247) (lf 88521357615247)) (lf 565315) (lf 140203773452463) (lf 105565599039546)) (node (node (lf 15503532199) (lf 990879885931806752) (lf 15503532199) (lf 15503532199)) (lf 16040714439) (lf 8523849851) (lf 9150548947436481200212))) (node (node (node (lf 1206980094170578948) (lf 12013338704) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 105564995961004) (lf 891820485338775620) (lf 105564995961004) (lf 105564995961004)) (lf 139103053717709) (lf 3408183)) (node (node (lf 85232590957989897410068490) (lf 6051252710184853962766) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 103916399665309) (lf 57731139018789) (lf 3539327)) (node (node (lf 8191075032088930599054) (lf 891797393983979546) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1026932878649893058) (lf 860209) (lf 126458870415456)) (node (node (lf 12416524453) (lf 8117414159328276348964) (lf 12416524453) (lf 12416524453)) (lf 6241820741) (lf 141304224768189) (lf 1071955127001006092))) (node (node (node (lf 95668115988614) (lf 639588119879991308) (lf 95668115988614) (lf 95668115988614)) (node (lf 12685058213) (lf 1071965570347958342) (lf 12685058213) (lf 12685058213)) (lf 123710025195679) (lf 3293509)) (node (node (lf 51129505521677) (lf 7305703364793423233038) (lf 51129505521677) (lf 51129505521677)) (lf 8523341883) (lf 1108016365720846502) (lf 105563585773596)) (node (node (lf 1008894837821505688) (lf 7231862355198526914592) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 13490512069) (lf 2056419) (lf 9150548914451132366872)) (node (node (lf 4094042157) (lf 1153011673150914596) (lf 4094042157) (lf 4094042157)) (lf 1108007568553951430) (lf 140203773386943) (lf 806241101060374560))))) (node (node (node (node (node (lf 90117) (lf 846775147242684452) (lf 90117) (lf 90117)) (node (lf 4094009357) (lf 1071946878650482724) (lf 4094009357) (lf 4094009357)) (lf 6510272597) (lf 8658083961)) (node (node (lf 1204243) (lf 8117261023746805940236) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 1071965570348154950) (lf 1564857) (lf 1564857)) (lf 9371954918371161194702) (lf 3260743)) (node (node (lf 103914654638235) (lf 8117414147233648443406) (lf 103914654638235) (lf 103914654638235)) (lf 12953575583) (lf 8121032745) (lf 139648446742556)) (node (node (lf 1335331) (lf 9445471644047699640352) (lf 1335331) (lf 1335331)) (lf 12175328519692063621130) (lf 1728691) (lf 900814493943431196))) (node (node (node (lf 4630814725) (lf 990890336124108848) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 999895880608383024) (lf 12819243183) (lf 12819243183)) (lf 14967087323) (lf 3178765)) (node (node (lf 116558702772370) (lf 8191147079233580695564) (lf 116558702772370) (lf 116558702772370)) (node (lf 12416622745) (lf 1071978764487688286) (lf 12416622745) (lf 12416622745)) (lf 8657838173) (lf 3293533)) (node (node (lf 14832607389) (lf 1071934784022577166) (lf 14832607389) (lf 14832607389)) (lf 141300197728433) (lf 1024101) (lf 125355869110316)) (node (node (lf 125906229469349) (lf 882793494874718240) (lf 125906229469349) (lf 125906229469349)) (lf 5436465223) (lf 974951) (lf 8486511175887282241582))) (node (node (node (lf 13490266247) (lf 107759119401011) (lf 13490266247) (lf 13490266247)) (node (lf 3288719405) (lf 891816087292264508) (lf 3288719405) (lf 3288719405)) (lf 12839492372788973043740) (lf 3211553)) (node (node (lf 1253527) (lf 76972793921548) (lf 1253527) (lf 1253527)) (lf 9224227824150620029082) (lf 6913040483) (lf 3424627)) (node (node (lf 105014166282383) (lf 8781442897289941483546) (lf 105014166282383) (lf 105014166282383)) (lf 1728707) (lf 1144045712428351662) (lf 123158187999296)) (node (node (lf 15503515783) (lf 1153009474127855648) (lf 15503515783) (lf 15503515783)) (lf 1071978770998018190) (lf 17114816747) (lf 806222408020246540))) (node (node (node (lf 11544002701) (lf 140754065293392) (lf 11544002701) (lf 11544002701)) (node (lf 1482931) (lf 1071964470836330564) (lf 1482931) (lf 1482931)) (lf 9298167940976811344028) (lf 3309885)) (node (node (lf 981886983952629915) (lf 8191075022739054264334) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996946589) (lf 134155788370084) (lf 15302418532)) (node (node (lf 1318945) (lf 84669375315994) (lf 1318945) (lf 1318945)) (lf 12027664488512300269574) (lf 1007733) (lf 138553766936676)) (node (node (lf 12550774947) (lf 8191237164420267802660) (lf 12550774947) (lf 12550774947)) (lf 134705007206597) (lf 1153060609606975676) (lf 78073312182286)))) (node (node (node (node (lf 155655) (lf 98417297391652) (lf 155655) (lf 155655)) (node (lf 12684992677) (lf 8781496952580097933360) (lf 12684992677) (lf 12684992677)) (lf 6510272537) (lf 8658034753)) (node (node (lf 1728659) (lf 720652911562194956) (lf 1728659) (lf 1728659)) (node (lf 1466519) (lf 1071977664975962192) (lf 1466519) (lf 1466519)) (lf 9371954918370892693662) (lf 3244363)) (node (node (lf 14832345243) (lf 8191237152325639897102) (lf 14832345243) (lf 14832345243)) (lf 12819226783) (lf 1007723) (lf 105563719991326)) (node (node (lf 1368227) (lf 8117360113933724549152) (lf 1368227) (lf 1368227)) (lf 1925325) (lf 16980582645) (lf 7896071240443822080028))) (node (node (node (lf 4764852231) (lf 1071955129416925232) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155279) (lf 8191345257408394657840) (lf 105015240155279) (lf 105015240155279)) (lf 14967070931) (lf 3293453)) (node (node (lf 10268893331) (lf 846753702739410956) (lf 10268893331) (lf 10268893331)) (lf 12416524441) (lf 70925010313249) (lf 3244383)) (node (node (lf 18144022454287) (lf 720660609754202138) (lf 18144022454287) (lf 18144022454287)) (lf 141300197695649) (lf 1957999) (lf 105564793733166)) (node (node (lf 1026919682362613922) (lf 8781541979780278698016) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6375989319) (lf 2023639) (lf 8265006138411358617658))) (node (node (node (lf 13423149190) (lf 135802974240838) (lf 13423149190) (lf 13423149190)) (node (lf 4362477609) (lf 1071960072789819452) (lf 4362477609) (lf 4362477609)) (lf 121510733455517) (lf 3309861)) (node (node (lf 1515673) (lf 990868890815528972) (lf 1515673) (lf 1515673)) (lf 33539064504365) (lf 15369789603) (lf 3187075)) (node (node (lf 122606218076311) (lf 8781496940485470027802) (lf 122606218076311) (lf 122606218076311)) (lf 1459212463387459588) (lf 909393) (lf 139650862661696)) (node (node (lf 57727649128485) (lf 792723699739787300) (lf 57727649128485) (lf 57727649128485)) (lf 14295916691) (lf 2072701) (lf 1112497969007476748))) (node (node (node (lf 112161730035853) (lf 135805658841192) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 999906876395864132) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 3408193)) (node (node (lf 18143888236557) (lf 6493992582353198022670) (lf 18143888236557) (lf 18143888236557)) (lf 9298023808194401697964) (lf 134155788124324) (lf 1008923970718318603)) (node (node (lf 10625756950164884652056) (lf 8781641055673546145818) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 127008023060679) (lf 2007267) (lf 7084252369413516525592)) (node (node (lf 128655344124076) (lf 8191246171619522560036) (lf 128655344124076) (lf 128655344124076)) (lf 1098999269653364932) (lf 2089087) (lf 806234503587856410)))) (node (node (node (node (lf 548883) (lf 891809487940640816) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 882802290967740464) (lf 97318390243469) (lf 97318390243469)) (lf 8120868889) (lf 141304224751809)) (node (node (lf 12147990675) (lf 6493992581253686394892) (lf 12147990675) (lf 12147990675)) (node (lf 1368215) (lf 1153043558988234832) (lf 1368215) (lf 1368215)) (lf 53332690051153) (lf 3244369)) (node (node (lf 10805813389) (lf 990869989521752078) (lf 10805813389) (lf 10805813389)) (lf 35738222010401) (lf 1925347) (lf 138549069316126)) (node (node (lf 88255274378863047984037892) (lf 846764696245076000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1794243) (lf 16980549861) (lf 8264916051025648255006))) (node (node (node (lf 1630343) (lf 103366106153020) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 8781650074967428808752) (lf 16040452263) (lf 16040452263)) (lf 16846119067) (lf 3244303)) (node (node (lf 10671546515) (lf 8781532961585907662860) (lf 10671546515) (lf 10671546515)) (lf 11585104751533025091634) (lf 141302345490653) (lf 3309923)) (node (node (lf 52229017165839) (lf 738675006653104154) (lf 52229017165839) (lf 52229017165839)) (lf 9445602264933595480224) (lf 69826438324327) (lf 117659824472116)) (node (node (lf 11342766243) (lf 1071944679627030560) (lf 11342766243) (lf 11342766243)) (lf 6375989263) (lf 1153058410315284664) (lf 1035953272043389028))) (node (node (node (lf 122891) (lf 122057803939920) (lf 122891) (lf 122891)) (node (lf 864788446912544936) (lf 1071960072790016060) (lf 864788446912544936) (lf 864788446912544936)) (lf 123709890928797) (lf 3375413)) (node (node (lf 85231410240267290920763402) (lf 1071933684510949388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 95509714830349899516968988) (lf 7852597349) (lf 3383707)) (node (node (lf 122606218043535) (lf 8191237158922709663770) (lf 122606218043535) (lf 122606218043535)) (lf 125907840344261) (lf 7449944113) (lf 17047289982)) (node (node (lf 11879653543) (lf 7231970443788607258660) (lf 11879653543) (lf 11879653543)) (lf 8043744303020015894674) (lf 8389566525) (lf 999897532962947084))) (node (node (node (lf 9961593105863866925062) (lf 6051171644292049518604) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 990900775847329862) (lf 103916265447589) (lf 103916265447589)) (lf 105785658228184424664121374) (lf 3195205)) (node (node (lf 51129237069837) (lf 738668411193950222) (lf 51129237069837) (lf 51129237069837)) (lf 1564735) (lf 131407143526599) (lf 86871887822876)) (node (node (lf 88521357631641) (lf 1153006175592972314) (lf 88521357631641) (lf 88521357631641)) (lf 8486430125394151096454) (lf 2023651) (lf 8265096191712208519192)) (node (node (lf 26941055082509) (lf 999889283538616356) (lf 26941055082509) (lf 26941055082509)) (lf 5839052823) (lf 141304358887647) (lf 98416626106394)))) (node (node (node (node (lf 1335443) (lf 96762392371248) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 891809490222497840) (lf 1433647) (lf 1433647)) (lf 6376104027) (lf 1157564759124213952)) (node (node (lf 14295474329) (lf 7231916387398939181068) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 8781650099156684619868) (lf 8120639541) (lf 8120639541)) (lf 8657838175) (lf 3178845)) (node (node (lf 121506840682637) (lf 1152999578523009038) (lf 121506840682637) (lf 121506840682637)) (lf 106115691323553) (lf 876589) (lf 105564659515436)) (node (node (lf 99517413499043) (lf 7305793446681575456800) (lf 99517413499043) (lf 99517413499043)) (lf 13758931085) (lf 16443547829) (lf 8265105209906579554348))) (node (node (node (lf 13355901063) (lf 135802303348796) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 8117450201319434911804) (lf 131403384938639) (lf 131403384938639)) (lf 68725718556701) (lf 3195163)) (node (node (lf 14429642887) (lf 891789699013197836) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 140752589668572) (lf 3309933)) (node (node (lf 105014166282395) (lf 7231916395095520575514) (lf 105014166282395) (lf 105014166282395)) (lf 581699) (lf 1144045712696983758) (lf 13423296570)) (node (node (lf 11745419427) (lf 8781641058972081029152) (lf 11745419427) (lf 11745419427)) (lf 13893165199) (lf 8523833403) (lf 9150593983432754987092))) (node (node (node (lf 1206988890263601156) (lf 16576741456) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105564995961000) (lf 8781541999571487998020) (lf 105564995961000) (lf 105564995961000)) (lf 139103053717661) (lf 3424567)) (node (node (lf 102815008776339) (lf 6493974567954688507918) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 6778560549) (lf 10603749406)) (node (node (lf 8191210140627843104918) (lf 891797395594592282) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1026937276696404162) (lf 1056849) (lf 136354475212896)) (node (node (lf 12416589993) (lf 846766896878944292) (lf 12416589993) (lf 12416589993)) (lf 7852499029) (lf 141304224719069) (lf 1071933685114978316))) (node (node (node (lf 113260302033030) (lf 8781289767206029213708) (lf 113260302033030) (lf 113260302033030)) (node (lf 16443220149) (lf 1153030364848586822) (lf 16443220149) (lf 16443220149)) (lf 140202833862871) (lf 3342661)) (node (node (lf 51131384602653) (lf 792711605111881742) (lf 51131384602653) (lf 51131384602653)) (lf 8523341871) (lf 1108012517094375590) (lf 117658213859356)) (node (node (lf 8265006124671624773784) (lf 738678305187987488) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 13490503876) (lf 2056403) (lf 9150593950447406153752)) (node (node (lf 3288702989) (lf 990882084955062308) (lf 3288702989) (lf 3288702989)) (lf 1108007568553951382) (lf 9445881521099734106334) (lf 98417028759584))))) (node (node (node (node (node (lf 155653) (lf 891811143516471332) (lf 155653) (lf 155653)) (node (lf 11879686309) (lf 1153011673151111204) (lf 11879686309) (lf 11879686309)) (lf 8120885333) (lf 8658083905)) (node (node (lf 5570256915) (lf 8191048000041778364428) (lf 5570256915) (lf 5570256915)) (node (lf 1515671) (lf 1153030364848783430) (lf 1515671) (lf 1515671)) (lf 8265145767599913156766) (lf 3342663)) (node (node (lf 121506840682651) (lf 846754802251038734) (lf 121506840682651) (lf 121506840682651)) (lf 12819325103) (lf 1925227) (lf 94568603549726)) (node (node (lf 11208532131) (lf 7231916398394055458848) (lf 11208532131) (lf 11208532131)) (lf 1695949) (lf 9224480056518695862450) (lf 8412490002516081475612))) (node (node (node (lf 1105927) (lf 999897535378866224) (lf 1105927) (lf 1105927)) (node (lf 11879702671) (lf 96764003221552) (lf 11879702671) (lf 11879702671)) (lf 14832853203) (lf 3195149)) (node (node (lf 116560313385106) (lf 792710507210866700) (lf 116560313385106) (lf 116560313385106)) (node (lf 16711622837) (lf 1153043558988316766) (lf 16711622837) (lf 16711622837)) (lf 6510321697) (lf 3342685)) (node (node (lf 121508719730829) (lf 1152999578523205646) (lf 121508719730829) (lf 121508719730829)) (lf 141300197728417) (lf 827437) (lf 136350985551916)) (node (node (lf 125906229502117) (lf 8781532972581023940640) (lf 125906229502117) (lf 125906229502117)) (lf 6376005711) (lf 2040055) (lf 8264979113515059462196))) (node (node (node (lf 13490266265) (lf 107760126328900) (lf 13490266265) (lf 13490266265)) (node (lf 3288719401) (lf 990895278289190972) (lf 3288719401) (lf 3288719401)) (lf 12839492374438441811996) (lf 3277089)) (node (node (lf 10805780631) (lf 1071933684510752780) (lf 10805780631) (lf 10805780631)) (lf 1548349) (lf 106993846205060452603936802) (lf 3252619)) (node (node (lf 122606352326799) (lf 7231970438291049119770) (lf 122606352326799) (lf 122606352326799)) (lf 1859779) (lf 9372022478413690945710) (lf 125357211287616)) (node (node (lf 8486285992611741450374) (lf 6936768495413189017636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 184724396580942) (lf 17114816731) (lf 806229005090111500))) (node (node (node (lf 13691486349) (lf 135804585050206) (lf 13691486349) (lf 13691486349)) (node (lf 1532083) (lf 1153029265336959044) (lf 1532083) (lf 1532083)) (lf 9298167940976811278492) (lf 3326269)) (node (node (lf 981886983818403986) (lf 720654012684435470) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 125909249589412) (lf 1008892084880957468)) (node (node (lf 18144022470681) (lf 1071941381092147226) (lf 18144022470681) (lf 18144022470681)) (lf 12027736546106338197510) (lf 111830139851395718072385586) (lf 139654620758136)) (node (node (lf 12550791331) (lf 882795693897973796) (lf 12550791331) (lf 12550791331)) (lf 14832804037) (lf 1153060609606779068) (lf 135799216144398)))) (node (node (node (node (lf 286727) (lf 135800692736036) (lf 286727) (lf 286727)) (node (lf 11611185293) (lf 7305793455477668479024) (lf 11611185293) (lf 11611185293)) (lf 8120885273) (lf 141304359002305)) (node (node (lf 10403111059) (lf 8117288045344570212364) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 1153042459476590672) (lf 1564839) (lf 1564839)) (lf 9371950412022486253726) (lf 3342667)) (node (node (lf 103914386186381) (lf 882783599270068238) (lf 103914386186381) (lf 103914386186381)) (lf 17114325151) (lf 16040943843) (lf 117658348077086)) (node (node (lf 15235080355) (lf 792721502327144480) (lf 15235080355) (lf 15235080355)) (lf 1695939) (lf 16712114405) (lf 9150449837458353291292))) (node (node (node (lf 1171591) (lf 1112519961656279088) (lf 1171591) (lf 1171591)) (node (lf 131404458762415) (lf 990888682024828976) (lf 131404458762415) (lf 131404458762415)) (lf 16846151899) (lf 3326221)) (node (node (lf 10671562903) (lf 8781496932788888633356) (lf 10671562903) (lf 10671562903)) (lf 16711622825) (lf 8657838161) (lf 3277151)) (node (node (lf 52229017165851) (lf 6493992588950267789338) (lf 52229017165851) (lf 52229017165851)) (lf 141300197630113) (lf 7449960551) (lf 105565196386356)) (node (node (lf 1026919682631049378) (lf 990879885126402080) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7449731143) (lf 8658034793) (lf 9298167921729048674362))) (node (node (node (lf 109962438312070) (lf 120958292295760) (lf 109962438312070) (lf 109962438312070)) (node (lf 11215908654132681343016) (lf 1153024867290447932) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 139103053766813) (lf 3457321)) (node (node (lf 12416458905) (lf 8781641047976964751372) (lf 12416458905) (lf 12416458905)) (lf 68723570860085) (lf 15504007331) (lf 3219847)) (node (node (lf 105014032031887) (lf 7305793443383040573466) (lf 105014032031887) (lf 105014032031887)) (lf 1459221259480481796) (lf 909361) (lf 15034024032)) (node (node (lf 57728185999397) (lf 8191147092427720228900) (lf 57728185999397) (lf 57728185999397)) (lf 14698602707) (lf 8658067549) (lf 98415686582284))) (node (node (node (lf 1171471) (lf 140754065293416) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 8781650085962545086532) (lf 64325524299813) (lf 64325524299813)) (lf 53332690001951) (lf 3440961)) (node (node (lf 33537319477275) (lf 6936714440123032567822) (lf 33537319477275) (lf 33537319477275)) (lf 9298023808194401697948) (lf 1892455) (lf 1135032463510175844)) (node (node (lf 87046201075363972919820312) (lf 999883786651680794) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 127008023044231) (lf 2007251) (lf 7895981166252251250712)) (node (node (lf 128655344107682) (lf 891802893152731172) (lf 128655344107682) (lf 128655344107682)) (lf 1761367) (lf 115457138711704186634747998) (lf 806241100657721370)))) (node (node (node (node (lf 548899) (lf 891811144321777712) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 8781532981377116962864) (lf 103915728511117) (lf 103915728511117)) (lf 8120967193) (lf 141304224555201)) (node (node (lf 14295474323) (lf 738667310071709708) (lf 14295474323) (lf 14295474323)) (node (lf 2023575) (lf 130849266532432) (lf 2023575) (lf 2023575)) (lf 70925010329693) (lf 3342673)) (node (node (lf 12684894365) (lf 999877188910710798) (lf 12684894365) (lf 12684894365)) (lf 35738221944865) (lf 2056427) (lf 139648580960286)) (node (node (lf 88255274414894044026257412) (lf 8117414157129253093408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1925339) (lf 16980549845) (lf 8412490003615593103390))) (node (node (node (lf 10134610055) (lf 103362079621180) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 1071953475720249392) (lf 12819226767) (lf 12819226767)) (lf 9224371956933029675162) (lf 3260687)) (node (node (lf 14429642899) (lf 9445615748240659480588) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 123710025212065) (lf 3424615)) (node (node (lf 52228882915343) (lf 8117306067439661121562) (lf 52228882915343) (lf 52228882915343)) (lf 9445602264933327044768) (lf 61030076833839) (lf 123157382692916)) (node (node (lf 11745435815) (lf 1153009474127659040) (lf 11745435815) (lf 11745435815)) (lf 7449731087) (lf 136905708437688) (lf 1117018065336205412))) (node (node (node (lf 221195) (lf 122053777408080) (lf 221195) (lf 221195)) (node (lf 864788446912544936) (lf 1153024867290644540) (lf 864788446912544936) (lf 864788446912544936)) (lf 139103322218701) (lf 3391797)) (node (node (lf 85232590831888008332066826) (lf 1152998479011577868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115557187765) (lf 7047258181) (lf 3408255)) (node (node (lf 122608365592719) (lf 882790196339834906) (lf 122608365592719) (lf 122608365592719)) (lf 125908377215173) (lf 1056873) (lf 123159664394326)) (node (node (lf 101716705222821) (lf 7305757420083579682852) (lf 101716705222821) (lf 101716705222821)) (lf 1744981) (lf 8389369917) (lf 76972793683980))) (node (node (node (lf 9961593105864873598986) (lf 6493893502061884063756) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685090997) (lf 999907975236288582) (lf 12685090997) (lf 12685090997)) (lf 105785658228184424395685918) (lf 3227973)) (node (node (lf 51131384569883) (lf 8781388847497343172622) (lf 51131384569883) (lf 51131384569883)) (lf 4362592315) (lf 131407143297191) (lf 98966515908636)) (node (node (lf 123705863954585) (lf 6493992592248802672672) (lf 123705863954585) (lf 123705863954585)) (lf 8486466154191170060422) (lf 2023635) (lf 9150539907251877609496)) (node (node (lf 3288703013) (lf 90166933454884) (lf 3288703013) (lf 3288703013)) (lf 122609976631495) (lf 141304358887615) (lf 135800021450778)))) (node (node (node (node (lf 106663500726406) (lf 98418102501424) (lf 106663500726406) (lf 106663500726406)) (node (lf 61026184060943) (lf 8781541988576371720240) (lf 61026184060943) (lf 61026184060943)) (lf 6241869851) (lf 1157564758855778496)) (node (node (lf 14295670937) (lf 7305703363693911605260) (lf 14295670937) (lf 14295670937)) (node (lf 8120639529) (lf 9445732885811436437596) (lf 8120639529) (lf 8120639529)) (lf 6510338081) (lf 3195229)) (node (node (lf 121508719763613) (lf 990869990327156750) (lf 121508719763613) (lf 121508719763613)) (lf 141300197744817) (lf 8389484645) (lf 13423181868)) (node (node (lf 125905692565667) (lf 882793493264105504) (lf 125905692565667) (lf 125905692565667)) (lf 14832738445) (lf 16443416757) (lf 8412724198492798189612))) (node (node (node (lf 13356032135) (lf 891820490371940420) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 882808888037507132) (lf 131404458745999) (lf 131404458745999)) (lf 12839492374438441861204) (lf 3277083)) (node (node (lf 7895918115861830975622) (lf 8781541968785162420236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 138001394393243) (lf 123709958095008) (lf 3285391)) (node (node (lf 122606352326811) (lf 7305703371390492999706) (lf 122606352326811) (lf 122606352326811)) (lf 811075) (lf 1144045712696983726) (lf 123157785346106)) (node (node (lf 15503515811) (lf 999887085186564128) (lf 15503515811) (lf 15503515811)) (lf 16040845519) (lf 17114833147) (lf 8486511197877514797142))) (node (node (node (lf 1206988891270258698) (lf 130849266335795) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 105564995944616) (lf 990899676335702084) (lf 105564995944616) (lf 105564995944616)) (lf 139103053652125) (lf 3359035)) (node (node (lf 120409073901723) (lf 7231844330904412749838) (lf 120409073901723) (lf 120409073901723)) (lf 103916399599773) (lf 125909316706469) (lf 13087522846)) (node (node (lf 8191210140627843104910) (lf 8781541976481743814682) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1026937276964839618) (lf 1056817) (lf 138553498501216)) (node (node (lf 828759099802173604) (lf 7305793448880598712356) (lf 828759099802173604) (lf 828759099802173604)) (lf 121510330785989) (lf 141304224719037) (lf 806241099852414990))) (node (node (node (lf 113261375774854) (lf 6051225687487578062860) (lf 113261375774854) (lf 113261375774854)) (node (lf 9002857885867424759972) (lf 990900776652734534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025162911) (lf 3162439)) (node (node (lf 51131384569869) (lf 792711606722494478) (lf 51131384569869) (lf 51131384569869)) (lf 8523341855) (lf 1108016365720617126) (lf 123155772080156)) (node (node (lf 1008911880453079196) (lf 8117306070738196004896) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 745551) (lf 2056371) (lf 6346391615862070296604)) (node (node (lf 33538124849165) (lf 8781641061171104284708) (lf 33538124849165) (lf 33538124849165)) (lf 1108003719927611542) (lf 9445881521099733975230) (lf 135800424103968))))) (node (node (node (node (node (lf 548869) (lf 98417297195044) (lf 548869) (lf 548869)) (node (lf 12685025453) (lf 846773492338098224) (lf 12685025453) (lf 12685025453)) (lf 5839167513) (lf 70926889590849)) (node (node (lf 1237139) (lf 693631315408535564) (lf 1237139) (lf 1237139)) (node (lf 1564851) (lf 999920069864292432) (lf 1564851) (lf 1564851)) (lf 9371954918371161194654) (lf 3162443)) (node (node (lf 10537361549) (lf 882783597659455502) (lf 10537361549) (lf 10537361549)) (lf 12819325087) (lf 909419) (lf 98966650126366)) (node (node (lf 1351843) (lf 7305703374689027883040) (lf 1351843) (lf 1351843)) (lf 1679555) (lf 8121131061) (lf 9150359765465805717532))) (node (node (node (lf 1543626759) (lf 98418102698032) (lf 1543626759) (lf 1543626759)) (node (lf 16040468655) (lf 1071953475720052784) (lf 16040468655) (lf 16040468655)) (lf 16846135515) (lf 3244301)) (node (node (lf 116560313417874) (lf 8781442889593360089100) (lf 116560313417874) (lf 116560313417874)) (lf 12953526441) (lf 70925010313297) (lf 3162463)) (node (node (lf 8117414157133615939724) (lf 7231844337501482516506) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288670369) (lf 1024045) (lf 138550008840236)) (node (node (lf 810742502202319010) (lf 891800692518862880) (lf 810742502202319010) (lf 810742502202319010)) (lf 7449747535) (lf 2089207) (lf 8265006135112823734324))) (node (node (node (lf 11275534470) (lf 1071964475467087940) (lf 11275534470) (lf 11275534470)) (node (lf 4362477615) (lf 999902477678149692) (lf 4362477615) (lf 4362477615)) (lf 139103322218715) (lf 3326241)) (node (node (lf 1319065) (lf 1152998479011381260) (lf 1319065) (lf 1319065)) (lf 35738222026805) (lf 15504023779) (lf 3449251)) (node (node (lf 122608365609119) (lf 846761397710192666) (lf 122608365609119) (lf 122608365609119)) (lf 1613893) (lf 909417) (lf 136352327729216)) (node (node (lf 1384489) (lf 7231916400593078714404) (lf 1384489) (lf 1384489)) (lf 14430150867) (lf 17114816699) (lf 806241099718197260))) (node (node (node (lf 13691617421) (lf 130849266532403) (lf 13691617421) (lf 13691617421)) (node (lf 1466531) (lf 8191345268403510935620) (lf 1466531) (lf 1466531)) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 981886983952621714) (lf 8781370833098833657870) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905906333) (lf 1099004218327990436) (lf 117661167542358)) (node (node (lf 35736342749213) (lf 1153006175592775706) (lf 35736342749213) (lf 35736342749213)) (lf 12027736550504384708614) (lf 2023669) (lf 139654889193596)) (node (node (lf 102266259734690) (lf 8781532974780047196196) (lf 102266259734690) (lf 102266259734690)) (lf 16443482325) (lf 1139548161054572732) (lf 135799216341006)))) (node (node (node (node (lf 548871) (lf 846775148047990832) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 882802289357127728) (lf 12684992653) (lf 12684992653)) (lf 8120967253) (lf 141304358969537)) (node (node (lf 10537345171) (lf 720652913172807692) (lf 10537345171) (lf 10537345171)) (node (lf 1564823) (lf 122052770775120) (lf 1564823) (lf 1564823)) (lf 1843297) (lf 3178833)) (node (node (lf 121506572230797) (lf 891790796914212878) (lf 121506572230797) (lf 121506572230797)) (lf 1581121) (lf 16846282987) (lf 123155906297886)) (node (node (lf 1859747) (lf 8781442900588476366880) (lf 1859747) (lf 1859747)) (lf 1794255) (lf 16712114389) (lf 9298023790048298139676))) (node (node (node (lf 1237127) (lf 1153019922709741616) (lf 1237127) (lf 1237127)) (node (lf 131403519221903) (lf 8781641067768174051376) (lf 131403519221903) (lf 131403519221903)) (lf 14967070875) (lf 3162383)) (node (node (lf 10268893319) (lf 882782498147827724) (lf 10268893319) (lf 10268893319)) (lf 16711622809) (lf 6510223393) (lf 3318163)) (node (node (lf 18144022421519) (lf 6936714446720102334490) (lf 18144022421519) (lf 18144022421519)) (lf 7121298999747529801888) (lf 8523735147) (lf 13423247412)) (node (node (lf 1026919682631073957) (lf 999887084515360800) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5302181903) (lf 113643749955258445950943288) (lf 9298167925027583557696))) (node (node (node (lf 13423149208) (lf 135804450734160) (lf 13423149208) (lf 13423149208)) (node (lf 97318524526761) (lf 990895279094595644) (lf 97318524526761) (lf 97318524526761)) (lf 123709890928845) (lf 3440943)) (node (node (lf 1269787) (lf 999876090070286348) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 8634112179769926238370) (lf 3416479)) (node (node (lf 122606218076303) (lf 882790194729222170) (lf 122606218076303) (lf 122606218076303)) (lf 11953940565910645915652) (lf 8657952873) (lf 15302459492)) (node (node (lf 10920940896786848227364) (lf 792723701350400036) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 14430134419) (lf 70926889361469) (lf 135799081926668))) (node (node (node (lf 9961448981879698046982) (lf 1153052358504087662) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 1071964470836527172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 105785658228184424664186958) (lf 3547567)) (node (node (lf 51129505521691) (lf 7231862345302922264590) (lf 51129505521691) (lf 51129505521691)) (lf 9298023808194401632412) (lf 61029942616135) (lf 98966247473176)) (node (node (lf 10625756967207516225564) (lf 8781650062872800903194) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 8486466157489772093634) (lf 2007219) (lf 1117002668952191000)) (node (node (lf 128655344124066) (lf 8781541981979301953572) (lf 128655344124066) (lf 128655344124066)) (lf 5839151175) (lf 115457138711704186634747966) (lf 846775146571595802)))) (node (node (node (node (lf 1204359) (lf 891809491229130800) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 891809488611885104) (lf 103915460010125) (lf 103915460010125)) (lf 1549291054145634328) (lf 1157564759124410592)) (node (node (lf 14295670931) (lf 738667311682322444) (lf 14295670931) (lf 14295670931)) (node (lf 9076653869361316282518) (lf 140746079141968) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332690051105) (lf 3178841)) (node (node (lf 14832378013) (lf 78072305549326) (lf 14832378013) (lf 14832378013)) (lf 70922862567457) (lf 876645) (lf 95668786282536)) (node (node (lf 99517145063587) (lf 846764697855688736) (lf 99517145063587) (lf 99517145063587)) (lf 1053962173398220994) (lf 16980549813) (lf 1008916278297755678))) (node (node (node (lf 11208351879) (lf 135802303152188) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 1153018270220877872) (lf 16040583343) (lf 16040583343)) (lf 1810525) (lf 3326223)) (node (node (lf 10671546503) (lf 891789697402585100) (lf 10671546503) (lf 10671546503)) (lf 105016045559963) (lf 141302345490593) (lf 3195245)) (node (node (lf 88521357615255) (lf 738675008263716890) (lf 88521357615255) (lf 88521357615255)) (lf 9445602263833815416992) (lf 69826438324271) (lf 136351522422836)) (node (node (lf 11342766215) (lf 8191345248612301635616) (lf 11342766215) (lf 11342766215)) (lf 14966972615) (lf 140754200477880) (lf 8265105231896812109908))) (node (node (node (lf 1155085) (lf 135804584968272) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 891820483728162884) (lf 97318457409704) (lf 97318457409704)) (lf 139103322218653) (lf 3424565)) (node (node (lf 85232590957989897477251082) (lf 693632413309550606) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 103916399665325) (lf 7047258149) (lf 3441023)) (node (node (lf 7010483411371519295630) (lf 8781532969282489057306) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 954875284611965122) (lf 860241) (lf 125359358771296)) (node (node (lf 11879653541) (lf 846766895268331556) (lf 11879653541) (lf 11879653541)) (lf 6241820755) (lf 141304224768221) (lf 76973800751116))) (node (node (node (lf 81605370723245044522893318) (lf 639588118269378572) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622757) (lf 108858631127110) (lf 12416622757) (lf 12416622757)) (lf 105785658223678075989245982) (lf 3260741)) (node (node (lf 33537319477261) (lf 7231916388498450808846) (lf 33537319477261) (lf 33537319477261)) (lf 4228341807) (lf 1108016365720846534) (lf 102265050841116)) (node (node (lf 864779649745649816) (lf 6936714450018637217824) (lf 864779649745649816) (lf 864779649745649816)) (lf 8486466157489704943750) (lf 2023603) (lf 8265105198911463276568)) (node (node (lf 33538393350157) (lf 1071946878650286116) (lf 33538393350157) (lf 33538393350157)) (lf 122609976533143) (lf 141304358756543) (lf 990890334647713818)))) (node (node (node (node (lf 2483134469) (lf 96765009854512) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567662002214) (lf 9445624775231123537968) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6376087579) (lf 1157563659344150720)) (node (node (lf 14295670941) (lf 792710505600253964) (lf 14295670941) (lf 14295670941)) (node (lf 12953526453) (lf 1071977664976060508) (lf 12953526453) (lf 12953526453)) (lf 53332689952801) (lf 3244381)) (node (node (lf 12684861581) (lf 999877189581914126) (lf 12684861581) (lf 12684861581)) (lf 141300197744801) (lf 7181475885) (lf 117659287601196)) (node (node (lf 125906229436579) (lf 8117450185926272122912) (lf 125906229436579) (lf 125906229436579)) (lf 120960037978252) (lf 991351) (lf 8265105211006091182126))) (node (node (node (lf 11342651527) (lf 107764152664132) (lf 11342651527) (lf 11342651527)) (node (lf 8781505959783715618958) (lf 8781532987974186729532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12839366271999406669852) (lf 3326235)) (node (node (lf 1253401) (lf 990868890010124300) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 140752589668512) (lf 3482023)) (node (node (lf 88521357582479) (lf 792718202181648410) (lf 88521357582479) (lf 88521357582479)) (lf 1614019) (lf 1076488969238724782) (lf 13423345728)) (node (node (lf 11745419399) (lf 8781650066171335786528) (lf 11745419399) (lf 11745419399)) (lf 14966972559) (lf 16980599019) (lf 9150593984532266614870))) (node (node (node (lf 9887652997285959254020) (lf 130853897093200) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 434227) (lf 999906875724660804) (lf 434227) (lf 434227)) (lf 9298167940976811344076) (lf 3440955)) (node (node (lf 837756402579759250) (lf 720654011073822734) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557073053) (lf 134705543946405) (lf 13087801408)) (node (node (lf 8191210140627843072142) (lf 990876586591518746) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1630279) (lf 663601) (lf 139653010145376)) (node (node (lf 11745468579) (lf 882795692287361060) (lf 11745468579) (lf 11745468579)) (lf 14832804051) (lf 141304224522429) (lf 78070694699022))) (node (node (node (lf 113261375897743) (lf 6493947545257412608012) (lf 113261375897743) (lf 113261375897743)) (node (lf 93696104730989123072213014) (lf 999907975907491910) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202833862815) (lf 3211591)) (node (node (lf 10805813403) (lf 8781442890692871716878) (lf 10805813403) (lf 10805813403)) (lf 12953575611) (lf 7047274597) (lf 136349911810076)) (node (node (lf 1008911880453079192) (lf 738678306798600224) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 876623) (lf 1859795) (lf 8412426952121298173980)) (node (node (lf 4094009381) (lf 999889284209819684) (lf 4094009381) (lf 4094009381)) (lf 1108007568553853078) (lf 2105473) (lf 98417028956192))))))
set_option maxRecDepth 524288 in
private def p21837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd62278c5ab09e10fe62d583f8880316ac20043fb8b560fea1ffc5ab07fd0d7619f835c806f0f0401b4aa9867e2aa235ec03907762b0a356c6bd0d592f9e00d81e301c92f961028ae097c70a5c0648be184ee02825efc20503510d761cc83e309be0d725eec3b9072d2ed62138bb497b7076c0e9813b026e0a5a5ecc4cb003909460638bab03b6074c580825102ed2f5e1f8838306c61a24366867e97ab0e141c7846097a708a414b4bd1840a08940c381e715c20e4428a82c300fd2f3e1e08b1084a32c0418d8251052e00d403c4bcd81d22f225e5c1171793031c0c04bc1818e2f025e3c32717852f162778a4a8c43008410084db0c412f0e0178bc2845b0c6c116825a978700c414b4bc18146005c0234bbf830e2ef2581c33f1605164e2df85930bc52ef6288822703d108ee2ea8440806f00dc11d807c977715645474bb9854202825dbc149052d2ed62128584976700843104b6596ca0eac1d68a9096ab186c5aa861c8c771b3431d4bb1841a2ca25d7cbaf01ea03ec4944baf935a03b44af4b5d8a262d72572c1710d3b2b9434e46258d9a1892557c265155d1a8635086bd0ced2eb62088442846b08d414b4bab805a011a161c265060e0b0a5d4c23915592e9e2558440974b099416143fd8b560ff25d1c58516da0d141cb4ba181e62c744a34b9f841a2e760c381ec8d6b1b1c35a4b9b8a2207aa5ccc277034d2e5e1e38584972b07640658046961b144458646c18d8215925c9c5f316652e460838089014d2e3e00c81a896cf08e42888b668f1710343c54b8d804213543104b8b894a10fa5c4c4b102dd2e1e21f8b350d212e160a78b1c97070cfc1cc8b2e96f70e645bd4b8187b210fa5bdc33f16f6117a5bfc3e516fb0cfc1ae4b7b87c60f745b74ae98b562ba25bcc18703552dde0c7801c8c7318e4365864096eb00b403e4b7384722cca5b8c02d0095191e333864696df0e5c5b6c50f0a1a16125b5c14516152da618a816e96cf07bc00c80808f0708643c14b6596c629e41d88a7496c70e9c1d28a8096c3048459c45bd88462cac2de848896bf02fc0514b5d831e07ba585c4b716152d6e2fc848896b315ac2bc85e696af17cc2a04b558b16179a5a9c4b515b70e6456d4b51868a16125a7c511169b08345704b4b830e079a5a4c107011202825a3c187034d2d160808b3f00c905b605f816c968712542204b4181960a5a59fc38901c12cf626b8192965b061c5964b3b885e039a316c6670c592ce6106806a8c8b1af43224b378a2207bc58781ea966b1b3434e4b338a221502598c0f509421102597c511072d2cb610681a69657108c2f984b309112ca611c8b278a222b82592c0fb08812c8e04485e8964300b403d4b1f8a2207ba58ec089085e038208dc39d0236019258dc5ab0b4e123258cc389070a2c5e2d585a709052c561c58231031607a2589c18700392c46117807c81c70ae4071463d8d7a18f2587c18704312c360c381ee961717cc24445d98bb217742c24b0980660de41b94b07863e0cac14b4b05870e2a761348267003926de25084af136d194611c807c895b1abc328449b893612b424c84a1153912b624d8a8d09222a4a24dc49b095a128c5434b0387320f941ab4b01827e050c14b46bb8d5e1aea245c39b00d5121e245838f090d171e05a83fa8613169c18485c695ff0a1414181608d1b1a341c14afd867200841e2834b15f719cc3484af980422bde02d8af5878a2bce31686670d291ade36686b68cab195413846d3850a0a0c0ab46d18da61b42578c41f026a0352577c6c900b519ce366867295db2ae43114aeb86722b9e0108ae700b12ba605c83c707f92b9e1a586c98c5a199c33d46bf8d021b14319465d8d4e1b2c34746578d8e195a326c6d30cb916ce2d285b284e3097c13845bd8b7a178a0aec64d0d7e1b220acc159051e0572572c6cd0c852b8e4b488cb01d626e2335c5a50b220a942d946558cd617f636786548b8f171c2fe42b384ca169c2e3858484fb098c13e426184c20aca570c18703d12b7e0c281c48bd310a407045e58bd215a42f24add8b5602c41e383fa8b1b16942c685b6855b169415647718b2a179a275c5a50ee113962d481bd099a13e219bc4e50ad613aa199c33705060cca156c2ad0b1e16d256dc11707ca118256cc13d0ef7022407047798b321382194c11300c90c76194831d052d1ae635c86758d8a19d23bbc39d0242019234cc6730d9a1a621b9c34106e51dd61cd80668af715a42bd83ea8ee7084c03344fd837213f22dbc2ad0b69101620287750ef2100c3bd42af855e16da3b8c2af0b6910162048777080a1dca204c409081e1dc2558c07b00fa012c02480b906160aac558462180b6189c310867506992b5e3148ad58d7a1a82569c33909b60d32568c33909b6008c1a64acf818e0282566c02306720d340ca8acb8cf2192e357864a856f0adc09d80de959300ac10e8072958f10bc1cb4ab7803e2adc02dc05100b501ce0298072958b008c0e584d903252b0e112807c95830aac0ee42a985520cd233ec6cb0cf92afe0eb804a957b00ac0394abb8c4618be365862e95731b2c31c4ab78326189c324c6c50c912ad6047801c95670ef42a14ab18b5206e414b4aaf8612171c1614aad87820202555c19900392aa61cd8358954f06e427c44f181620fea18cc299058e0c62261c4c309e1) (q (ReplayFast.packedGroup 6 0x189402e4c2f8c46017a27cc4c709f130b603d8035052d192607486490c4e017a615c41b087d301620d8c04985318b402c4c278696309633e8670984713641a64c21860a2e9260fc471010b1ab43414015802a22a4042877516c53076109806298370de401980488cbf17bc2f9865e890717cc2414c19955e1a9a60bc5c90585305614b8c13816602dc00e4ac5958a2922608c671181f18bc038463d8c7a18d40384c0d802e0122605c20917792b1e1de8ac69813086c0394c078b32138a602c491087d300e1ab804918032b741b84bef8146166c0d28b73854609f25b2c69b087d2d6e5e180469063083403147758412018a361c39b00c9148e1048774810b005408988a8802b2d945228015074202143618a4b0a4624040a28a470756290401c8b1116c5148e3618a4b01920dfc1be83af07662904523813d128e03cc02e852316c51b0e1d883b5148e05144804085802a0e845b28a45010a292c06486c316b60ecc02e8831148d1b0e00a83a116ca29143618b5b96422402361c08514960dfc1be83af076629045238b5b140e20c4291465f872a14ea291c62915aa18ac35d80c90cbe14a422183d51492134426a8523147102162a683b5140e1b0c480401596ca29145b980c9010a0054419883700ba03cc4a3813b026e2d8c06386cf008e2f0c1938835844e096a042cb73002a04a45b28a450c46021448081450272291c4a3841b10692e861e08b20802b2d945228bef002a031c02e80e917422d6c5038bff097605e25ffc32d02ed2ff600b849580322f0c13b81ab06aa029200acb7316ca291441988370c522b5400a83810a322ff407480f31742251c523877b01120e4c218843301be0afc06380a301420f542ce843d0b0a123c24a818f02f6293400e832b17852ff628c8381088212445238a49077a14142aa8559149a281c5fdc5f3044e15020bfc32d02fd00563148ad50c561aec3118b65148a2fbc0288bfd14822fec32d8339147200542948bff07aa110c21e80e9174212445234bff89a2148e1bc835a802b01443118b65148a2ff45208bfb0cb60ce451c8007002a18ac3258bef0a4600cc1bc8a490ab2281c02581c703ae064c4eb4bfd80a22d9452286230676196c5fdc419083a251c5f9c0ff0ef52fbe0648b7396e6292a41acb65148a03cc02b805115722fac06b85070562292c11c8b1f07822cdc00c8b10890f151424384ed07da0d9a418c0e91741197e2e68bf3096e293206ec185003902160948b65148a015c41988370c56188c314864b0c5e2ae456a80c7010a01d4038821b004a00ac5208511166e0d041dc82b101ba251c07984d3883a035a06ec0ff0112037416080a3014200741cb859d031e0e7c17bc3e10b0902160638a45106620dc04280e901e6251c09e813b026e1b3c0238bc3044e0c9c36c84bb03010216094862f018e2ae40648051106620dc5f783810a0a1424285822717ca275c00f8085128e04ec09b80ff01121b3c05186d907aa29342e68442810b089c418883501ae035415880110016021458f807700320bdc0238261038e197c0c98a4909a6159236cc32d04b5198633086d8819307ec0648a0697f30e042204bf781fe2c2a26fc4dd09be16125fac42f0bdd2fce2e585cd149a0cb45f8c5f30c3517d62fa80c5818a1b3a5f7c12917d6251c4198837027a04ec09b8a470d9e106c32d8339067628e45208bed80660de40254beb957210745f580d484ff09fc36b4beb8026196a5f4c4ef04dd2f260638bc783ae011a5dfc77b128d2e3618d8bc696ff031c0234b6b87322dfa5b2cb6b022e2d8c5e4832d16c92dce2a38a4896d712e45b2ca4d0aaa29225b1ca0716b7156452440c983e208045df89d681830304064829696570ee41b8407f845e0f0403f4081877600e40404b0b8112028a578c425084e13742c24aeb80562b9e1f88362843b08742e34abd826a1054558c00b00e11b3e0e981db052d1b3601583628d970eec01c807a8d8f135c52446c580660d0458946c3874201fc03d822f0072292c1d68a408b7b0ef42de46c1805a2ac2359c05115cd1abe19c8b8c8c43014457545f1867218822f7c3bd161516be1e08b6a8b470ef45ad441580aa2bc2204c4150811130e2d184c286970ce41a5434f86720d3a1a4c33906910d3619c834c8b3f167c2d745a18b4217c22f6c5a10bd90da62d085ee86cf0cec1b440d980aa0362069c05501a5035e02a80d686c30cec1b0436586760d9a137c33b06c9035602a80d480eb014c03a425f84be09ba037c05300dd01de029807680e3014c038436386760d8a18cc2f506310166028805880bb014402e405f80a2017a337c66f16c91a9e1e08b728cdf0e8c5b14667877a2caa330c66f0cc11596363856484ff1b1c13f46658cce199231fc6670c7d18de33386368d0f1b34343468b8d9e1b02262c6af0989198e35786628d031b14340465b8d96196a344c6cb0d4d15963618564898b1acc26243838d160e0a343c6890705196e343838284ff196c13f46598cb209fa2e3c3af00a62af21e7c3cf0b8d0abe2d282ae8b6f16942db44fd8b5213f21bbc34106ed0dbe1a0836e8bf7169c2fd43d386860f4a2dac5a50b6916c62d285b086af0cfc1ab44fb8b5213ea27bc5a909ed2a9e2d48aa689f316a427c437586820dd21b8c34106e1133e1a284ce86b70cfc1ad4359867e) (ReplayFast.packedGroup 6 0x1a0406a800b06c50e8603d83a100f908d6627805e833f275c5f4823514920224520819f14720324480802d115200544c98c2b01d203e452285e9029e052452383ff07e21b9c5894c2b988622a211ac9d7115200544c9894701d608d25f4c9d7033e0dea5e9c02d178d08d60cf8a3918d622a2118c23104692f46203816a96bf08e42a68a4a8d6701ec03e80cb01860e861858bd28583125c615419f867e0324480802d187a067c5228947002a22a41d0800514820b044c980f916be1acc02e4b5f8192240445481fb17a2281a359c41d002a264c45480f901922404016862315722fa406a43a1867e0324480802d187a22a40cf8a45002a264c07c80590c522b543228623157212944198837128e107421f83d516be291c1d08389085a10ac35943a1833e29144548015132603e402c8623157218a43228ad5094a251c20e843f07aa2d7c52384410b9a2934093867d14820b0452480c9120200b41d0816b17d304a403d43a187aa290405f840701463144041808b010e292c06a83fd0be604a424642c1949222a419d80c9120201441d083bf0782291c525841b07e2314433f85070d0d067e19f80c9120200b4454801513260b0407480eb128e02241f28b6b003a067c05342c194820b041cc835d067e0324480802d106620dc5b584dd176a0e5c5f4808b16250b0652480c9120222a400a8993071e0efc1e08a4714960fc4628867f0c4a18ec02c80050d8e251c1608c7b821631e604480e498db17c451c43d381160fd41e94be9906620dc28a84de96bf22a400a899301f210dc4a3812716bd2efe0cf801c96bf00544c98497025a1b1c0b5808316bd2ede62285848d8f04b420f80d48d67137c5be4639875a2fa224ac14d176d0326454801513261b1c52280f9106620dc0648a41068231b42528033092a00040028021003e28e44eb8049017e2efc5238639128e0224160842f003a039c0a88c788c73107409580d50c7205aa24ac0c9148200cc3638a45002a264c25288a901f231b41a080590c52191424a8089003a1acc63d812902d602fc0244c7b948a00544c984a501f231b463d84bd148e04cc3cb4c7b906620dc1db842f06e20dcc07383f7037a0afc14b46b38196012224ac62915aa19143118ab90d8e291400a8993094a22a407c8947024e107409580d5087e05ac04183d516bd0326454801513261b1c52280f9106620dc1d7802b092a1acc51c8c7b000a007c4eb8c7d128e03241c484330862137c1ac40c9915200544c986c7148a03e43598a3918f6007c4eb83af0056001463e89470582022407381291492032403842c181120cfc4198837057e0b040c3801d1786032c0ec827716f202941f084de98fb1074095863d01a931ee45486c718f62922359c33b0d652f160658bc2892b0cec454801513261b1c52280f9092a1acc51c4495948a00544c980f900560ebc5248c7b003e275c24a80c98c6218cc312868100ba09bc0648bc4892b0cfc01583af002a264c419883700e2319c094812b148e251c217808901ce0afc0c3801d0086010424a4c7b80560ebc00a8993148a03e46398059128e188c317867d00e2319c1b1826f0252291c1f684ef085e292c1de848d090a31d62f984c098e304cc0b54bbf82661274633816b158f191431a46c7977e29041a08ac7002a264c4548833106e31d40108c71001a009463580e901d6251c21480890ef6039400e830718f2275c10086c700b618ac313864b0cea06541a7826b07aa029a63cc049030a032c63c4b0b82162c2a638cc6b01d231c263cc0c3052d31de01e829698cf0ecc6334c75958e2c0c51c4c67826601c25dfcac71152319c5818a39149200ac5df4c7380560ebc09580eb157701c455d805898cf22a46398c6714712f7e0c38bde98cf00544c983af005603a46334c7396062b1e56388a898cf00846334ac7802a264c5638a41068231b4075894701120de451c85f113ae31cc0128b1298e72b1c5208c6d01d20de451c8c7194922efe01084d50d5e0d340648671149618bc1da8bbe98db0de451c8c6b9492310e01084d51873313c02c4ac7949200ac1d78ac71472008426a86af069a03243388a4b0cfa2fa2563cc6d00560ebc00a8993067e0e646358623177e18cc340836304de13bc52580c90a2201740758947158e30e25dfc0151326310c038812902562efa636cc6d1491319e02c86230c5e319c0384c6d80560ebc00a899318da188c317867d0b8e01c4137821b026613b42778a47149631be1de85110a7d31b6074802b075e00544c9805d0192042c525894709de04ac13786bf00e131ae01583af002a264c317867d00e209bc095813309de251c5238a4b18d314445634c678256042c4a34c6587e23142631c22103d11ace1ec86b298c30ecc09a8074832f022405081970039317e050859d014531762e082c298b705141df8b2098b30f0401b8b011641315e0168c5587821942629c18b003931461d684ef06c1308e01081f31845313e364834c98472bbc6114c4d8142028c2ce827c89cf063c2734c4b84de086c276853e98931a0434f45538aa6292a623c6870d51311621982c101c9310e2118429148e251c61dc3b31875310600d81a8987f09bc35f85c6987b02245894c3b826a01c261cc3f1148d30de1de853e82e700b40b98143027e30d636780469867031c60d4c318c62))) (q (ReplayFast.packedGroup 6 0x225c1e280210d22189402c805b01d207ec10189cf13b60c840be4ca5871232944f2839b13ea225c1e280510d221a3c3128b3517e624dc20e80f300b2017422080070a42196a652c389194a2fcc49b4ca5994a1a441e289f4994b107402a833907122cd43438507140617bc50285cd19470f6421e4ca189420f641e28afb0695327e0108058993b012402580ad0d9d326664b8c99045e326e2a58a029933152c6498a02992f157c4e74c9581120ae40724c9387822dd20ddc01d153a06ec14b4c9185f60da2647c0190359323619f8399072d0ab62c682ad06b5162e30e861b0b1616da5d9c33917652f962888be4974b0bfc5d24c8780720eec03e4c118b720da2607c3490672147432d4b4388362d0a5e7c423077a0e5a5dbc3bd165d2dbe00f8b658402016a5afc00100b101fe112851107822f3c03f8397003204e45af4ab38be62aca5afcc17163d2b665b2877a95a714941a64ac58966120a523c12100d50fa64a383c485ef0fa417b4a45885e041c3bd4a4195e620da51cc0f900b1120e1de8482940f03fc56c49d78d220f124c9cc0f0d1d251e31b8694920304ac038483789520f122c9c6810d25093e20e86868193317c2c24015819220dc2c9824f002a264c1ce8a4501de251c04480e9190d20de064824f01d20192265c3410996131c00e837506e60edc1e746c186822dba2c9ca410d82164a419c62f16c51b9e217815e8d83032412780e9002a264c016806500c60e1c1c4839d148a03bc4a380890d81164e480802b075e164c4eb8bb70dce28e40118c1115a51b9e12780c901d21b0a2c9c0c9049e03a441842c1834a02a2127c0c9106620dc2c982c100ca018c1c28b2116ea31b41278b5f140d093e59e824f015a2eaa160c0c9002a264c0908107148a251c6468a470dce0b0451c46e78dce32342c980c907362b12373cc8d148e29041d580c9020e251c00a8993025a04845228497083a0fc43734c8d906e20cc2c98c3d077e2c840a98b3d140e2d7c5ba4acb9596064a644c01d012606b2641c3d90f061a841a5442d841210b2640c3a11717054c03d442d844a019c03e838b003207a20cfc42d033d164e06480151326164c1ce839b148a28e46448631166a32045c58c890c6219cc0648593073628e41ce8a4507120e1c41988371906251c044877b01ca0c1c0a58c8d01962f0c14b83d9003a322c0c289d6991b20cc41b80a301420f5464589d704ee2f0c06e82969917008c26d834e971732243188b350192164c1cd8a39073a291400a8993020e2e2a644c0c90b2624045db8c83128e041c0448b631482321e1c38033003a0e245f3806296c700ac5b14c838192164c1ce8a45083a24045db839b14720054641899296c70ebc03842c187b20b040028b62976f00544c9812b128e03240838015132604a4099877b085e291a2c9c0c91202164c51c8bb7128e32160838064976f2edc522841d002a264c0958c8387b21e0c5f7c69b0d3e2ae433a80d5000a0d2a5dbc7770191164e48080c9106620dc19f8593148e320c08380890eee291420d8bef148200cc1bc801d15520d5c265859907c22eda641c0151326164c5238901093a04cc4a38159083e2fbc520837916e612f43cb4bef802a264c5c8c49d02660ecc01583f108e21ac4525c63718cd29260448b9117de122a2c9c0c91202164c4a381070d85164e00a899302560cfc02980c9106620dc2c98a4100660de41db8b7306e60dc45548357148a131c1fa859907aa10742528585087e10b434d83970a0a143c5f583b51495164e00a8993025600ac1d780710c6218cc31a8b350d02191452480c9002a264c31c836314960ef42c98a45083a12945e8843e8b270cfc1f28b6b084604842308467072e12cc2c94c6d96420c2c5ba4c3d877e05545904c0388e20fb41b84b6f87722dba360cbe700390b06160834a8b7f0eec01983730d820dc2160c6a10581165623284610b2a16fc2c24b65860e0392562c02d06f20eec60148a987da17cc24645538c6e1a920cfc515072d053620183628293082403340c9802a264c41988371152032448085530776067c07480eb01f2251c522808916e617a451c8149029a2cf461e8a068397032c051419f819224042a983bb068222a40cf801f005a2d9450381f300b218ac32581cb147231b4044801d03062b12640ca4707b20b02636c1cb147222a46368a45033e007c00a899300b218a456a8b8b928e10743c1c3d91715072e06489010aa60eec1a0802d03960324480855307760de44548c6d033e00545b28a0703e60644093878298db154c454819f003e2dcc51c80590c4e19d45694c3d9152067c6118a4896e70de458145539152067c0c880151326154c07480eb01f2251c52280890d6631b259ec02d07421b3c61e46b387ca2dac05180a70b362dca328c3f108e1072e044801d03062924454819f003e2d9450380590c56192c0f981cb1679154e3598b65140e29242a980c9120200b432846b3819224041e08a4b077e291c52088a9033e007c02c86230cfa1aca63fc07918d705240a686cf189f0a5c61ec0cb175530ae05c83fe96cb03244808ac3805a2b0a34cc34b0d32105a5b1c41d0d8e125c55c8b648d673194524419f906e20cc064890113ae067c1dd86b316c52f4e1d8865a8d6700b43598bd297d303ac20f812d0dcf11c435486ab0c76) (q (ReplayFast.packedGroup 6 0xc7e2ef846285df045c231407f822e01fa0f1cab90c5e0ecc55e40b7804230e205ac0b5003901fe05b807f064a06020efc4f306ed05162d485a70a8902de2148145016e077c1778c1683bf02dc2118429028a2bfc1ca81ed0036061c1778c4c829f080c10089c4816f108c2148145029e02dc2ed831f08c5053e1c9830703c6304c0b040b78852108c1c9814f02c20a5405b80b306a2077c00e431f863e163c30f431f8852108c1c48393064a0c7c196806502c202dc0598b0f00390bbe214842307260c942ef82f105de118c131859d060e058414a80b70166101a253c4db112d10961858307163d053e148830b06a105160a2846307ce053a209cafb069110260fd840580422bbc1a542d7872a0e3c2d485a70a750696078805c829f05ec16b8405028a10a42138325174a0c7c1958395071e185c29f85a7046610240a781ed034a133c5da826904c602820d2c17b080a0cac18f86170b4e104c0d28425052e021c050444991fa21d435788f6884b09a4050441382f60c94196811b0431102620286170b4e10942118393079e0fec14580bb080f2ddc5da4405872a0e3c307853a85af05ec19581450852109c1928ba50b520d442da82d686a32c7c5ae826717690b5e29c8616828b05ec1ca838f0892176c309860d0a7605140bec40502fa0b5c20584070f750b5e3dc84110f7d05f62098409081a1eda0a7c3930036006405e81ba828b16a4212842307f60a2c5da84f307f101fe213842907120e4c1c7823900fe051460b811b166d05160bd8ba516cd001e0a789e5073227ec4fa800712fe12a416b8b1113fe0e2c1c2855b06a1001e4fa814513b6045400386250d22129c0be83c4894f053c4f2839913f612844fa4145828a053c4f2839913f6158449b841d05ae0e6c44b89f50712080c2ea805d0c522b5422084a7092628144ff85ef193505160a789e5073227ec2b08937083a0b5c1cd889700a227d41c48129028a1b9408a89db0406175402e86230c5218bc55c8beb15aa035428384410016280c253849300e228144ff85af11e51b964fa81450ac224dc3728006828b0ea41d288f3028a27fa003c2d7000e053c4f2839b112e2034405805d03f6273c063831b03011b96094814f13ca0e644fd841d05ae27d4311862f157203540058071193223ca2b0c2d7000e053c4f2839b112e01441cc89fb13ea0e2407f8cbd0ef6017409e85610c4618a44ff8ad50836124c22086e50a32196a16bc14f13ca0e6c44b839913f603cc57e8936800f001c4fa838b070a0b5c1a8ca050a96157c5018bfb139d0b5e16b814f13ca0e642ff84c085af001c4fa84b70b79001e247814f13ca0e6c44b839913f627d44ff83a508360b5c003844115ea275a16bc14f13ca0e6425e839b112e27ec1c480e901fa03cc4ed893717e6022465e81750142039405182d706a21c72588c14f13ca0e644fd841b13ea0e6c44b83a5000e110452089d78a4e0172003c0510d361a94316805900ba001c28d865a829f053c4fa4485825212122b0c139027a23cc1d989fe8a3f2ac406a443b95ae10fa0a7c14f074e280c1d289ff075223cc1c583850ab628142f98541045e325a0bec3a313da0ea44798039074e280c1d289ff07120e142d78b11140a15844e7414f829e27fc0be80e908761a443128b35193e225c1ce811f020e27ec4ed89370942175420e84408877053c4ff817d19720f144fd8117095e25fa0a7c43b13f60e740a78897022e11744bf851f093e275a21dccb90942106c348868f170219cc59a8ca308760d2c0018c0e97032cd45c04b8588360e94343417d829e27ec65c8691166a05f44bf8b85126e10740778782970b053c4fd817d12fe32e4347862f170a23cc65d8c8c82fb32e4347862f094205f4094814511e601c465dc0011941053e4fa814f0b7b156c502414f873a225c4fa83890b7a0ea41d283a711e627fc50185af0966199c4bf814f126e03ac25786fc8b7b0e644f2839d112e00844fa8cbb0bbe276c101805b0c4a157c2a58691139e280c1e285bd093227fa2dec39d112e0e644f280210bbe276c101805b0c4618bc2ed845507160e142de85f30252150410d822f00ea23ca65dc9f50a96280c2ad8a050abe273c1cc89e5073a225c1c58385044e32ec2a085f313fd32fe31386250cea1a441a583c507aa123c231426f805609ba65ec1f1040632944ed4cbb874a147c348846989320f12231c463071211a228fc02100a20ce43128673193e016c1a6834b01d207c4101851f07aa276c3438419083e119c6528936997312841e24ca78c4a18bc6538058996f02dc0568048996b03a40504cb3804228e2658c049009606d45604caf93ca27b42dfc3790b7d32b635084428ccb19943524cab87560fc45f44ca986961a8421f4327826e31145e18c348637031c18d8321064e31345e18087186932360388c6702522c744ff4c45819609d40504afd811203a41c480e515fa25fc07b82b913b52bf607483890ef60224072830707160e14406880b018e04f409c80a1014627fc47983d5076631145e1827513b603f44fd8c8d13ca27d424c8afc988b03a41c48089018e028c62f80e5070e311400e4ca7800201c2622c08901d2203440582b9188a063c4ed858501fa0f7c4fd4ca587160e2415c80e5003607b20bec38b07120e1465289fb191a0e7425a89e513ea) (ReplayFast.packedGroup 6 0x359656886750d261eea6b1c10901c935861f88d429abb061c6ae4d5f8186021c05e40db80fa0e341c883bf003a07bc03c80b301b535761058c969ab704b46a74d5787762dd42af8d569ab3155c4c64d578472354a6aacafb15a1354e2ab8d518a9628d2620c5570ab628da5ccc49f136d2e562a588a695bf157c118c5571149054e0168b95092902063628087030e0d0469b89d702a608c404049d783b22e6227cc01b034d055610589d682a700b40aa8153052e08c40e88adf09f231026a7c0ed16d1353611e80809a670eec6994d4b8a9a315c430443f883a10fa371c4db0dc535262f986a69a8f0e745b0443f81de10fa092c1250029351635d85289a8704b420f84709a83083c652c10d194a01aa69fc08902120282330c42f0cc134f6181832e89f3131c27c84e10b36312a06dc30701b6056a69dc1070cad34e607d849717021a745b44d17873a345a63dc42918f534de0168a9c9717098c13381ac806b00d45c54d35883a03cc2204d338b5216ac01c83769a63266407e89ba9a5f0f1c1f546c980be1b241a54d2d8456050c03c4d2b818e2eaa694c5a906ed349e016837b009534961d2841f0cb5348e20e841b12c132061df802d1901348620f80d7825a035a68fc26904ca039268ec0b3015a028268dc1d9008d34662148c9499a302240848279014d30860f68c2103d1330e1d28ca093af09e44eb4be3827603745f14c7d8b3609f2616cb0118590c762d580b9052d095618e82548d63030c5d545e980461ac2165c0ff0bd109c61658270899715cc2654bf581de31f25f4c3ab17d12fae02a8bea95db03cc5764a4b875e292a575c3a3106d292652487648cbf0ef432f45f781de330a262c4b70bed0cf61d78aea834b080c0d2414f83f6053a03fc4b900fd0a6e19e84c484bf0a6c12f426f875e09ba5bcc20b16f1077e1dc81de86a312e41a8413d827a2fd2523c39d148d1d9e1ce8cd08ecb0e6c5be43cf8b560f3a3a5c7650e96181c3b34d178852202a68acafb0699344e056815e9a231a44687c4af0dc9343620d84708cbb19742394d0b81120adc19080ff192a0ae410383950cae07b417481eb026e006413a81ba9a13166c2704d07844e0962682c22717f5340e1d48ca090cf031c5fb485d90ce2172553c4c7154d340625a846090cf155c4334cff82162c8a67ec37906b133ee214811108cd0ade08182b6818b33ec02480c5009533ee018802f01821b3c0274cf9840e0ad411181e69593080402f4a55893a0fc41d584708d7f00ac1d786bf15912936526855714a933de1d48cb899eb008465045178a2e196a679c0910039111e223839699e30e9424983c48cdb0e943364cef883611025a8c1fb0d5d0d0e1a18b5086fb0df41e245b18b1e16c25f2ccd90b8d2f4e19d841b0756196a503c42f140d2b9e34987b8959719f4326435786f20d5a358cacb069919b624f83c48cd304cc1d9849708361ac2330c08901cd16ee1d488368a870f1c1fc436988362f4a17cc1f300bd098617c85bb04c219841b4453d8a860e4429e46578112037a06ec341007a0372326c3ab15cd158e1138be484e319a4326866d0cae09c42b182608b0f1624138425f8b0e097a232c11d08c930d60eb81a8985305040a38c3495db10746148aed00b911962ef84648b232bcc02e42a58b220a925a2cb4501a90a9615285b499db0a942c8827c97bb0ebc5ee4b4586fa01c203dc13902022d140328017070a01ea675c395192933a62c784ea99cf070411f45f78bee051c24446bf8d7e18e2672c28f07f51ac6358847099c71214347465188361942670c0f900b909ce13981d9034d33460928cd099bf07c459440e3885204440714cdd84f206ba66dc29704620ad40f34c958212325266cc21b169d335e2c28b6d068a2f3a66ac125073a083c0354cd3842e019a668c21700d5333e288854499270afc0f3422f845e324a666c0bf02e1332e1c581ec9993127c663c3f10ea910b6104842c825f0c1c14b4027804e04bc03845e981122fcc21885e918be0fac0514cc5803213941b944f7898e13da358c6b10c6e01c2661c41d0256035a0e9c02d03b6074c58080789983046410a8062821f0e74087806480df04ac0b786430c8218ec317807500de0df400580d4997b023409b80e09977083c64cc11900c5325e13c81a6991b082c5704c77822a0c941784c4b83a206140d34c39810e030c0524c2981e6035260bcad700b9303e0eb825c98070f0401c84f306e52fee15c81ea890b0ebc2424bdd805618bc33e8c4b00e510b603383850859292e575802b14961a125dac41d01de03525c0c0fb092e106c11d46cd88361a24317849718ce04cc0128c02890b19f4317802b0d9a01c41f6848496f3061c15c81ec96ef07ec02d4b6786962d76350843c9623110461486a4961f1a7c57fc675069117b65768058887710ec02e45b98b7217b201dc03b18ed2bf61cd835695eb03c40f14abd803602924ebc187035927165bc821891df2bd402c480b86822f723dfc0eb193d1eee1d187b9895e0f123dbc39916f91c761d786cc8dcb0ea41e2461383fa017a307c1230151183630688ef09aa23ca306c4db09ae24322d7c39d024a01aa234c3a508d102be192861e815702bc055801c8b3b2abc2a045619786007229cc20f0029101e010805a80ff031c03f4393846608dc14b4351823a)))) (q (q (ReplayFast.packedGroup 6 0x13440eb8b2917912afe0c3820518690ade2de82b704062afc5268cbd15a5335e5c68bc6997b155c00a4ad38406158c2a48a52957f16f41908ad28b7b0adc55f85bd176532d620d843c8b7b16f45f74abf8b7a080455f855513e916f62f885570b792fce13c8bf29833006c0534c0f840a095a5f9cd4b192d2f8e08b8bc0979b016c1d4802b0c462be4202867d02992ca61028b8e957f17c44fc4a0b885232f408b842917e602245f148f580662afa28bc5a50b4e187221cc03306f50c9e1088cdc856f0cb450582b7064e07c41008259087227d4113854713ed10e61008557044e326a193c32d0d8e008419c805b0752188c2ab85f11766101457c848f0a2e10e45e589fa856f282c19682b703e2080412c88f111e6089c2a888f4856f008450583470c1a0d3433d862d065a017c0748b290fc21f945e684b9122603f4079801511ae031c04482b7064e2ffa594c021068e18341a6867b0c5a017c2a58557065a248c1138259040e241407e8b291239282e1968a0a925b089c49640dd81ba0a5a5d3c54b124520d61968834965312e45e54b0d89a214a2569c1f1181d28be31986810679287e276826e8d9300841ec80fd0d91282e1028c0e925b081c12c451780a20ea428b43bb87b210120e8c1f11a0d053e2e68ba6810309e469f4035996a361401a8081029e08040168c5519ad053e01a8d85196a02040a785f11afe316c4e6414f83a207c40a7820112ea152c4e882390a2235c45fd80b701d624b20e8c5f10d5e273a040c34703a232d46c28035068e287c0f88203145e34cc1dd80390682061c594801d141605546ae8aa706ee02041e74a0b8a96282a517c035143e07c465a8d8500422c342578a2f078a1a443398ad2945f337c5174b0d996a361459481d8943f32d46c280350d5e2c340168a1e961b35fc5184a1f806a32d42a58bb309a21abc6c28d75095e2be42ad83a3143e0d040c38155003a022451a823918322c3250fcd85143a352450f4d75806a1abc6c2898c99b711441764cb5996a36144e585f1006932d66c280351aea208440e81f10406005413c818702aa312c4eb84d119b602dc0618087196935d66c280351ac31abc5124d1b9abe0fe42b683c71ad630e408a827c828700b468d8c5b068234cc69b814297ab12746b04467870a0e3c1df8bd51aea119a5e8c40317a1361662b80b38abe02ca6c1c0eb02d533be24b8cee9b0300b468d8c589aff0e9424c8af89aeb177c25f431f82460c7a636c08718d91b1e5f78bb28bdb03ac2f686c6990f0d140c4801c97df136c26a89f48d8f03ac3634b5d8a2a07a22f4c29f052d136626c85e8965b19cc568482d89a22eca03dc32b030100de13a80a8806b00dc01a882d18ae2cb403d8d75127d20b601a8b2d00aa00dc08d8bef0d9620b45d08b5d083a321c65d801501ea17542a689f707b235f66568ad097df00d4596811b006e04a462b8b5d083a32ec00a80f50baa0f645f78442905b00d44168b2d806e2cb444f4d7b81160faa6bcc4b50846168a643c3391396289c50b8ad119d619c25aeca8b0a9a2882519ccbb002928be1d383a3143920b60898830806f00d46438c5718b6046c2af8a2f1466124c20d854b105a0f6465d8037141627442ea8b5d15a135ce2c9864c9933085c64c4c878abe315c5ca4c2d8baa03d422041d1818e0742580c5df0c3d050e1a083bb190e1b2c0a18b01037607041e7837683a300b468d8d73008e0d041dd8d330d96074469b81431859346e0668d1a9aef350449f46b9869a1ae42944ae5892e2e0407d8ae49aeb15344b24d57857616126a5c01b014133ae28383ad0cb5199628383ad0d0d0b4e33282d299af152c4e84a338a9628ca517c54b145d333e2eb85db19ad2b9e568867515cd32c6096841f08e531e627a837698db02240ad4c3d85ca02a25f0c3490a3a10f25ccc0a7003606b2151c10718f100d601a82a31a962082151c0350abe0a8c2a5882c96f3179c30c4b2199d62de2151c3c10b4e16a411c8cce806b00d41518b1598ae2c1651383878a8e2892151c03518ae02ce2ac82a2806f00b4106818700ce2c541c2838718da2c845ba801d016600da151c54d152900de58280370546011a5b8c55911852cb662b854d11891ba602a86e89597032c5f046e9883e311c6a1469980022b2a24ac00515722ed201acd5715be00d420bc55f18ae07662a5898e82a7136c26a897e806f06d40ec8b04806b00b42af8d75017e152c01a81530eee032c0618b990dd200dc4e88a33143a28bc01183f107b21a6201bc3c1174200dc24a8c3c82a702fc3bb80c31732054c5198a1d145e0fc420b415387822e8401b8153187900d62af80348dd30d1c2c1856f0b022a74400882307d613a426d83d90dd100d61a3837b00690a8e1518b2c960b0a5c1068b04806b2dc401683bf16ea32c43bb80349aeb00b41a38d7386f601222cfc49f0b3e19b2046c08d0039167e1f8868f0d12350a0aec15d0b3d35c626d84d5139d1bb610b8d6c8d2f09a413180a4806b00b41a380350d2e15bc2be8581153a209c411880f09c2179c26a85d50dd935be0028bb4960b2c140334c3d98da056c5904697805a00d45828cd2882f0f6434c841700022b2c34b4153805a054c0838b0500c900d61df8c3d006a359a6b6c11f00c535ae0618087014535a606582750c1d359e0ec81d1052d) (q (ReplayFast.packedGroup 6 0x17b402c80130c461a24692852f08e501f6016808900fa0cfc1df4085967a1af40168d2d1a56094436781db02e6346a03cc931075a2cf4042822b00f215444604079967a0eb44988085045601e42a889ae80f32cf41d68931010a08ac2a88b3d075a24c40168229010a08ac277822f13e62584075822501b6139403c84bd150e12943ac4079967a00b411280790252036c0c1818b1586007c428885516d6119c268801503fa184c277862b0c46192c55c867d032606546288639038e07340e4826d07de0fcc00586b101aa0bcc1c084210cb20a6c345422b919e26f454789ff12da12bc00f80eb11dd02161d68229126208ac1d085511102222c09680848743223c4618887093e0fc40968d4b1a8622ac35486ab0c761a04326800b176a232c1f28d69074108ae4988229005a1af4117846b044a036c03c84e5025230ac11584710aa213bc02883ad067624a463283f1083e19fc34187a10d5a11dc29b868688e301441d6833b136224ac20f849907e211c435486ab0d0e1a04296422b8d7a11ac016822500f230ac094822f01b6139400d8ac30a6a13bc37484bd04551ba623386b301d2154400a8d9f0c46184c04289328c27007c309453588d60eb462984bd19920eb419d8963093a0fc411586e90a6a1e7a629c4670d6603a46ce866d0d221a3c312867d00b2000432643a1805a0f9409184671ad60e82233c3e508cd24c611487bd805a0cfc04483bf803a0e460168225031631fa115c49d045508a61c88d95115e1544458407d805a0224114807d00f20e346298c6a872300b4112807901b6062c6358ac3077e0e441d68d95193a0c1c0f581f1040e362c2a8893113c6007c3de49319b2a362c1d68931003e363a498c9791262366c4e94d8b875a297c2838d8a9b1f36844d14c9d805a08a403c86bd06f632726c5c33b133a253c24e8d8e8f7b297c6d089a084570fc43de42298d7a00b4114822b0d621b3c1bd8d8a8a5b14b41b04d9d802a36744b14da5915e16fc45b4da393be16fc4f44085883e02126d0c7b900b502161f88a55010a31426cfc67d18c9367624e8d4a9b3712bc6a54d95885a36526b6c2151ad9365611780b71b2a36664628d978aae234a6cac0b71b27152c2a388c29a970fc40968d43083e03b435486ab0c761a046a580d49b230efc5614d8f87e21ba26c6c8ab01da223a0a1c49d1955029622980a4827f04fc0a14d4982723522627c32d09720602358c6b1189d362e06180489b1311f41fd4d87840e07a26c2c3df0116028a1a5c27906952e2618b8b889417045c5054d758dce0392649c2e301492e661118c92956304ac5588bb486970d341a584d107aa2e6221cc1d7087135c61d183c49a97002c32642b7856e0cf2071c12901c5349e00a8af512c534466b580a704d20a5a680c423022e340266bc1150642060264dc12d11ad0c6e0638cd706352f360108bcc83df062c0f745cf8b9e1112640c089019303fc05040ad831e02b40644bfb8cea1a4c6874bef85b6029a3dcc6250d221ee25bac6251a2110e6063804f0872011a57dc0c316b520b657d86e48aeb15d41f5467b82662d8a2b0c20503ae2bcc55f8187034e275c2cd84e10ae60d142bc84c9184207a404482230ac1189e317867a816f02dc0e9802116ea20b41178bef002a189c6404bef905a08bc5ba83470d5e17c42a58bfb140520b65ba80b70042326c41680150c4f03dc02f86270cea0d342688abf17dd20b664d8b7500421abc2f8805b0c4a1a444168d0f11e532fe0258bc5009d326e5ba882d197e2dd605b820316ea00525fdc1d717f52dd61008203016e2dd4101854b0ac6155c529497d88061c72363c2050446095a05bc935016e25f43634c819362151c4d9497d92fa08bc05b86af0be2326a233c12308cd2cf664083bf050a0a0c59e497d92fa02dc416c82d157d337e084877a99bb12bc57c497d816e25f401086af0be2016c20288f313ea18941ea855b07521a445028af9106e123c18f89fa997f074c0a98bb293070c8c12e497d816e074c01085f100b623644be897b0ab6048c1d489830bbe32fa5fdc6bd1a4d2bce1318267034d21c666f8a028cf733fc0948b62816f19ec0eb8cdd016d19ee05b88710402310c075802109aa0d3433d862d1966155c5fd48718402074c438897a816f02dc49ac1d71ab902de10081d312fe02dc07589351a3224da4fec5bb15e632ca49ac20103e203ac07c8bfb126a0964113854b13f925f64bd88d91a0625f2607c225181d14c62e3853104dd34fe103825899bb07c462180e9068e0c9a2f4c2630bd132f61138b1e97f7080c00a89f11a3224ca599c5f30ef3089c599432784f20c9c64b801b03121de40534b798ac6155c2a589c096eb155c4ed48718be2074c2ab897e856f19f43114259992a0e545fd40b78a4a02da0e9c2b7005a337403c813f16ea0e4469681d3065a096c12c832d1a7e081c36785a50a2e12e42d3486f86f6013a0e9c2b719ba08bc65e887115a621bc0e98d2a90e3218c2a588708b4f159c2b885a716f1352608181769a7f099413381ee9a0f03f4078895e95a7152c5694cdf8a9627d266ec225056d32f62ad8cbd19ba158c3634cdd8ab615242aa8a94997b156c1018015064207c415b822504b11ae626d86b8986b0ecc32d4b29840e2ef2569c5470a922a5a2dec03306e90ade2de82b71766) (ReplayFast.packedGroup 6 0x144411f40398abe00e40ad82c7019e0c642a587e8819f0ea40678271025603ac68783138d22329c34742f596ea0172138c271019e2dd417a805d01d20bca138c0cf03e2080c10082710fd6200c08482f285eb2dbc3f58271042207c43f780f700b9033e2c0856f019e0bd4189839102e20eb419a8025005605b454e880509d21b8c41e4335875218bc0388129075a0e8419a86910ce61fac56885230fe10eb610982708743099413480e7071205221c8c68f06260bd40678335071b041c17943358b761fda189c2c905eb033c13287c505ea31ec1d487d109520fa43e883a900e20094000816d1a061f22067c3a9066a033c3e882cd86261a3c2dd40cf850e0a2c067815702560ea42be856f04ce099413182690dba1b6c3848707003a00940388631069635b42f382cd10710d2e59a83a900a612a4077841d0d0e146422042cd859a1c4a19ac2c9065f0c642a587d88633099c1328cbc862f0f9434b43138c5e2ae455842f58252099413487c30f8a04cc073842f0fa50bce143828b04ca09a406f86e71a3d0bb6419862285c304a433042c98412291a163c5570ffd0af6102827183ae2bca0adc0790071029625e874c8073056c1a08a9d0ff2056c052882504e2123c01280390fba319c317868f0dc9056e0528271097a160c1458401102a20943fc828704ca31ec3f6815b025a0fc438640a5814a20540b8c34100662a72052c2bd0746029441187f90fba20dc34a826504d205c2140c02d02d909fe14c82c70caa0c620b8c6370c7e2ac45b187ed02522cea052c271050e0a04131826909660cd44178171017e0294050417184fe09c424787f904ca31ec3f682e1101e0c5c07682c905da04843e381710c8618940d242ed8f1e0b343c442e185120a1c140857704ca098c0918cdb1a210b261448287050215dc131845708a2344213fc27f105e0a1c140833504c61cb4131856f050216cc305873684ff09c42b7858304c609fc41182c910220fac1ec8730859305b42b782810b060a2c131803307fa1ccc39780410dde16d4206873684ff09942598c7b104a1fe4143828b04c61fb40ad812d0e0d09c63fc827f04e212bc1438281066a0cbc3e387f905921d7417682df05c10bb637e80f901d6208c14d87ec85c3149c39042c98bbe0b8441180f90df909c63fc827f0f8e099413182c9101e0bcc1768823095203e439e87350dfa0bd414c83130eba0b9c390834b04e20c621a5c57d0ade17fc2f0431384c61cd414c82650e7a0c4c30483188627162432a42ed8ff20b24407826504c612bc18985cb02460bb2189c75d0bbe156c41742f3895e1d0a164c7f904fe1f1c132826301ee0bcc16487390e5a1d0c36f82cd0952127c3a48823104a1174226854b176e20aa164c7f9095e0994131873d058e1cd213fc7f90afa15bc143828105920cbc4078777104612a42f3827e85e7099413186f70dea0b1c37c42c98eee1fe42c0856f104612a408f86ed0d862004274881109b61d5a15ec02d02da00d4408429b8852347a13fc26504c609fc14d87ad058e1ea214dc26504c60b2416787a484ff099413187a70f560b343d7426d8c8205aa128c4d107aa0d6a117c089057a358a06dc0fb01b508ae2a389b08453154444742258ce60d2a0d4c4fd09ee13940d441db86462c020e6c41d01de053a06dc5d5088901e603c81d7181d01f6189827e80f308bc03c807d010b21ac2ab886080fb152c03c807d1b22215a03ec0791a66212c03c885b09de01e442d88090ae6159c2d485ab09c6135c1f887c080f33654016822f00f201f40b6884680fb01e411781cd010a01f42df842d1179021604281db039a01e411782290b7e27bc06d8b3d1501036e11785bf1356007c01684690d22189402c80eb12ba08941c880da84533654117822883b7073403c8d95045e076c114c6bd14b5076e2df8a78839b01e41178b3d04560734117807900fa2cf4042822b04a20d7c337822903b610b444841db8b3e08bc0ed425186be19bc46289b3152235b4361849d002a041c6a589648457021459e8079045e08ac12889bf1402007c3dd86910c4a2d92128c22b010a01e4117822904a2260449c849f19550946114822b045e01f41af8b3d0cde021403c825104b3155c4e0425187e2126400f822f17d20f14348862500b601640fe80f9129625ac2338ac28457021459e8079045e26cc548822902862592114c7bd00f9076e2168888839b10b446841738c4a1a44336407d80f2365411789e7010a05cc1178d95134a2cf45368a63003e3654117866d0d22189402d805903e207f40758a3f00fa255a0b9c42d116501e603c802d153a0e34561416d867e2a7203cc42d00f101f6112825880f3021403c8b3d0d7a01f453f855114e901f604280790d7a365403e88bb0aa2369203ec08500f21af403e816d02e615444d441c981e2184a0b9c6bd1b2a05cc2a8895a82e7127c0b9801f0aa232ba0b6c08500f20724016807d167a1af46ca822f134e25646d180eb025a007c24e822501b613940b684bd14e607343118ac8839b107c1d8868917d611cc29985370f4505b635e802d044a036c0c18ac3134e127400f80eb16d6119c268801503fa017c096862b0c4618a43258ab90c8a064c0ca8d21038e0b1c0b68baa839301f404286bd1b2a266c4ee894d003e127452b8173883e04b407580510762))) (q (ReplayFast.packedGroup 6 0x15fc61747a38c462dba197c32f0a461f32197c523065d1e8618c87d88f3f20742ab88268f23332c0a442bd857a201a3c7c4971a190096012816c8f13098c1348ace8f0709c4174434f80422bbc1a7431382560c4a3bacae30eea221c07c892a8eeb2b8c07780f3111d0cce30a83328eb312644db47518eb21d444cf80ed12a11d6651d894501de26423a8c0fb01ea249a39cc4cd01fa03d443f45e9870a0e2424441bf860206fc2f44737807a0ee463c473580f21c5c43c4733910e22ac07a88ca8e6303c407e89688e5f08145a5472d8b7a0dc41dc84e48e331c646c688868e331c644a480f712551c6607880eb132d140638c87b50a021eca38cc4ff0ea1037e6ba80de8e2f02dc48646bd8baa1af2386c54b153d1c2610185d508411bde2ea87908b3f167c50a854b141d167e2af854d14c506de5df8c7c836706dc0d944cd8b3e0052205c40b0e3906860278c0d17720682136c12b03c609b2025c4cd00951bbe099849708360d0a374c62516dd1b9e00f8af68dc7340c00086028dc3146467746df883a2eb469a46dd8946173469a46db8b9a2d0a2cfc55714110d2e1d9859e80270ea40958bf500e2004c1a586308d9b0ea433886750c5e19f43498b630e3a11b41e246bd802a155c51e80b711551ae61138b9a836706cc00e40e798560f3c1fc83cd01cd056e106815a8b87170c2fd46b78b923082359c4db09ae29a2358c33d184a2b42310c6211345100659a86b708011aae1ec8b0f08891a5e01186b88cdf162c12d462189aa135c4bc436d879e00741b680bb07fd0b361d482cc8a5f047c29745938c4218942c9866e8d172d8c4a38d708cdf1a446b84661803e080457b46598a220eb232ac5d50879193651b8557145118fe07581e30c461efa31ccb6d0759182e2428609872a2f722c9c5930c4508f611e8aac821f06d4087460584c60a8414b449b88d6126a025c03306f2306c0258add154e16f2301c66d128e319a300c379006601322f6c4db000514361cc850c8b7f157c6a9423f820e292208cc119047d10ae0448ad887a710ac1e94281850216fa2f3c1471af117860178d5e8a6b144429a45b380721fea243c3bd090d16561ca85948877129421d4495825612941ec841d0f0632a424a869a8b3f1b34334862316bd05d621483e519fe2b6c0ba8bf68b2719f44be4591804231ca2c4c1130ee9160e01585f3077a150429d821b09da30fa27ec3a909f9003e1d980530c5e196c0078c668343013c6068c4d034202822bfc33b19d515f607983b502562fac3118a39000200145fa42bf8b2233da0a8c151057e19822bbccfd06b60e146004575820e018a26fc08b09bd159e0898c1c8a6f15fc2714535840e3412299c5cd0baa2932296c20b1739129e063811502ed11a607e861288c31074248845d826a0d0a1d0c6030c0a18043d8410f86160c72004c4d5094d000e00189f4800f10a408584608007000c44b8009000e27b2001c45d0a5a11a44ff810f13f633c434886250006279419f880d14722ddc1d0897f139e342c49b400788ba11a44ff810f13f633c400189e5000e14be107848a88bb11a44ff810f13f633c43488b350006279420d849913b61754220843d01d203f407a83d5112e292449b400988d227fc08789fb19e21a3c344867d0836126422e83f10c9a13f4686846f06c20024479812917a62e842998a028a5b11a44ff810f13f633c4347867d0002193429689ec845f10cc11740078d222cd400189e5021e27ec23489ff000e03a460283d506ad14b600189e5000e119e67e83790066132c2334003821e27ec23489ff0836126422e8339194232e41ec80030d222cd43398be11709043e08788f30a5a0a244f2410f8a5a279419c846913fe043c49b841f00aa117424c83c50d221a1c282868f0d1218bc09a84fd18c211cc4f6821b0a6e17ac50183b90a8114b6297800108d227fc24c845d0eee225c1e286910c4a14b4479807916ee273a296c02b0a5914be23489ff093211745b989ed1ae60f12296cb7313d91436044810b07ca1acc1f9c3f319f5043e214846913fe1174003855f0a96273c501807911e613f44f6880b0a1a119c4f280b7021e225a27ec499078a164c19e44f782522912277c42316a513361db803306e62a9c025449f8c6219fc298446990e227d423489cf077a156c5998a0489070ef45994471896e2fc21a0c341067e0dec37044698abe27d222ec45d11e60ea44fa445d88ba27d41d38a03000e0a244f2846706f2300a233ccfd180e0d5a22ec9ed074627d222bc49d1ab511460de84cd09f511360958b628843017431586290d762b54200cbf90a510fce091808917de31ea1f7c3e517c50efe06280c71792075c5fe434387660fc460f871c813b022456583e9077e15ec5e183ef013a030c14b8d67030a06ac00e859906850fbe04483e9077e15ec62f834316250fa62b38574877f160c2b783ea8763108c2418ae90ccd0eb619f8399179d0e860798058848f1c64123871687230de447a43358632152c2ab886881ab18ec06a42e98eee044c17440c984c609a406380c885d315bc2c1826304d20fac05342c7877a2d5a082c10505350a2603c8034847f09941318215047d09c61cd8328847f0c84174403f807e00720d6c5810ade099c131821709c206b20adc06707162e7a067c289050e099c13281e703da) (q (ReplayFast.packedGroup 6 0x9620d7c3a3035d15462a880028fef126457b47f1877a0e8c02d8af70c46123c30547ef8be613042424661894219820f5c2bb03d51fb61de87bc890f086c2768c6e868304a410d848683370d040cd42638682098a046c341011909a61a082688fd70d0460940bb868202ea05ac341016900fe1a0803e83670d040d940ab868202aa3f4c34119e506de1a081b686db0d041b647dd86822efa3e1c3411a6d1ef61a08b2e8bf30d04634457186822f3a0ddc3410375067e1a0819e832f0d040cb44e986822aaa1cbc341072d13861a08ab4803b0d0400e44478be612f20adc18702920e2c10485750ae2056a20bccad06910c162fc85448133075c04c415b868220c4106815b030e019c4eb838b15c2308418285690af22f0c2708c8883b31ddc0ec852307d507660ec8d6d03b2140c0ec84170412052435c8385155e1de220bc1d909d2105c3de8d6d088e152c4d244478a06111a332c2130ae9140e1048574888f1f0c19785030a9619942a58149070a0e242238ad10ac226023e1c54b137513a63e1852309d11f0e20b84e90a96239c2b182270a221f0c46c44e9882e13a222ec41f08b91f662258ad087d7157c6ac41d98abe105c4c383a311b626140ec87d907d60f123ecc6910d1e19cc3178ad10b8e33644ba47d399ee1a3c3178be48fa312845c38cf68f93078c34746b78c9a14442c14503826a140a2b8c571184118f635b81ec89a718f42694417885a105a3e3c41b092611023e2c215023e122a3dac3410f6a31a455747c391c2237456886750ab61a4c4748cf1058e238a2d7c2150b5d15462a889808f83155c44747bf88462b12114c229112108ee07e823a8f7b152c4d547b5877a1de23d9c341011200723d8c02b00251ebe09a83b301e62aea3d6c599172d1eae0908a47085203823d4c557146103861a0808901c210ac0af8be718250a8601583af17ea001463941c38aae000a0d1c2a1034631f20dec341037a070c00e47a78b022eca273c33b08362f5a167c0eb186211320e2c017059d00c601881c4859f31145e1429985320b3a0f4c1e915c2139a3c4c0f704060172281c4930d15004628180108e5b047c4824669805619a2332ca91153624844df82cd12dd178e5d78014846b008411a4587806a167a167c2cf0b0d170626d8a0e86371e2418d400d81d60032232c4b308c9169e019872c8b4b0eac5ea403d877200f22c1c3af0b0516561c58594892b03bc24a43b189660ec2082c10514150cc62d285a682cb0cec33240d182ca034419742ff826a0cba16ac2ff053e0b541984597841e2aba23fc5970b820b6c2f1430988fe0c2238bc5550ab629822c9c0f3128914c6317867d0a610d161588d20853b164c64f415d8abe1932008c29d02b90036008800d157218bc38b42558d9e09520cdc19b0039098e13183451aae06da3d2c54b11991e861de8b928f23000c10081ff115512d625a8bca8ebb0eac015813300e22b1c5b4475b815235ec050471782562d12359c71711f90d161a28bd88d1b0c3c125824684e7061c105827287d7262c2508988839f275c00d8aca82bb05740e7408d805e02321c1caff07050f261e483ea8c1302e46c445cf8da634f20e0c53b03821502228c45109f60d1400e44ab8956173a303c3df07ce2e8a2f6c6b313c1160626a85ec89972dac56d835d15e1109e13c820b18ed0f8e3ae875b0c0e1d0a1c7c39906ae0f741f18cfd00660de41c7842706de05c426585848aff0c94238456f84162c9a1b7c5ab0b520dba141c2850506057a290cc9301450fce1cc83e507e514562a588e689d3157c46d44658846119221ec3a900e2251c2dd437d8cee19d456a869306fa10f222ac4550b1225da22dc3a91a0632e4000899288ab005429189d30592276403c88ed075216ec3478d03059a18bc000892f00e23214044810702522cfa229c39b08cd112e1de86710c12111a06ac0d50c61111e3388675090a1a4c2478d70871b35740438d6686e7145415d852c8117022c091827907be029a19fccb702bd00f601e84f506e50cd61e08334835f128457b4099971e06bc04c8bc6866b114c225845b16f50cbe495855712510c6620e80f30942014419d83c50d22189459a868700ba148469a42e98aae239215ec053186909a622a844681770c2c60a40b5817602d208cc3810922328a086c3a9074e21ea072c507076a1a32034c319065e0c641748015023216cc064879f0b0215bc143828b071a0854274880709b601a43f9842d0fc2055c095871080d30994134810d01ca0e2403441198f3e046415e42e981920cd41748335071a1e7c216833e871b03243cf85810ade084c2708b8a867f0c6440381ff09b603242c0856f09d216cc19a879f050e0a2c3f0838d02ae1fcc09582090f290cd618c832f8f3e02dc3e643198f3e00e40e9854b0f4200e406482e8862f1e7c1338265062e08243c843178f3e0c6405b83170a961f3218cc0c9107e0cd43cf431781920c5c3cf8319108d0c5e3cf83190f3e032442f803903a60ba43ec42e18baa1aaa15ec0c90f3e20fc0e987cc81931e7c012c335057a0cbc03c8317109a014400f80250fe603cc20e831902e2217c42482010afd00963f08317109a099406481710b66212451c86230c5e00945b182e110a50c5e19f826704c609a458183e5062e029c0208ab4804b18bc0128c668aff) (ReplayFast.packedGroup 6 0xa742ab8a13057e28b427ec4ef09fa28c215fc55f0a7a1ffc40184cd04060afa401c53d0ffe0a743fc80c70abe04c41d18279022a020405485571282284c1f2831914591ffe2af87f90f3e04c42ab882911fa36042df47f98abe0d7c0ec87ff0ff213323ffc53d07461ee63dc87888ff3157c3cf81310aae16fc41480aa8fe3155c50947ed942600d447e47d98fba029a3e9c39500e51f4601a855f0d651eee49a81308beb28b407c80f301fa17d40ec40bb842202ea366c1d7045a0efa189c3131a1d1a2e063886e8cc308bc17b8cd08c1703e407b8a5087fb031c1fe45f59282133426fc0c701010e360c387b2817b156c46a40bb992e048c13c8c18815709e40c38511041614b41398c8d18960ad41c980bb17860e3405580b501790dce0c3837302aa137c00e453d8bea04c42b1853c899712e4265441387b2104a2fac01315bd160e2498cb48aa71074616453d802612d62a58d96893f155c4584451837a1142236c07910f504e609c8ba0885b0cac2da41318aae04c211ec30d0479035606a8b62835f0ef43054131800606bc0988013085a11b44678013068e1cd4009854b0fb2234a236c3470262004c27e8734885b04c403c81af002622c443c846d119633dc347801309fa233c2a5842d11a511b61cc81af002613f446784230fda004c2a9444b8906156c45a41af835e02dc098434d883a1f420d7c1af0005092e08b831b096906be100834d0262007c22581af00b61894125849f15321fc454f444b835e1a2a1b3cb7514710d36100834d06be0d9c0ec434d82620d34100844b003e0e8c57b805b0c4618bc5b1867d0e3a11b413784ed0252171c10d8531091e090418b85830fe214f4432855b154a1b642fa817e8b0713bc551444b803e0e8c57b839900f2152c24c8923087a247a1a6c01f002608045b7854b0c4629bc317867d0e6a0e8c57b8b630fe21c742368a6a826304c42af834d0026224c009803515a221d43d286cd0896228a1a6c661026200842af803511d62f342a5855b0a4a2744326834d0a22160c36689cc8cc317c409843fd8f7e199c08b8d8502820ff232fc115006d04c62af81311aa10d9e00f83a31b4104c662b855f026223f2125c3a30fed07ce0e3824b199a0132098c1310006007c100855f09fa1fc451841318262004c458801309fa1964467413182620d9c5168003003e07cc27e87f115310d9e09883a30cc2000a1a0c6230c4a0d02098c01306be04c42af88a109fa228c67b868f0c5e19f45b1826f025213b432f8c40868318bc604867f0d520d9a039c02b0c5e19f4039834116c50d9e1b3846f09da1eea080c10110611f2659c88ea8f630ef43de85110c791ade3e48cf08d1701e448e401380261a2c090839d00ae2ce41af855702611a2e08d80128c9f07fc39144878abe284a009c55700ae0d7c009811300c609c4063835f1976121a2c3c151052d121e1bd81a0869313541a441bf883a175459840138262004c0df85630f6110b6317867d0b8e121c137421f873e17e20dfc21f0fa6158c216402f803200bc0df81a6885b157c5d888fc846708340c38b4f13ae08cc1c980bb016a178210fc1d9043e158c01586030abe156c35b8a2a843f2ec448e4013843e154c0ec8ba700561c34009854b085912a60eb8d5d0ac110b6254802b085a25c4345860302522c7455144c393ae2f0c00e442d92460b34083897086930f641a4421f82621fe410f839b085a161a10fc7730b7d04c61d181d90262087c32784c3095e0f14347862f0d1222c41cc87ff10f2292c22688cf0bf2221a3ffc399078200b428887bd17520eb420c812914aa233a3f7c2950522055c58d47bb8bd614f235ac3c10f7912361cc848c8c9f087c2a9c54b11a5130e25787bb0d221a3c339862f15a20a24439868b089a04a467f887c895710a43de448d88461ef221ec5110ae1087e3bb813183b212ac3ff848d0262087c01580130f6210f41de842f0a22089c16384c119c633da21eca4b19ee221434783bd0c5e19f45ee85c704de0e5410d84ed090a31d429e421f9496233a0d8c3bd085e18bc33e84850b8e09bc260821b09da2aca098c7ff03b2123425585530f4a09042a5802b002612a44448a4b19ee10f446886910d1e04c4217862f0cfa171c13781b1043e193c35a84c308023254456440183fe175407d84008f4b157c5ca448d8ffe12ac0ec87a51496343c464868f077a18bc33e844d16c61c74441812907da10bc3f7848c8f4b12ac3d247ff895621e43fcc0790f63157c45245538a962262255c1d90ff212ac1cd87b10ffe157c0a48d41099a154c51885f90b7d1ffe0ec82cd0736157c0a489408f6312ac1cd855f029223f4016854b18aa28d2255c7f903b2000c25587b112aa1ffc486855f14261fec51e855314d620062ad854b14e2120c53747ff80f2315c2df47b18a9629bc62b87b112191fee10a8ca48ff307640018d6514d20e6c2af8149145918e62af8a2c8957160425545538cf6154c5c045518baa2c9216bc3bd05ae2c5a255caeb00463452169c0fb095500de6b58297019600da127c0fb05a633ba02ac055049d07662ab81d9135114561de819e8117022c31c42e98422260a0ecc3eb16f20762114cc75091907661f5807903b208a43e082e90aae000c00f820109fa1fc44de422980f208a42a8801f0a2a080402d86230a62))))) (q (q (q (ReplayFast.packedGroup 6 0x3940f989b30ffa16cc119429d883612f4248829d11be102c07d80ef0f150a761d5841b0672014c1b78015041e35040ac8719053a1e4c318851b0d0d0e3e19b8581000626c41078d4103ea04cc0ac8794843b171420d80350272087464c80150baa0f64248865516ce1a6434d421d87560e3c029802b04390e3e20d88f100460f642488ca916ce03a42ea853900c50876273851904390dbe2ea821d8056014c1d5833d09ce312408c40e581ca087209fc13f0d9504e62af8b7100f604e41b6868d0f4d04e62e28b7103f6156409c80b286db156453040958066025404d87468583122c160876486b30e641ab83dd06f20d642cc838f07720dbc360434187361ccc1ab407b8abe01ea19ac42d0c2d0ade01983cb078e169c00e419d8972047419280af06a233a40c04125879e1eb4053407b824a17142ac8a9700f6067413888c2833b156405981fb10b6216454b84cb0273216c42c8a89083612440558015019b03f41b6407b84e202cc03d803306f200f40ce8b2a80f7156400188c3003e07d442d8859016629dc09c8a8909720d041fc82b718b20cd4066807a87f312e41f888c3000607d442d885906a208643cc879b056e104462c80cd0ed90d062a183f9036e1eda09cc3f1075602cc2ac841b09220ffc4b18139122e2ddc015834087ff0144079805f0c4618a45e98ad50a3234d2142c5bd037b0de40198467070a0dc458483cf037a06760ce83c7036e0d6a0cec4f1050902d62a183ff0eca067405a43c18a860fe40db876486db305c11d42b78006245c00f823d856e2dda057c4b90bbe02ba0dbc56d0a6d04960db839b0b8a02cc092803306f233f41ab8b2b08a60f3c56e8746824b156405986c301d229dc1f889b1093a315c48b86690eba049454441f3826634e20dbcb71036e2dcc1bc80330b8a07ec2ac80b310b2216c4d88a89077200f459587b101f2125c6708b0907da0f54314834b06ae0d6c3228917071613440f986e7079e0db40c186cd156e1f7400141b78b8a06dc11cc559136229dc5258916836f2dc40db83990b8a156405989b114ee0f041f8849d17d212ac4b141b78b8a06dc11c8559136229dc3778916847329cc4d68a4b122506de05983c1005a1a9c11c8511174208f40db853e8cab106c24886548fcf02fc1358b488f87335400a47b1883605fa3d6cadd01411ea60ac87190e1d1e361f8890e8f1700546a088d681cf0ae4073468d83ea07ec44a45c58b8a1a343d4476b94d6135c4f1474d8be2000a2dec37900661b141e78b2b0b7a0dc41c28359154e031c300474b8256353a3a3c4e90c011cce362809516711cc65b3851907051a362af85c48bf7154c0a684428b8b2eec511407f877201fc3de40e58c6e03922e1c5c30bf617141cb42478042330a122c2470d1a091212dc0ef04b51cae2fc87b08c17182c698463d8b561eb2310c3950c790d563e18d8084c7166c131404b86aa012a072c05301c9054e0a98620848b091439541618fd6058221ac1d9134d0f461e884348e4b22ec05b8a588e330bfc64d88de809b0ee401986df007a030402646198e8e09243924199877200cc36f804d1656066405a8d66888f187c223861889f3024c27c470d8ed61e2c3c646e787720c346a646df8b5634a22a0c7330e6225240798a4e887710ec00a430d861a0c2c2a0443b9a0e10ec45f43a18be612dc30e41d587421d2a01dc1d5007613a2366cabd18722d021edc3db19e11ade25e87590e9919761d2865d0789190607a81e2849b0c3c12645f59186258c31f8a8e8a3f190c320863b0c5e147a069c0d300162402165c00b157509d657d8296827712bc373413794320b3449e41038206031c1658c8110ce022462f813b026e09d41f48d2f0e6e0a5a142c60103ba0a141fd456586f2306c5f6803d158114f607986b687b71a4459a85828347031c5b583e5022e0fbc0d180a887af0f6c1eb856489fb04a41a1441581ea105204ec0c710ce03fc165813b01390a765b182ff00260a744d744d3935a319c543425b875e00ac12d443b81ea2202205c8f1120e008c64142ff82660bfa18cc02b06310e8e07986de86bf281c49f4319945e30ea189c31b02ed0bd65258988853b00ac0098c67089a258212dc12b09a505a62058168836f31b4228417f81f210ea098c5570e19032604482410192084413c8661190e1374647404f840607ec266401382620a740eb853d00260d7c2fa817f01d213f42ab804f01d2058c07c80f70e32293c0448b6b07ca2c0c56580a3014e01040db404f83b2031c5e0804f06aa2afa0bfc29d04820c5c09881d70a7a0e8c1af86cd0aae0bd40ec80c717920c4c02e86230c4a156c31786910b8e2d8c1e2821b0252123c12d817f10da2e32189c131053a0d7c17a81d9179200642fa81d707de13f42ab853d074607c410189d71076293c3f3831912910bd6366853d05ea1b3427e8557053a14f409883a303e2080c41d818713ae1f9c18989488fcf090418b8b990f732f0c3d946cd8bea0a7412083170a7a01e409883a306be13f42ab87e7120a1ee40ec86cd174d1eee520878881770f9405d432784220c9a2fac29d0262158427ec7bb05390afe0f8820317e6133214ec55f0a7a04c41af87f90ffe0a742ab85f5057e13f450942bf8abe155c41487ff0f3e14f40988bcd0406133405585be853b1ffc3fc855f0a7a) (q (ReplayFast.packedGroup 6 0xa74052839d0cda1a44090867315a21f22052c4990aae1eac09989410cda180c20f86910d1e002c2a5865d0c76078c06c80ed04c101f624c8985131600d446d839d0dca1a44090867315a22ce44ba407594422624507803511f604cc0cb893f02b20e7409087c3141e289426a80ed0efe2ce419b4029808a00a401a8119141d00a62e2804500fe027401480750fe21b8c2ab87ec80eb261446d8339014900a64c48a0f11f6206c40f8027002a12546bb40278766125c20d8b81004e1a6c283800e804f04cc20d8b8101f61a6c352862f0d12003c3238c67004e01d4239850b02de00a464882fb00f9027603f82710139029602983d919e20f6c3488519170902762e2804500fe029465d811b099a041414e87f10baa046c1ec80af0aae160c00287ed0d36027455c84151281041608d829d099a1fc409281c281bb044c06381a100c502be20d8138814b02941388a0e814b28cc08d8a2107b2195434f86750692289203fc0af15be037405785c500fe01140828499062e044414d83790149041608c8317023a1fc42ab87d1131a18fc0828940823b155c5168a1311fa27f44c64119806a1fc206ec5c5015e01fc022864d15be067406e82850223004c081c5571435037600980dd006a28445068cf1027e1a4437489c681bb03740888a1111ee040c29e893a82070c5c081859e8223155c1238a2c81bb004c1d28a0d19ea2862057c07f008a17140578989113e0c5c08c811101ba283a088c989062e00d447d863f127e0416088842919fe0224082828304e606cc0ee41199312227c51080f9092e046450784bd0dfa042449f87a9025a0a043878a171856331a08cc49701f2106c01a8021196623ec58886230a32003a06ec29b142e12741f883f317d224fa057c04500fe19342e280af033a2882057c89f015e30cc44f8325142e0fc4063811501ba23ec2538d49185624fc07986fa81bb227c50b8461067a24fc33f84df0c4a2dbc4e540af864a03742ef811d015e04640f882a505e104666b08a0e81bb283c01a88fb1442031c08a80dd0402272c21382790bba1d6a06ec3d908360ce4203834f0c4618a415e8ad50a3a046203fc0450c9a171406e823903ea01fc266831700261fc414d817311390a6e1cc835706b2012c67e41738026261c0b9878880ff07d411c82d107320a6c009889d0a9601fc453429b802612e4027829b0502206424c87210432152c2ab835514690a6e5b9829a86df16a41ba429b802613340ba829a85a31fc40fac239141e07d4168433f96d614341f2810b01121f62168c98916e6133444f80f7009e0174311862f05a21a2433e8399142e169449f8a25085223ec63286b5144d0b460998b63049f2dcc50b41f583ea2c5447d41f5913e13340fa8175127d08e61278231099a08e414ec5571459093e44f804f099a288420d8491019903762e2824f01ba2b7a14dc8f903ea24f2127c045113e013c6b04239809e085e20d8493019903760278d7e80f72b2c06e40458abe01ec022836c83eb2bd431181a4808b157c02241058852044467f80e58856344c04040458b8a01ec0728105006a01140fa81590e32235c10b839d16c2011401a81f502b21c6446b821711be23c424e8cd5002a353c5968642842f00d446f887703f6008402d80eb0c521bcc322812308ae00520fac0350f56011401a8216808b01141ce8b6103e908ce18c843483eb0114090804503ea00d438c81590f8615644d883370b02258c076877e83eb01140cbc0350f55011611981f5006a042c0fa823900660a6c2148b23049e09cc022819684e70a0c215815f04b70a5457d424f8ef610ac19f423d8ef610ac6b5815e84671a3419b858103ea1c8c68c821883eb15642fa89b0820b039408d8105118e2d4454b410581ca041401a891702362d4443b41058b8a07d40728035043a08cc08d87cd0f9e12e40638117020a153446286c5030e0f3c0438737160e05ec2128160846700cc0fd802116ee188c5a88187080a0f541a887b31a4d087608d868d0b0215645d988c283eb039408d803503ea085e43b8b51122d07d62e280e5023615644618a77004208f20d6c3d9184e0cf2072c55f01c904e62ea83d909222d9a072c07b06da0394080c559151103960728035027201ec2e2810103ea15640d6801502e2216c05580b2835b07e42ea81ad042d07d60fa8559122d07d608081f50ab20e3a0fac01503f217540fa821791be0c5469c8ae5049e1f9c38c41f5802a06b60f98559136104060d68559122e326400a83d90caa1a6c320810112c506b65198559024a000a072c03500f61714072891314e600ac0d68a2f09a506b653981ad063202744af41ad94e61ac44f840e5806a04e42e280e5121e06b421a813303e600540fa86ed13d107d621a81f5041e35044ac815901de047c3be41ad835a326400a83d90caa1a6c320810112b106b64f48cbb002a04961ec8c8b0d421952072c5c5083600d419c813900f60eac10e829d01ca237c24b81ad002a085c25e878d07b209e408f81250f361bac28d8525070506b646f8497083607e42ea855101f60c5469c86a302521c6433182d1056234ea072c3ab08360ce4029802b01ca08cc00a81ad06de125c099866918ce0fb431886350d0e1ab4282847304c2096c6a08273169a05644b287f50bc20e4a1b7c9b30ffa02aa119c3390836) (ReplayFast.packedGroup 6 0x55630189ea82830894348413f8aae232a09ecbdf1a122d1a09cc499119d027e2ab88ba812f080410189d4812716ac1b7400787320f940034091813e024c04880970581027e0cd87dd0916027c3b240298ab600a206ac3a901a904de2ad8026825b189431d8d6f14710486370800e80770f841e94017830e33e4103815506e6325c00b803a823b158c00141198bd61de2087c55b1509033610180cc820b156c48f84831249003e20d800e8203155c4d140f584f2073c66f842b1896347414b40e581ca337a078c581066e1c42076c5d501b3136c6458d7d0cf20e046a240d5874e23fa039cc5f0792028a026c0730ab6013205ac3930add02be2ab890c80e701cc0268555144901ce2ae804d80e605740264073805202bc039409d942633d45164073809a00a405a807309de0a74026802900e602d4326809d018e12dc192811502f604a428b8a0718b60364009879f11f224f444e83a901aa08042a589c90156287204ec0b500520134039864d140e1ce40638adf002613343cf804f00ba18a456a854b01da00cc1db86df013a06fc4a140ed837e24f2039c029016a193402680ed00e62b7c06384b7022a0c940bd81470282145c07887f118b61e7c06385f101ea112408088ea81eb1e7c063855701ea000c080cd67057d03c60098a0d143217c42ef8427139101ce21b80c7096e0454192817b028e04a462d8073002623e422d8a0c81db03b401480b5009a193456f8c5b009e112407887f101eb0ea401983b70dbe12dc3cf80c70aae10145d98af907aa103c2688411145a0bbc68083d3022e175c2ed838b0152028c2c282a50036133c0be836b0edd03c60098a1907fa152c50e40ed816a00a40268a070e72316c076889b10ea21fc1ec834c81db1334027805d0c522b5425083bb0aa624ea06cc033076e0de430083710902162a06ac0f315da0014165407380660edc039861f0c3a0e842ee84810eb60ddc17282db09ca339c0f340c18aae22aa05ac55f009902be25b8271018e044c0c08325015d01360268029016a046c5468a070226259c65d80150bca14cc07a8700816b0134138804d197600a402680af896e0ca40638a0702261e0c06e838507120e2c58c818102f213141958141052e2d6c5e181b503720dec1bb848103de31745d286170ad216da039c0c7054a02a42c7875a809b00a4026864d113e01cc0578a21016a00542ef835108ca0f541cc8a0f084e272c2e08201069d02d6078835e815f03cc1af4073805201343268073160901562ea833b083a015432d867f0d3617ea039c821113e1e7c03980b5144a310c507407380e628843338129113e316c47d8a1707620d44027807480e704f449f889f10421e7c20e80af144a02d450780d900e6013c2e5857e816b031c04e40af827a24fc20e889f096e316c47d8a17015e0c941d7802b018e04540bd812901aa001455d40af942e04f449f889f002a013c36480b5141d01360268b70813b17cc01984b706f21804595803d0b160fdc583407387b2135420b404d809a156454b404d81660304014804d064a11c42ef8100809b005401480c100e607ec09e804d013a18ac02e81a508762dcc4a7409d818200a40398015009a07ec09e85f3096e0b5c1de84ad06da00cc0b6809c809b07ec014813d009a03c43578962809b00a42f984b705ae0ef462188591512199c3df85e7043a05046b3804d06d6144429d40738be612dc16b8c5b015e0c9423885df109a29cc48983af0a2201cc31180ab16de27c2057cc5b015e0ff448940d989aa08d2057c01503f604f425b80ed01b202bc277843a815f07ec1de80af091a29ca06cc1fb027a295c06c894e81db101c31186af035e29da06cc0f1015d030601485f3096e03640768325074211c42c585dd09d618040fd83bb06d90276288809d0382086c11b80c10c02071c126858a81db00540fb8437005204f421d805d0c522b542ea80d9006617cc25b83bd013a08dc076841d08860f541ec836d06f20d5c0b68b2b009a17a408782a70b1503b62ac896281b304f425b82d703f6036419284710b9604140768959083a03cc02e862915aa0e8c22183d5018e045461e8768820b04f462d88d701e610743f0832508e2172c2f984b705ae0ef428882c7038208dc08284430d4a18b403f80ab11e104163f083d50cbd03b60fd813d0be612dc1d780af01e61fcc28880ab00e61e8c49940d9886e17cc1de84b70a2214ec0e080d8816b17cc25b83bd0a2214ec27680b481b313ec2b5857916b20cd45aa40b5883a175402e80cd0c56188c31486bb0cfa2b5422183d508060d941b0800b06fe2bb4294812909a217a45be40af8be612dc1d7807500ba04a431187d30bdd0276288859d166d01fe00f82f880fb01f451d80f112a101f607e859280eb0bb402e4067821608f2014c07f0eee01d4014804500ce0a04088406780ea01fc014809d008a17144c48a21092e12f41cd828100ce285c1f88755016a0f0203ac029013a01142e2807500fa2dcc088407d91f60bd41274075808a01d403e829c814b155c47e407d80ea02742e2804500fe00a403e8341037901f600988f903b2204c40b8027099a350409b4075813a01fc02285c5103e206c4c48a2111f6125c0138015097a35043d440298052011403e85c500fe02743f8807480fb1714022807f013a00a403a807d006a))) (q (ReplayFast.packedGroup 6 0x1f1a087c0790002268448582cd071a254a06ec90914ce31c44cf4027897a1d6403c8001066e1d5c2f681530c1a1dac099870f02b21fec2ab855b108621140138a3c812b00041d283a91215024e1648028806b002404f8029059200041bd86b7005200041bd8cc101b900260048093012a00d4087855f0002155c3f6849508b613dc4a0410f80122b7a01ac0350012155c31c4093801200042ab8486805f083c0314009801200bc04940b189aa1aaa049c001066e02c40048079006a024c087810d026e018c09d8557023e15d4396813f859a252209dc063023e155c4cb413780f2085422a8ad10cea1a4c2ab89050b76265a087c079021a0824031811f132a27646aa8d0f120504362c082090c9e070a049c009021a0edc01986df04820c5c049410d8162000419b8581016b0dec3a7402f8ace1dcc1c48385183a084c2ba81d704820c5c03c87ef013213e412e8257060200bc5e384e10fba026c0c286cc816300042ab88008127031c0898c2906250026004809183ae35740494009813e024401a8009035e04fc05884130dc902c600085570e69024604880350162075c0868bc9016a00cc009800111761af41a484a107b20df2086c013117203560198bc8816302440008009066e1d3c1bd8033076e1b7c05280010122002419b8035027e02c424185e50a661d8a05ac001022a02941f48bc0816301e4086854b08da22b444c80530baa07fc0be83810d2d0296120831700490246000854b116600042254035884600d41de819715be0b2401a85630122000404f87c10aae070c0bd8734813f000424f40358122027c0528d470a9602c42af8035131e274406a8ae6816300042cf40a58f4a027e05285af014a000404f81d702460c9a052c2c90126027e04880010a962244459846d02f6226204bc39d0ee5024e0008560812301340488033076e1b7c1254091809a046c00987cb0495000604f8281000101661bc81b7056e0d6a000c55f0001005e1eb86d68003000400b80a480730ee458484f300660de4595839b15522bf431e82b70a2a2b746728198802f157c000804d0122027c60d8bed055600cc1bc8017165602c45b980390126016404b83a9016a000414e80010abe1eec26641058752155c09b4091802e027c1dc8b0909e6016401983791656000402680390122000456f41038ebe098439e40d3830e0834395409f8026157c0008102812f000404ac04d07d502461cd8aa915fa18f428a8095079e2b7404880a080b3005c0008564804b0c842538115018e051c0e28c28803304ac6c140018002027c02b802500f2005c2b182070a6a2ca406086b900320ac42ab809706f22cac098809300060fb4062801f0eea0164312869101a62394336810481a7015c3ba85630006007c02c8623157218bc1dc83a901a6156c0878ab1069625cc241896c821f0cbc4e181e3021d034e4b489b90256034a04bc55700f2025c0098910812f155c00b8563013e0ea404b81d90006080409b4097802e0004025c321125900062ab8097002e027c03c85630002241402580fd0baa18a456a87c70209000604f8557002e158c001801f012e000409d8367132d04ee0008097013e155c00b856300ae1e442ad83a90f76085c4e1810f890626f2000cc330001025e0008b7300f2155c48e809f0752155c00b8001077200cc1bc8b2b07da158c098800316de188c3448c331372156c5508483012e1de454c85eb026611d204bc0170ac604c424187588003155c04f8013002e158c04b80011486027c00b821714fe120c08741378276000a000c01300f2155c4888557026e07640098a7d013e004c00b8563012e14441d684af0752004c57b8001003e055209bc0130aae068c53e40bd81821b3a04fc0bd0f8a027c03c80170a6a04dc2ab888f10f20b34443403785ee00dc16c86cc826f02f43e28149027d030610382b50d7102f629180c1002e052404f813f00f2155c3ea87d7111e21e409b88cf090602f204fcc330a46004c04f40bd8aae02f20a4c0170ac604c41cc80130292027a00bc0130a96005c2ab8b73150504c61cc84668243106c27e404b920a11a400140178a96005c00985571505005e619819f005204c40da819f00720de401980930a9621740e78049009604844df84930836033400b8998824321740e783790066012402581bd0241012e02588d108da22443ed8137034e22b20e7c1cf04b206fc090c0f919c2188c314855715aa2a8c0908922839f012c6cb41a78422069a0dec1f1034f075c0198187034d012e1bc8aa900962bf20dcc03306f215da0cfc1310a9609640dc819f037a06fe10081c2837b067c2a583b7036a00cc1bc8ce10c46155c3178ab9124633141d48ab1003a02244b841b98b7e067c2a581b5037207c4108860b00ba189434881bd19ee239a0dec1b50372067c2a582110aae248c52983a90f75067e01c819f096906e61bc8033076e075c0248cc5034f1fa40d341b580f216fa0d7c4a1095e22320cfc37900660edc1b883f51612024c1cd8aa915fa131c2cc819f0b0906963048594833b086c3d0419b8ece0ee41ce85110f7a061c1068d170c41065e1ce87bc82fb12841ec83390046136c398417b97f62b420b6c423077a1fbc25987bf0cce17cc1fb83f502ae333c0b6417396ba1cbc5d2825282db0c0c30d415d820e3214031838901c1) (q (ReplayFast.packedGroup 6 0x541f9824c80af151c0018025012e015c28682130f220714100807501c6084e0e282cf049902661c28466804b00941b04097855a099c6c98097055e12941098c1d01d235b404c80150baa134435542af848201a401282f502e5025e6c982ad04ce09040348097067205ca156c267004a364c6b68777002a0d941b084a501f61604170417383ae08140c38d5d02e62e644eb87b884cf099c02a428b8c622402133c5231b25096e29182aa84af157402241639ada0052012c06d02c6027c01240e582120392070c10701c100260b8800881db07fc0764165875619420a9c28b04b50356157835e807305c401c409d86f20ab2022c241008901ee13386cc80ab151c14d405388720132012c02500a60354026405380a6009403d804c80a701340298241062e00941c881b503ae081412b8223077d014e012802b076a014c02a854703ee141c04a84e705a1015601583b500a6151c0f48507012a281c05282d1049a00542a08054804b0d840268d93004a151c1ac40259b2602740a98c3304820c5c2a3833b038a045419083b500a6031c253818103d204a4247802503ee106c32881650d510cee2a381c5002a11a4311801501fa00ac19d83b500a6141c02a8369049a281c0fb409d813a0d962a382d082c31fa40b08176829b110c0a6844082a702740ad81530a9a06620a9c17b02a605241da8053018e0d94190802519ae129c0cf848f0252106c28381d3034e306c0e7833b188e19421b2c17b002a03f406383b500a6141c0e981a71836073c01580550462281c273819e84f717c4177409d84f610dc04e836502fa07d41448c23016e02421b2c27b009a10dc04e8117018e313c1b24367816e0a6a1b2c359016e153c14e435f8cd616c4054427b84f601341af81f48633067c1188319039d09ee1b0852b04d30f941cc8d01022e2dac5b983ef018e068c1e1858d19ae183c62783210b86123c13d84a709c604a42648269072e075420c81af06860afa1b0c54703e90d7e12786bf026210d21acc1d305350d5e101805e86ab04cc1154275854a16345a342218852019a0b9c187040a275c0b98223044209d20b9c187040a05ca1a8c129025633fc189412f8f6633fc63d8185025d0006000843a869f0004691434d8002178a1a5c00115290d0600087f48673000442740158002005219ac0010f990cae00089b28653000442f432780021f8a192c00111150c4e00088808603000446342fb8002218a17cc00110ad0bd600087fc85e300043f242ef8002283a176c001144d0b960008a2085b7000441042d9800222fa16bc00110990b460008a88859b000454642cb80022a1a160c00111810afe0008a92857b00044d742b78002295a155c00114b90a9e0008a5e853b0004532429b80022982144c00113390a1600089068503000442042738002298a12ec001152109660008a8a84a70004511424f80022622126c00112c5092e00089b4848f00044d642398002253a11bc00111ad08d6000896484630004499422b80022582112c00112bd08760008966842f00044ac4215800224fa106c001144907de0008a8e83eb00044d841ef80022a5a0f4c00110b5079e0008a7883b3000453a41cf800227a20e2c00114ed070e00088b6837f000453941bd8002285a0dac001109506be0008a7a834f00044ef419f800227ca0ccc0011395065e00089f882fb00044bd417b800227c20adc0011129055600089f682a700044034149800220220a3c001115d0506000889e827f0004461413d80021f3a09dc001123104e600088de826f000448a41238002245a08dc00111e104460008912821f00043f0410d80021f7a082c001121d0406000887681eb000448d40dd800223ea057c3370ec10276000809d135a22fc04fc58900990276000822b0236364a04ac0d503ae0fbc345409380020e1a014c11700510246000804d131101ee0eb868a80530c6c5e54013817e0062004c033076e1b7c0838a45011210bc215814b00f500062af800900520a2400980010aae1aca03ec1d3009900d6667860708bd00a62af8001002600a403c87f08053000405740138abe00240148013006a01341d48557131a00840008cdd013a07c40278d0f0246050201ac035002700a40eb8013062e000410286c5027a15cc04381d700022afc0c38b47027a166c28981e918c6088c4eb8296805300a42ab874d001100a6014803580021fc2014c009016e00240148035075200040e1801f0aae1fdc5354029805200d40828008805300d40098033076e1b7c048802900f90246000810080fb00240008a07049601f402e86250aae1a4467b8a68806b06fc004402980660edc36f80a4802704440148009016e004c0008563006900a60098001005201344c389c902f6283201ac54b14b500a6004801300ae00042ab8724804f042407a40098012009c01a8029051216242ab8093183a1dcc1ce8091013e1cb46b6815d027e293a049c5570b120a2400083370b02024c04a809f1ada0574482815902661c4204fcd6d132d025600083370219024e2ab800300460a2448f82c91a062a62048c241062e0004162815a806b157c1188091004e0a240048557038604e443c882d15a1009e0048035013e00a40498033000201e404a85890eb212f40138c1d04262f1c0748721017e0f143488695166a191c06e810f0a4e) (ReplayFast.packedGroup 6 0xc00c82ed000e00341ce843d000e0064129804905de00e407140498032094c003800d00da1eac0ac83470266292c0de819b01e1001e00c80070281006600682c90032001c020c0031b31006600682c9000e0084003813f0032001c09f813d008201a41a3800d00da013c214810b011233fc63d823d009210ac141815f089e0f9c1ef84591a2602342da86170142076c159818904f9013e020800705820ecc24e800d06a20c4c20f834303860ee402786a9023232c2027c3470ce62b44254815a809310a4085808919fe31ec11e842b05060f9c1ef8d13178616d436080a108a20dec131850080830034164800d000e01b40a383e516e6070c32c82c11722106420f8067062500de1c88130801b00341728007006e00340a084a50082005407d85d50d5613541064041892a03ba006c037000e000c006825905b201b428182250256158c16884d51ada00541a3850302f60cdc0ff820918161ae43ca8183060e0b0c0ab8acd0af609ac61c400d806e00341ec84a51ada005406d869f0cea0d2407d85d5092a1aac12686650b01003600380031b3200dc1ec84a5000e1254189813f069219dc56a80db001900de01b82e5006e001c001814105da0bbc020825300721bbc0de4039873600e42334041800e05041cd800305da1294020820d0332114c26b81bd00560ebc1cd852f002a17e4200828b0429010666980d2806f001c01b825b05b100de252800300da00dc020852304e60a9c0ae8d6d04721d4400a85530d36082435c8ab90689010625280030a4609cc6b680150ac60a6c0d3833709ae07fc104848309821e7201bc007094a000c0368d99028e00dc25e82c102660ecc37781c306f200cc59583ed0f1e1aa459a803d17020f841e6801506b606dc07280490626037c05f826c807b0de41fd80b90f2d00de00380031b320086241813f0033155418040078032001c05b821501d6310c10640198032001c0108317011202dc16d86c5037a292c129842f006e0eec02d82e50c4e188a00cc007068e02dc13d8198801b14d400a40078006001c0f583170006003417682db0032085401e82e506ba2dcc0de8a4b059e094c045804e807b12941508013037a02fc60d401985b6000c176831701121b140de8a4b04a60ef4217803700322e0c172403783e2009c027401981f210dc1de8ce100ea188c094867d090a1c7445484c0801b158c0064013825604b43218018801b075c001834b001a08d4009825901762dcc00a81e704060b3a009c12b00061294150812d03ce190c0098600801b000c04280c9002a003412c8b0307ca0cfc0208b0a801b080c07b805d0c522b54311867d000612940f4870906f213fc13781e6800f0c5c001806d000e09cc14081a7066e0a6c1008b6f09ae188c317800d055600dc11c80eb089a078c15b82a707721c5c14e816d0f7e199c2f9838b07ee1b4c18681c1052d00de0858cff085204a45b182b700661ecc68c8be7002a03dc3c2400d96de18a4322862b0c96188c14d84d704020bbc0018273086e129407c84210e12172c2e685d1002a0a740f683230472111c0448109054a028467480a6800f000c00382ed0332159400f8b6f037a188c1d7802b149631cc317867d00e20d8c129821502520fb41de842f090a14341144007862e084c003800d0a1a04c41cc843d0632007c5b78623006e31cc0d481d8806f085c525822a801b0b440bd820116de135c31186290c8a05ec00f8339006e0894639800d037e2adc1bc803d038e015c30080150186032c060829680af04ac07b8af517120b2c24182cc806f18bc19c817b006e06fc0d8800e806f0de404c803306e200f402c87b303062adc0e386010186032c2c384f0800f084c18b80f9000e2dbc02e814903e2080c5de86b9002a062c0c782bb056a00da003c213062e188c55c862b0c9601b42888227039e00545948057040e030400381830316063c35c82b10bee09341188341003e080426b82f7032a09ac03d41cf8c522b5431180f9094a07a438480db06f213441ea8b7d070a2f740e784d70389084e001834b02aa135c00f821304b21434098823518e6079a109cb6f0c521914315864b0c460804001806d094a03e421087090b9a174400a81ed00ae08d20f6c0f91572007c09585f7001a05bc13f819483d709cc2b182ee83d303dc252870904a2036a0d4c0eb03c503be6a0821481c7292c0de40038a9a000a06fc0ef01f20c4a005c63b166a1894252807f025610fc5da812d17a2002c1b181c280ff08c403f8312815b01b425e81590e1e025e09583548007000c049405782120bcc018c2070112325469f822f02120ae41ca84310446037c32b81ed052a02b2012c4b1094a0b32003c20703d5000e00184a90722061c1028025000e025c07c81d70a56141c2a3857d00ae0934311862f0a9207bc0c38205173202340f48241062e075c0e281a90b8e086c0188254800f0d9404b854706ce151c04b802516e6071452581f7000e2b4a02bc05d0406325c00a4007957e081413a84b303b600541018007042501561018d5d0029003e0df867b0595000e02a8547012e0d9c1688003012e009400f8a390c4618bc1da8ab9156209343148ad5094a03e42838201001e07dc2178c95002a175406d842107aa13441ad83790a62071202ac097016e01545b98097004a151c02b80eb01ee)))) (q (q (ReplayFast.packedGroup 6 0x16cc03683f10e3a0d0c33f82ff166a08ec018801480270ee401983790722306c1b881b9036e13c2007c28907b20c9405b840503f6093a004c777000e000c19580090732001c007843d0579003e003800f065e00245b98232801f00241cc85f9001e001c004801304ae0242009c007057a00dc21a833d0cfe18945b7856302f9003e00383248013001c14481f5064a02dc5a88090800f00240598006801b175407d83d901b1002e288852d04ca02aa004c009006a001c006800b002a0d3400980390032129400a839b015a0ef43de84190aa21a94323874b001d006618a8225037e04ac22686330c6a1a0432281691a9d004e1a6800700da049c03886f30256003e2ac824c801700242978007001a00d41208009001e129405683bd01be00642b285110026002c03f855d0c460874317867d0be6171c10d8a1f0a89002e1d780df02561074226851f0c6218cc340800a8027129416280030386085c0fd855d19c2004c095841d035e188c05f8aed02fe17cc55c808307aa17dc29082610e510066120806d094a02b406f80030032082c06780ab027a0d0402381b480330ef4584803317da306c1bc803b0b5213cc04e83710032023c04d84e906b5006613c819108d60b1437a86fd0dfe05c4260847b04be17fc2ec87030ca61c0436885b8801f090416c82d7067208940fd82cf037e02ac2b2400d801200d4036800d073600e4083806b001e005411f85f9097a006407084330ee2009407d86f6804b06fc52582ca801f00342978008801b0024003800d001e129400a81f9062a09042ea80250432090400a81f303f202240c386c50f66023401785f902a200fc2ae8ce10c46156431781c503de06742e3403f827a0cd45e18d6704ee32fc1a989c4805f15640fb40258e361c841998726801f001c01a855905a10036003803500120904036810905e600342528b210aca325421784bd0dfa03e40e186ef0581003612082d9067200342b2817b16de188c3178c95085e003a006c0890cc209e404084dd031200fc0d54009804a003408f801501d201240048035000e090403681f9005e173c0278225008a04ac0308704809f12942ea804f0aa61a743a5404f847202c412640458556089409580d301e100be00a81f9062a1c6c0308515005e01142ea870b0e9204ac3b8823907b21d02022c015062a0ef401784a5009e1d0a017c2ab05a213543a280d3066d00360068009004a00d40938007008a1294034812b0e1e1304017812b01d20c3c16f806f04861c12017c0490be60034003800900d204ac38a85ff006a0094093846b00061c2c18885a10daa17f401782490e0900be17382e30e260a64383400d80da00240248007000600342ff85f3005e0dec65b815706060c1c033402f80920ef401986df000e00d402284a50012009409382c5073e03a4001806d0bfe17cc0178065051e0a1c1468303060e040c23e81df08fa1b4c094824100ae077413c82eb0bb218441e983d500b50196003800900da1b4c12081570526021c0a986c503b9016e25282eb0c32172c22286a50c8e05bc0b58249081a1c7a017c5f30bfe0ef409382c500060b740278102804b01241de8009006a001c120806d00b601940318389005e01d424485a30be6165c012873d0dfa1c3c06881670de20aa43a1407580da00bc03184c1041e00541a683150de61be40958615044a1754380402f805e01c61208015069a173c18a86f880b70e7c02284a501be1bf402d86f3025601a6189823916a2093202dc3bd009f11e43de4009806a001c0368049009e041c1798009085e0ef408380650716018c21582a306f635045f381e103421ecc0a28bc4801329140a5842f020e10ac15183bd011200cc00486df0f6617e41c58d410316079400a8297062a032c0e58c5f014234bc14f8ced0e1a03ec163855d0599013e0248035043d011616c82ab16a20b4201ac035073210f45b983e500da08843bb8007008a1274160822b03b2011e0fd82ce806b1ddc0368007009200d4023804f0aba016a027c7bf0cce02e4027405b843a06bc14e85910601013e12084b30762199c18f815706160c1c59b4047806a012421183bd000e01b4085808905e6016c24784b1162e011c05183d5076201a2023ccff0296042c211842b0112032c0238bc3009d016e63d8cff0112042c120805b014602841ea83b10cd60b5423f806903aa0c241f14069853a1024180405b99fe042c211842b0112011c006404f85f60a74180812f0be2065a023c0cb08460ef425983b10f7e2c5c18f8463014e0c745e185db0fd2061413e40358092001c02383bd00661b7c03484b100b61efc1fb8034808f0ef401986df009e01d4023405b80b60c0201ac4b1091e000c03687bf0cce17cc1fa8157050e0c2c1818307006a30dc1b580678e761d4c033873e806b108c1de838b0a1e00d2034c3bd00661b7c0018071008e01d400687bf07ee01a203ac4230216022467f842b014206cc0a5860480e3000c061804f001a01a603685ff0966199c2f981570ebe0c0c18387430e7a019e18a8260801b00342ae805b853a2d440f7405782ae0c2c1818244809f032c06183bd00661b7c211810b011233fc21587b302e20a5c0dd84f50e6e063461b83f50349012612b8006808b01b40ac8097000e1c3c25f85ff0089006624e84a5059500362ac813e800f) (q (ReplayFast.packedGroup 5 0x1c001807d04e5001602080018002027c0034001800e013400c80090036001424180210046005400082d103de0934251841d001e0472000c005090600840118015000200742ea85630aaa06bc10e8197075e00ac20e81c90c46002c31440238096001a010c007140e001200ec5550599006e01080048013002432c80048033001c6198008800b0014009c04d000d001600c801b00120014011834f045603cc00e8007002607641d7802b0ac6067c00f805f0c4618a433e8ad50dba053415f85d5065a009649680148047001400d82f9086e001c06380ff0636060401284ba803b080400e40058036124400c84370012001c0098023097600bc0638cd7002a080c2b18004805f10dc25d80070922106c06380ff02f20604094802f0635008e003832d092210dc0048023006200cc4968005883610dc00a800104761a6c3528ab90c5a017c3098005082a08c2019c32d04820c5c0eb82e9045a0cc41df4031800e124420d80c701fe2ffc0948025005f0d0c0da4025818e03fc5ff8241062e2f6c41a4023865a074200cc01b058212441d9813d086e002400981c300560cf422e8685062618dc00c401b8012006c16583b30672001c00981bf00560fc419e86830d0a1ab431b8019044a04d420f845d08ee01dc247849b0bd6086c196866e8033001c0638241062e03fc18d818102ee12ec0948bdb003201da00dc0090046001c0368b0307ca068c08b80c717c6009405180a90642010c148801b02c100960038241062e0f940d1811717c635ac05e402382ea001a00ec563033d006610d86d8801f11a456b823a8013001c0268009000e0d6400380b70ac6069c00c84d7066e0e7c05a801f04021444063803310162dfc00781c70036060c0c9864900e500660638117189e1c5c14e4009801204fc1cf82d9000e01340a38335027a0d24029867102b619f40118511044e00640e1837b035a09bc06282c109da0ef418240198a22031c026803310162dfc0e3800f0036060c03984d9022a07fc00a400f844e144458f8d870f6600742e487b507a10026003804d028e031c08b8c4f060204fc26a85ad00a6035405740078006001c004832a801719f456a814c8013001c0fa80090ab2093a004c00b0a46001c0058009048e0a241ec856302fa082403180e901da058a005c0070016093c2ac81f48017002c00381f509061554125400b800e002412382bd0836124425e800f064a0bd400c80cd002a002c2b2817d086a007c01583f10f5e1d54073832e8033001c0048247001e0af420d8491097a0c9400c8435077200cc1bc8371019a005429a82ff007a158c02c4019800e0024123841b0922) (ReplayFast.packedGroup 4 0x48c1bc8105001e005400581110732005c2a3813a802f000429a85110ae208dc0a181368017000400f8201064e043407c80050a8e002c09b84830aaa03d2007c001001a040405b828502460de4082801f0322001c07b83570a8e188c314813b0d122b542aa80f5090604dc5c085a50222143411b400d8002003c08d8d6d002a07fc00387770222148c0068284801f0004178810f02e5001e0008007001e046a009c0b70509003e2b18004800f001c00080f50aaa048a003c0010272000419682f100260444003848f096e001409b80250002106c0078125020209c4142400780020bc40098111018e0cb4193810d19ae060400a80e90226040400f81fd03a60a1460d8007020a0014241800b026d004e25c80288017014402f83ab07e2124420d86230c521a245e98ad502ca11bc284850b180a1b6c22082fd002e3042004c02d18aa0016002813b000f151c091400580f202cc04982ec8007081c35c4001800e001413880050002001c0018d99001209640058155040230cc1a581e709ae0ebc0158013002a175407e84690c56188c31486bb0cfa2b5429483810299004e00380c7009a00040018085014a0c8466b825d094e123c090400b8002000c003804d065202140b94009800e0134002800100da025413440058026001c2c480050002))) (q (ReplayFast.packedGroup 3 0x46c0eb820500020bc408784f90985001e00086bb0006046c00281d70482158c55f8205168e357409d84d10f02005428385490a52174c00882a50f0d0016000800d0202001c178810f01d603dc07c8237002a04442148211004d000e000800d0202004c000800b00062c0c08840038002002c0068101003e080400380f900be18ac31486bb15aa000c00a85d5170204dc002813b090603d4169814f07aa0e04586835a800b00042958004800700040028001001a0404100801f000e03e402f862915aa188c55c8535000608dc0e680f48007000429a8003090608dc1a782b101ae04da005c001000e003408080b7050a) (q (ReplayFast.packedGroup 1 0x1600080030236001c3158005001a017408040078002000c08d81d7001a040402a80010006046c00381d70d8d001e00080030236061c00080070006) (ReplayFast.packedGroup 0 0x40048001000603742ac81228007001400080030236075c00680550201))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21837 : (runProg 6 (evenMask 217) (s21837,get4 s21837 0) p21837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h54 h56 h68 h72 h74 h85 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6354,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u54 Z1114 54),Z7559,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2222,(R u56 Z3266 56)⟩,⟨⟨(R Z352 u69 69),(R Z6924 u104 104),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1378 91),Z7789,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2427,Z3645⟩,⟨⟨Z699,(R Z7120 u104 104),Z699,Z699⟩,(R u91 Z1584 91),(R u56 Z2652 56),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7409,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z1885 37),(R u121 Z2943 121),Z5073⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6464 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1175 85),(R Z7661 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u37 Z2296 37),Z3322⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6976,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1422 91),(R Z7839 u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2446 44),Z3746⟩,⟨⟨(R u74 Z715 74),Z7165,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1646,(R u54 Z2762 54),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z920,Z7448,Z920,Z920⟩,Z1958,(R u57 (R u27 Z3012 27) 57),Z5561⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z6540 u104 104),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1201,(R Z7697 u104 104),Z1201,Z1201⟩,(R Z2353 u38 38),Z3469⟩,⟨⟨(R u74 Z592 74),(R Z7011 u104 104),(R u74 Z592 74),(R u74 Z592 74)⟩,(R u85 Z1493 85),(R (R Z2487 u104 104) u108 108),Z3835⟩,⟨⟨Z757,(R Z7339 u116 116),Z757,Z757⟩,(R u101 (R u65 Z1698 65) 101),(R Z2856 u120 120),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z7484 u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2000 101),(R u121 Z3138 121),Z5823⟩⟩,⟨⟨⟨Z293,(R Z6624 u104 104),Z293,Z293⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7744 u104 104) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2377,Z3596⟩,⟨⟨(R Z666 u69 69),Z7076,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1542,(R (R Z2588 u116 116) u118 118),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z776,(R Z7372 u104 104),Z776,Z776⟩,(R Z1786 u36 36),(R u56 Z2879 56),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u85 Z1070 85),Z7525,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u74 Z2152 74),(R Z3205 u118 118),(R Z6138 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z6372 u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1124 85),(R Z7639 u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u44 Z2229 44),(R u56 Z3279 56)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6930,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1384 91),(R (R Z7804 u104 104) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2432,Z3663⟩,⟨⟨(R u74 Z703 74),Z7131,(R u74 Z703 74),(R u74 Z703 74)⟩,(R u91 Z1592 91),(R u54 (R u37 Z2706 37) 54),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R Z7426 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1891 101),(R u57 Z2953 57),Z5127⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6480 u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,(R Z7666 u104 104),Z1180,Z1180⟩,(R u101 Z2311 101),Z3376⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6984 u104 104),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R u91 Z1426 91),Z2450,Z3752⟩,⟨⟨Z724,(R Z7299 u104 104),Z724,Z724⟩,Z1650,(R u54 (R Z2778 u38 38) 54),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R Z932 u66 66),(R Z7457 u116 116),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3040 91) 121),Z5636⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R Z6570 u104 104),(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u56 Z1216 56),(R (R Z7708 u104 104) u116 116),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2361,Z3491⟩,⟨⟨(R u74 Z603 74),Z7022,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1504,(R u121 Z2519 121),Z3862⟩,⟨⟨Z761,(R Z7349 u116 116),Z761,Z761⟩,(R (R Z1733 u36 36) u38 38),(R u56 (R u54 Z2861 54) 56),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z993,Z7503,Z993,Z993⟩,(R u121 Z2096 121),(R u121 Z3150 121),Z6062⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z6694 u116 116),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7755 u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2381,Z3614⟩,⟨⟨Z671,Z7081,Z671,Z671⟩,Z1547,(R Z2592 u118 118),Z4600⟩,⟨⟨(R Z798 u8 8),(R Z7384 u116 116),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1791,(R u121 Z2931 121),Z4906⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z7531 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u74 Z2163 74),(R Z3210 u118 118),Z6162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6454,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,Z7646,Z1132,Z1132⟩,(R u44 Z2236 44),Z3302⟩,⟨⟨(R u74 Z488 74),Z6944,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1389 91),(R Z7810 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 Z2436 44),Z3690⟩,⟨⟨Z707,(R Z7141 u116 116),Z707,Z707⟩,Z1614,(R u101 (R u85 Z2742 85) 101),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z883,Z7434,Z883,Z883⟩,(R u101 Z1896 101),(R u121 Z2976 121),Z5176⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6501 u104 104),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 Z1186 85),(R Z7678 u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u101 Z2320 101),Z3384⟩,⟨⟨(R u91 Z548 91),(R Z6997 u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1447,(R u44 Z2454 44),Z3757⟩,⟨⟨Z732,Z7310,Z732,Z732⟩,Z1654,(R u56 Z2813 56),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7464 u104 104) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1972 37),(R (R Z3099 u108 108) u116 116),Z5750⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6609 u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1232,Z7721,Z1232,Z1232⟩,Z2367,Z3550⟩,⟨⟨Z621,Z7029,Z621,Z621⟩,Z1524,Z2541,Z3880⟩,⟨⟨Z766,Z7356,Z766,Z766⟩,Z1749,(R u56 Z2865 56),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨(R u68 Z1018 68),Z7510,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u121 Z2109 121),(R u54 Z3175 54),Z6078⟩⟩,⟨⟨⟨(R Z322 u8 8),Z6712,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1330 u10 10),(R Z7765 u116 116),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2404,Z3632⟩,⟨⟨Z679,(R Z7087 u104 104),Z679,Z679⟩,Z1552,Z2616,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R Z7393 u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1813,(R u121 Z2935 121),Z5021⟩,⟨⟨Z1095,(R Z7540 u104 104),Z1095,Z1095⟩,(R u44 Z2175 44),Z3236,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u118 118),Z7654,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2276,(R Z3312 u120 120)⟩,⟨⟨(R u74 Z497 74),Z6957,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1395 27),(R Z7833 u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 Z2440 44),Z3726⟩,⟨⟨Z711,(R Z7150 u104 104),Z711,Z711⟩,Z1628,(R u56 (R u54 Z2755 54) 56),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z913,Z7442,Z913,Z913⟩,(R u101 Z1936 101),(R u121 Z2980 121),Z5473⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1190 85),(R Z7689 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2330,Z3441⟩,⟨⟨(R u91 Z557 91),Z7003,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u85 Z1481 85),Z2477,Z3813⟩,⟨⟨Z752,Z7318,Z752,Z752⟩,(R u37 (R u1 Z1666 1) 37),Z2850,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z7475 u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1996 101),(R u57 Z3106 57),Z5793⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6614 u104 104) u116 116),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7737 u116 116),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2372,Z3574⟩,⟨⟨Z644,Z7068,Z644,Z644⟩,Z1532,Z2557,Z3886⟩,⟨⟨Z772,(R Z7362 u104 104),Z772,Z772⟩,(R Z1761 u66 66),(R u56 (R u54 Z2872 54) 56),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R u68 Z1029 68),Z7516,(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u44 Z2128 44),Z3188,Z6094⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z6897 u116 116),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u74 Z1350 74),(R Z7774 u104 104),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2412,Z3639⟩,⟨⟨Z686,Z7109,Z686,Z686⟩,(R u27 Z1566 27),(R Z2642 u116 116),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7401,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u68 Z1848 68),(R u121 Z2939 121),Z5033⟩,⟨⟨(R u54 Z1110 54),(R Z7545 u104 104),(R u54 Z1110 54),(R u54 Z1110 54)⟩,(R Z2217 u108 108),Z3257,Z6302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6358,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u54 Z1115 54),(R Z7562 u116 116),(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R u44 Z2224 44),(R u56 Z3269 56)⟩,⟨⟨Z406,Z6926,Z406,Z406⟩,⟨(R u91 Z1379 91),(R Z7792 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2429,Z3647⟩,⟨⟨Z700,Z7122,Z700,Z700⟩,(R u91 Z1585 91),(R u56 Z2665 56),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z830,Z7410,Z830,Z830⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2944 121),(R Z5092 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1176 85),(R Z7662 u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2304 101),Z3372⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z6977,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1423 91),(R Z7844 u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2447 44),Z3747⟩,⟨⟨(R u74 Z716 74),(R Z7168 u116 116),(R u74 Z716 74),(R u74 Z716 74)⟩,Z1647,(R u56 (R u54 Z2764 54) 56),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z924,(R Z7449 u116 116),Z924,Z924⟩,(R u37 Z1959 37),(R u57 (R u27 Z3014 27) 57),Z5567⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z6553 u116 116),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u56 Z1205 56),(R Z7701 u116 116),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R Z2354 u38 38),Z3470⟩,⟨⟨(R u74 (R u68 Z593 68) 74),(R (R Z7012 u104 104) u116 116),(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,Z1496,(R u57 Z2490 57),Z3837⟩,⟨⟨Z758,Z7341,Z758,Z758⟩,(R u101 (R u65 Z1703 65) 101),(R Z2857 u120 120),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R Z7485 u116 116),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2009 u104 104),(R u121 Z3142 121),Z6030⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z6628 u104 104),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7746 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2378,Z3603⟩,⟨⟨(R Z668 u69 69),Z7077,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1543,(R (R Z2589 u116 116) u118 118),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z7373 u104 104) u116 116),Z777,Z777⟩,(R Z1787 u36 36),(R u57 Z2915 57),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R u85 Z1073 85),Z7526,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2160,(R Z3206 u118 118),(R Z6139 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6386 u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1126 85),Z7641,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u44 Z2230 44),(R u56 Z3282 56)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6938 u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1385 91),(R Z7806 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2433,Z3665⟩,⟨⟨(R u74 Z704 74),Z7132,(R u74 Z704 74),(R u74 Z704 74)⟩,(R u91 Z1596 91),(R u54 (R u37 Z2708 37) 54),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z7428,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1892 101),(R u121 Z2973 121),Z5140⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6486,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1182,Z7673,Z1182,Z1182⟩,(R u101 Z2313 101),Z3378⟩,⟨⟨(R u91 Z541 91),(R Z6988 u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1428 91),Z2451,Z3753⟩,⟨⟨Z726,(R Z7303 u116 116),Z726,Z726⟩,Z1651,Z2806,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R Z933 u66 66),Z7459,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u37 Z1969 37),(R u121 (R u91 Z3041 91) 121),Z5656⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R Z6572 u104 104),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u56 Z1219 56),(R Z7710 u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2362,Z3495⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R Z7023 u116 116),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,Z1505,(R u121 Z2523 121),Z3866⟩,⟨⟨Z763,Z7351,Z763,Z763⟩,(R (R Z1734 u36 36) u38 38),(R u56 (R u54 Z2862 54) 56),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1002,(R Z7504 u104 104),Z1002,Z1002⟩,(R u121 Z2100 121),Z3158,Z6068⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6696 u116 116),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1307,(R Z7759 u116 116),Z1307,Z1307⟩,Z2382,Z3615⟩,⟨⟨Z673,Z7083,Z673,Z673⟩,Z1548,(R (R Z2593 u116 116) u118 118),Z4621⟩,⟨⟨(R Z799 u8 8),Z7386,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1799,(R u121 Z2932 121),Z4910⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z7534,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2164 u108 108),Z3211,Z6238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6457,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1133,(R Z7648 u116 116),Z1133,Z1133⟩,(R u44 Z2239 44),Z3303⟩,⟨⟨(R u74 Z491 74),Z6947,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1390 91),(R Z7811 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2437,Z3691⟩,⟨⟨(R u74 Z708 74),(R Z7146 u104 104),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1618,(R u101 (R u85 Z2745 85) 101),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z906,(R Z7436 u104 104),Z906,Z906⟩,(R u101 Z1898 101),(R u121 Z2977 121),Z5215⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6502 u104 104),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u85 Z1187 85),Z7680,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u101 Z2322 101),Z3385⟩,⟨⟨(R u91 Z550 91),Z6999,(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1469 u21 21),Z2464,Z3773⟩,⟨⟨Z733,(R Z7312 u104 104),Z733,Z733⟩,Z1656,Z2817,(R (R Z4830 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R Z7466 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1973 37),(R Z3100 u116 116),(R Z5774 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6610 u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1248 u72 72),(R Z7728 u116 116),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2368,Z3563⟩,⟨⟨Z639,(R Z7032 u116 116),Z639,Z639⟩,Z1526,(R u54 Z2552 54),Z3881⟩,⟨⟨Z768,Z7357,Z768,Z768⟩,Z1750,(R u56 Z2866 56),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R u68 Z1021 68),Z7512,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z2112,(R u54 Z3176 54),Z6082⟩⟩,⟨⟨⟨(R Z323 u8 8),Z6887,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1344,(R Z7770 u104 104),Z1344,Z1344⟩,Z2406,Z3633⟩,⟨⟨Z680,(R Z7091 u116 116),Z680,Z680⟩,Z1553,Z2632,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z804,(R Z7394 u116 116),Z804,Z804⟩,Z1814,(R u121 Z2936 121),Z5022⟩,⟨⟨Z1107,(R Z7541 u104 104),Z1107,Z1107⟩,(R u44 Z2179 44),Z3245,(R Z6262 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6461 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z7656 u116 116),Z1148,Z1148⟩,(R u37 Z2278 37),(R Z3314 u120 120)⟩,⟨⟨(R u74 Z498 74),Z6972,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1398 27),Z7835,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u44 Z2441 44),Z3742⟩,⟨⟨Z712,(R Z7151 u104 104),Z712,Z712⟩,Z1640,(R u56 (R u54 Z2757 54) 56),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z914,Z7444,Z914,Z914⟩,(R u101 Z1938 101),(R u121 Z2981 121),Z5481⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6520 u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z7691,Z1193,Z1193⟩,Z2348,Z3443⟩,⟨⟨(R u91 Z558 91),(R Z7005 u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1482 85),(R (R Z2482 u104 104) u108 108),Z3816⟩,⟨⟨Z753,Z7333,Z753,Z753⟩,(R u37 (R u1 Z1672 1) 37),(R Z2853 u120 120),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7477,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1997 101),(R u57 Z3118 57),Z5799⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6616 u104 104) u116 116),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7739,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2374,Z3575⟩,⟨⟨Z656,Z7070,Z656,Z656⟩,Z1533,(R u54 Z2560 54),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z773,(R Z7366 u116 116),Z773,Z773⟩,(R Z1762 u66 66),(R u56 (R u54 Z2873 54) 56),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u68 Z1032 68),(R Z7518 u116 116),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u44 Z2129 44),Z3196,Z6095⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z6899,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u74 Z1352 74),(R Z7775 u104 104),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2414,Z3641⟩,⟨⟨Z687,(R Z7110 u104 104),Z687,Z687⟩,(R u27 Z1571 27),(R Z2644 u116 116),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z826,(R Z7403 u104 104),Z826,Z826⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),(R u121 Z2940 121),Z5039⟩,⟨⟨(R u54 Z1111 54),(R Z7553 u116 116),(R u54 Z1111 54),(R u54 Z1111 54)⟩,(R Z2219 u108 108),Z3258,(R Z6318 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6366,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1122 85),(R Z7563 u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u44 Z2226 44),(R u56 Z3273 56)⟩,⟨⟨(R u1 Z424 1),Z6927,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1381 91),(R Z7793 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2430,Z3651⟩,⟨⟨Z701,(R Z7124 u116 116),Z701,Z701⟩,(R u91 Z1590 91),Z2700,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7424,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1889 101),(R u121 Z2945 121),Z5096⟩⟩,⟨⟨⟨Z88,Z6474,Z88,Z88⟩,⟨(R u85 Z1177 85),(R (R Z7663 u104 104) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2307 101),Z3373⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z6978 u116 116),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1424 91),(R Z7845 u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2448 44),Z3749⟩,⟨⟨Z717,(R Z7169 u116 116),Z717,Z717⟩,Z1648,(R u56 (R u54 Z2766 54) 56),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z927,Z7451,Z927,Z927⟩,(R u37 Z1960 37),(R u121 (R u91 Z3029 91) 121),Z5591⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z6555 u116 116),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u56 Z1208 56),(R Z7706 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R Z2355 u38 38),Z3472⟩,⟨⟨(R u68 Z596 68),(R Z7014 u104 104),(R u68 Z596 68),(R u68 Z596 68)⟩,Z1500,Z2511,Z3854⟩,⟨⟨Z759,Z7343,Z759,Z759⟩,(R u101 (R u65 Z1704 65) 101),Z2858,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z985,Z7501,Z985,Z985⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z3143 121),Z6038⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z6676 u116 116),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7747 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2379,Z3604⟩,⟨⟨(R Z669 u69 69),(R Z7078 u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,(R (R Z2590 u116 116) u118 118),Z4163⟩,⟨⟨Z778,(R Z7375 u104 104),Z778,Z778⟩,(R Z1788 u36 36),(R u57 Z2929 57),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u85 Z1079 85),(R Z7527 u116 116),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u74 Z2161 74),(R Z3208 u118 118),(R Z6140 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6388 u116 116),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1127 85),Z7643,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u44 Z2233 44),Z3294⟩,⟨⟨(R u65 Z443 65),Z6940,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R Z7807 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2434,Z3670⟩,⟨⟨Z705,(R Z7133 u116 116),Z705,Z705⟩,(R u91 Z1598 91),(R u101 Z2738 101),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),(R Z7430 u116 116),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u101 Z1894 101),(R u121 Z2974 121),Z5145⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6488,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1183,(R Z7674 u116 116),Z1183,Z1183⟩,(R u101 Z2316 101),Z3380⟩,⟨⟨(R u91 Z544 91),Z6990,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1429 91),(R u44 Z2452 44),Z3754⟩,⟨⟨Z728,Z7308,Z728,Z728⟩,Z1652,(R u56 Z2807 56),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R Z934 u66 66),(R Z7462 u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u37 Z1970 37),(R u44 Z3069 44),Z5691⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),(R Z6606 u104 104),(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R Z1222 u8 8),(R Z7711 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2365,Z3512⟩,⟨⟨(R u68 Z608 68),Z7025,(R u68 Z608 68),(R u68 Z608 68)⟩,Z1507,(R u121 Z2529 121),Z3868⟩,⟨⟨Z764,Z7353,Z764,Z764⟩,(R (R Z1735 u36 36) u38 38),(R u56 (R u54 Z2863 54) 56),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨Z1004,Z7507,Z1004,Z1004⟩,(R u121 Z2102 121),(R u54 Z3172 54),(R Z6070 u104 104)⟩⟩,⟨⟨⟨Z300,(R Z6700 u116 116),Z300,Z300⟩,⟨Z1325,Z7761,Z1325,Z1325⟩,Z2389,Z3616⟩,⟨⟨Z674,Z7084,Z674,Z674⟩,Z1549,Z2594,Z4688⟩,⟨⟨Z800,(R Z7388 u116 116),Z800,Z800⟩,Z1811,(R u121 Z2933 121),Z4958⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z7535 u116 116),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2170,Z3232,Z6246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6458,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1135,Z7650,Z1135,Z1135⟩,(R u44 Z2242 44),Z3306⟩,⟨⟨(R u74 Z492 74),(R Z6951 u104 104),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1392 91),(R (R Z7813 u104 104) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2438,Z3696⟩,⟨⟨(R u74 Z709 74),(R Z7147 u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1620,(R u101 (R u85 Z2746 85) 101),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z908,Z7438,Z908,Z908⟩,(R u101 Z1901 101),(R u121 Z2978 121),Z5216⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6503 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1188 85),(R Z7683 u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2325,Z3386⟩,⟨⟨(R u91 Z554 91),Z7000,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1475 85),Z2465,Z3787⟩,⟨⟨Z739,Z7314,Z739,Z739⟩,Z1657,Z2819,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z7467 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1974 37),(R (R Z3102 u108 108) u116 116),(R Z5776 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6611 u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1249 u120 120),(R Z7729 u116 116),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2369,Z3564⟩,⟨⟨Z640,(R Z7033 u116 116),Z640,Z640⟩,Z1527,(R u54 Z2553 54),Z3882⟩,⟨⟨Z770,(R Z7358 u116 116),Z770,Z770⟩,Z1752,(R u56 (R u54 Z2870 54) 56),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z1026,Z7513,Z1026,Z1026⟩,Z2117,(R u54 Z3178 54),(R Z6085 u116 116)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z6889,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1345 74),(R Z7771 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2407,Z3635⟩,⟨⟨Z681,Z7093,Z681,Z681⟩,(R u27 Z1554 27),Z2639,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z810,Z7399,Z810,Z810⟩,Z1815,(R u121 Z2937 121),Z5026⟩,⟨⟨(R u54 Z1108 54),(R (R Z7542 u104 104) u116 116),(R u54 Z1108 54),(R u54 Z1108 54)⟩,Z2207,Z3246,(R Z6264 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z6462 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1158,Z7658,Z1158,Z1158⟩,(R u37 Z2285 37),(R Z3315 u120 120)⟩,⟨⟨(R u74 Z501 74),Z6973,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1403 27),Z7836,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 Z2442 44),Z3743⟩,⟨⟨Z713,(R Z7159 u116 116),Z713,Z713⟩,Z1641,(R u54 Z2758 54),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z916,(R Z7445 u104 104),Z916,Z916⟩,(R u101 Z1940 101),(R u121 Z2982 121),Z5488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6534,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R Z7693 u116 116),Z1194,Z1194⟩,(R Z2350 u38 38),Z3446⟩,⟨⟨Z560,Z7007,Z560,Z560⟩,Z1483,(R (R Z2483 u104 104) u108 108),Z3823⟩,⟨⟨Z754,Z7334,Z754,Z754⟩,(R u37 (R u1 Z1678 1) 37),(R Z2854 u120 120),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z7479 u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1998 101),(R u121 Z3132 121),Z5818⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z6621 u104 104),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7742 u104 104),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2375,Z3589⟩,⟨⟨Z660,Z7072,Z660,Z660⟩,Z1534,Z2577,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z774,Z7368,Z774,Z774⟩,(R Z1763 u66 66),(R u56 (R u54 Z2874 54) 56),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z7522,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2148,Z3197,Z6122⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z6918,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1355,(R Z7783 u116 116),Z1355,Z1355⟩,Z2415,Z3642⟩,⟨⟨Z691,(R Z7114 u116 116),Z691,Z691⟩,(R u27 Z1572 27),(R Z2645 u116 116),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z7405,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1879 37),(R u121 Z2941 121),Z5058⟩,⟨⟨Z1112,Z7555,Z1112,Z1112⟩,(R Z2220 u108 108),Z3260,(R Z6320 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6370 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1123 85),(R Z7635 u104 104),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u44 Z2227 44),Z3277⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6928 u116 116),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1383 91),(R Z7803 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2431,Z3661⟩,⟨⟨(R u74 Z702 74),(R Z7129 u104 104),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u91 Z1591 91),(R u54 (R u37 Z2703 37) 54),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z7425,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1890 101),(R u57 Z2950 57),Z5099⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6478 u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1178 85),(R Z7665 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u101 Z2310 101),Z3375⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6980,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,(R u91 Z1425 91),Z2449,Z3750⟩,⟨⟨Z721,Z7297,Z721,Z721⟩,Z1649,(R u56 (R u54 Z2768 54) 56),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R Z930 u66 66),(R Z7453 u104 104),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u37 Z1961 37),(R u121 (R u91 Z3038 91) 121),Z5601⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z6562,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u56 Z1210 56),(R Z7707 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2358,Z3475⟩,⟨⟨(R u74 (R u68 Z602 68) 74),(R Z7015 u104 104),(R u74 (R u68 Z602 68) 74),(R u74 (R u68 Z602 68) 74)⟩,Z1501,(R u121 Z2516 121),Z3861⟩,⟨⟨Z760,(R Z7345 u104 104),Z760,Z760⟩,Z1712,(R u56 (R u54 Z2860 54) 56),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z989,Z7502,Z989,Z989⟩,(R u121 Z2093 121),(R u121 Z3144 121),Z6054⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z6693 u116 116),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7754,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2380,Z3613⟩,⟨⟨(R Z670 u69 69),Z7080,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1546,(R Z2591 u116 116),(R Z4560 u36 36)⟩,⟨⟨Z780,(R Z7376 u104 104),Z780,Z780⟩,(R Z1789 u36 36),(R u121 Z2930 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z7529,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u74 Z2162 74),(R Z3209 u118 118),(R Z6156 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6450,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1129 85),(R Z7644 u104 104),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u44 Z2235 44),Z3297⟩,⟨⟨(R u74 Z486 74),(R Z6942 u116 116),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1388 91),(R (R Z7808 u104 104) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2435,Z3689⟩,⟨⟨Z706,(R Z7137 u104 104),Z706,Z706⟩,Z1606,(R u101 Z2740 101),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z7432,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1895 101),(R u121 Z2975 121),Z5146⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6490,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1184,Z7676,Z1184,Z1184⟩,(R u101 Z2317 101),Z3382⟩,⟨⟨(R u91 Z546 91),(R Z6993 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1430 91),(R u44 Z2453 44),Z3756⟩,⟨⟨Z729,Z7309,Z729,Z729⟩,Z1653,(R u56 Z2808 56),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z935 u66 66),(R Z7463 u104 104),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u37 Z1971 37),Z3074,Z5736⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R Z6608 u104 104),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1228,(R Z7719 u116 116),Z1228,Z1228⟩,Z2366,Z3539⟩,⟨⟨Z618,(R Z7027 u116 116),Z618,Z618⟩,Z1513,Z2537,Z3875⟩,⟨⟨Z765,(R Z7354 u104 104),Z765,Z765⟩,(R Z1737 u38 38),(R u56 Z2864 56),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1015 u4 4),(R Z7508 u116 116),(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u121 Z2106 121),Z3174,(R Z6072 u104 104)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z6710,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1329,(R Z7764 u116 116),Z1329,Z1329⟩,Z2403,Z3620⟩,⟨⟨Z675,Z7085,Z675,Z675⟩,Z1550,Z2600,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),Z7390,(R Z801 u8 8),(R Z801 u8 8)⟩,Z1812,(R u121 Z2934 121),(R Z5018 u36 36)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z7537,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u44 Z2172 44),Z3233,Z6250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6459,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R Z7652 u104 104),Z1138,Z1138⟩,(R u44 (R Z2245 u36 36) 44),(R Z3311 u120 120)⟩,⟨⟨(R u74 Z495 74),(R Z6955 u116 116),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1393 91),(R (R Z7814 u104 104) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2439,Z3725⟩,⟨⟨(R u74 Z710 74),(R (R Z7148 u104 104) u116 116),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1622,(R u56 (R u54 Z2754 54) 56),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z911,(R Z7440 u116 116),Z911,Z911⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121),(R Z5270 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6504 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1189 85),(R Z7684 u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2329,Z3390⟩,⟨⟨(R u91 Z555 91),(R Z7001 u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1476,Z2471,Z3811⟩,⟨⟨Z751,(R Z7316 u116 116),Z751,Z751⟩,Z1658,Z2821,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z7474,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1995 101),(R (R Z3103 u108 108) u116 116),Z5789⟩⟩,⟨⟨⟨Z247,(R Z6612 u104 104),Z247,Z247⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z7733 u104 104),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2371,Z3566⟩,⟨⟨Z642,(R Z7060 u104 104),Z642,Z642⟩,Z1531,(R u54 Z2554 54),Z3883⟩,⟨⟨Z771,Z7360,Z771,Z771⟩,(R Z1760 u66 66),(R u56 (R u54 Z2871 54) 56),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u68 Z1027 68),(R Z7514 u104 104),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u44 Z2118 44),Z3187,(R Z6087 u116 116)⟩⟩,⟨⟨⟨Z326,(R Z6893 u104 104),Z326,Z326⟩,⟨(R u74 Z1347 74),(R (R Z7772 u104 104) u116 116),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2408,Z3637⟩,⟨⟨Z685,Z7108,Z685,Z685⟩,(R u27 Z1564 27),(R Z2641 u116 116),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7400,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1817,(R u121 Z2938 121),Z5029⟩,⟨⟨Z1109,(R Z7544 u104 104),Z1109,Z1109⟩,Z2214,Z3247,Z6270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6463 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1170 u21 21),Z7659,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z2291 37),(R Z3316 u120 120)⟩,⟨⟨(R u74 Z504 74),(R Z6974 u104 104),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1421 91),(R Z7838 u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2444,Z3745⟩,⟨⟨(R u74 Z714 74),(R Z7163 u116 116),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1642,(R u54 Z2760 54),(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z918,Z7447,Z918,Z918⟩,(R (R Z1957 u104 104) u118 118),(R u57 (R u27 Z3003 27) 57),Z5559⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z6538 u104 104),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1199,Z7695,Z1199,Z1199⟩,(R Z2351 u38 38),Z3449⟩,⟨⟨Z565,(R Z7010 u104 104),Z565,Z565⟩,(R u85 Z1487 85),(R (R Z2486 u104 104) u108 108),Z3830⟩,⟨⟨Z755,(R Z7335 u104 104),Z755,Z755⟩,(R u101 (R u65 Z1692 65) 101),(R Z2855 u120 120),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z979 91),Z7481,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1999 101),(R u121 Z3136 121),Z5820⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6622 u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7743 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2376,Z3593⟩,⟨⟨(R Z665 u69 69),(R Z7074 u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1540,Z2587,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z775,(R Z7371 u104 104),Z775,Z775⟩,Z1765,(R u56 (R u54 Z2875 54) 56),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u85 Z1069 85),(R Z7523 u104 104),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u74 Z2150 74),Z3200,(R Z6137 u104 104)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z6920,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),(R Z7787 u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2418,Z3644⟩,⟨⟨(R u74 Z698 74),Z7116,(R u74 Z698 74),(R u74 Z698 74)⟩,(R u91 Z1580 91),(R u56 Z2648 56),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R Z7407 u116 116),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1880 37),(R u121 Z2942 121),Z5067⟩,⟨⟨(R u54 Z1113 54),(R Z7557 u116 116),(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R Z2221 u108 108),Z3264,(R Z6334 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21837 ok21837)
