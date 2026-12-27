import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s37479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 1044949469739221028) (lf 57349)) (node (lf 1044936279962468488) (lf 1135014320964337722) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738501) (lf 1062947927477813256) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803241) (lf 6493947545257412608012) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 106507) (lf 3162439) (lf 140753327095916) (lf 106507)) (node (lf 516119) (lf 131956429316192) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 135802839924772) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 8117504218126684389388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910025) (lf 3539321) (lf 8560280150977884684358) (lf 1677910025)) (node (lf 68723839311901) (lf 1117024659453181980) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976408625308) (lf 1112511166905303108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 113643749955258445950943288) (lf 7305757407988951777294) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966841503) (lf 1026907585788018718) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 1117024661869101120) (lf 1728707) (lf 1728707)) (node (lf 59930430971941) (lf 1071931485487136776) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358985951) (lf 7231970438291049119770) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1138823) (lf 3195163) (lf 108863462883376) (lf 1138823)) (node (lf 34637904994319) (lf 1135014321366990912) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731087) (lf 882782500765073420) (lf 7449731087) (lf 7449731087)) (node (lf 16040943843) (lf 936825693676011532) (lf 16040943843) (lf 16040943843))) (node (node (lf 11745353871) (lf 3342673) (lf 8560181059691454447664) (lf 11745353871)) (node (lf 1368215) (lf 1117019164512288870) (lf 1368215) (lf 1368215)) (node (lf 8120967255) (lf 140754065293348) (lf 8120967255) (lf 8120967255)) (node (lf 9445818463007429755056) (lf 8781695091172493295628) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 85232590957989897410068490) (lf 878287699444989976) (lf 8707863122861712195676) (lf 85232590957989897410068490)) (node (lf 1135012671898730652) (lf 131954818482216) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140202833862815) (lf 1071984262045827123) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833147) (lf 8781541969884674048014) (lf 17114833147) (lf 17114833147))) (node (node (lf 1581209) (lf 963877533915988008) (lf 1581209) (lf 1581209)) (node (lf 12027736550504854511682) (lf 136355549610104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099008066820260036) (lf 8117360100739585015816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70927023808577) (lf 8707800036183045177370) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 140750105870396) (lf 4630618117)) (node (lf 1071961176664227982) (lf 16107765771) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396580942) (lf 1153019920293822476) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135039063399416012) (lf 130851279847436) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14027202697) (lf 3375461) (lf 8781695110963702595632) (lf 14027202697)) (node (lf 12416622745) (lf 8264898033328603856920) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 14764703795) (lf 16846135515) (lf 16846135515)) (node (lf 8389599349) (lf 9529753614) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345243) (lf 1116999920173121560) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 8781280757807751200776) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419804) (lf 8781695092272004923406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154452519) (lf 1008913530592428078) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035269) (lf 1117024664016584800) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143297191) (lf 8707754990291166740488) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969537) (lf 14898937892) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 120960238452816) (lf 10134610055)) (node (lf 483379) (lf 131955624009812) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 84665818185754) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 8707709956493916209164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519273106) (lf 3309933) (lf 8191291225207982391364) (lf 954862087519273106)) (node (lf 9224227824150620029082) (lf 9297915703657241051164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 891809491229130800) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 120955809267726) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 1026927927893983260) (lf 1302559) (lf 1302559)) (node (lf 12953575613) (lf 1144046258425413678) (lf 12953575613) (lf 12953575613)) (node (lf 17248821469) (lf 6493947543058389352456) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527037) (lf 103364428267546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727649128485) (lf 1035935128759353396) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794253) (lf 1112466082901360648) (lf 1794253) (lf 1794253)) (node (lf 132506789404901) (lf 5682236762817187397644) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770504547611443392) (lf 1071960072789655588) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 90119) (lf 3162383) (lf 999920069864292388) (lf 90119)) (node (lf 3288637453) (lf 963877535526600768) (lf 3288637453) (lf 3288637453)) (node (lf 14832738445) (lf 76969236791308) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052579048063144) (lf 7674539165976971395084) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171595) (lf 3293511) (lf 8191201142220318539824) (lf 1171595)) (node (lf 93696104730989123072213014) (lf 1144037463741677664) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839052823) (lf 135803645329444) (lf 5839052823) (lf 5839052823)) (node (lf 132507057856721) (lf 8781587004781436207116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893321) (lf 3416479) (lf 8707908146763358076998) (lf 10268893321)) (node (lf 8389107741) (lf 9372080982320913285148) (lf 8389107741) (lf 8389107741)) (node (lf 69825364451415) (lf 1112503470458011718) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284712) (lf 7305793436785970806798) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140077751713934) (lf 1116999920575774750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1459212463387459588) (lf 1117009269243183188) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 107598678076773038304280612) (lf 107761266884616) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140204578824415) (lf 7305793443383040573466) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1204363) (lf 3490077) (lf 127555160834096) (lf 1204363)) (node (lf 11142112670088899641358) (lf 116561655914580) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 891789700019830796) (lf 14966972615) (lf 14966972615)) (node (lf 7315742821) (lf 1062926485121433612) (lf 7315742821) (lf 7315742821))) (node (node (lf 1171593) (lf 3195229) (lf 8191291214212866113584) (lf 1171593)) (node (lf 4362543157) (lf 136355548954691) (lf 4362543157) (lf 4362543157)) (node (lf 6510256153) (lf 16577331248) (lf 6510256153) (lf 6510256153)) (node (lf 2007267) (lf 9445804899425009385484) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 109961364463640) (lf 8781713149551467921500) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 7896161319033439420456) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 5682227753418909384712) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816747) (lf 8560226076996030562318) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008911880251736216) (lf 1026927928699289640) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 127008023060679) (lf 8265105231896812109908) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 8781442887394336833544) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 8560280126788628873242) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1155205) (lf 3309873) (lf 122058944790596) (lf 1155205)) (node (lf 35737416622121) (lf 136352864755832) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948559) (lf 16577052686) (lf 16174948559) (lf 16174948559)) (node (lf 69826438324327) (lf 7305703363693911605260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237139) (lf 3408231) (lf 8560172059089269456956) (lf 1237139)) (node (lf 16711688377) (lf 7896161310237346398232) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 15570722920) (lf 14967070875) (lf 14967070875)) (node (lf 8389566549) (lf 891790796242845710) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230797) (lf 878300893853155356) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 1144046258022760488) (lf 12819226783) (lf 12819226783)) (node (lf 8657838173) (lf 6493893499862860808200) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768221) (lf 9445804900524521013262) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11745435815) (lf 131954482987054) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747652) (lf 9372063005305799114848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 9445669789237164769288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751841) (lf 17180917796) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 130855843250256) (lf 13356032135)) (node (lf 1532083) (lf 1008923977362178134) (lf 1532083) (lf 1532083)) (node (lf 5704933445) (lf 792718204798894106) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762366017742) (lf 8191237151226128269324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 3309935) (lf 8191345268403510935620) (lf 1237015)) (node (lf 35738222026805) (lf 7084360458003596869660) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 1112503468981616688) (lf 139103322218715) (lf 139103322218715)) (node (lf 991351) (lf 130851414065166) (lf 991351) (lf 991351))) (node (node (lf 52228882882575) (lf 1134992877333479452) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559217) (lf 1144024268595511348) (lf 12953559217) (lf 12953559217)) (node (lf 7181475939) (lf 8191047997842755108872) (lf 7181475939) (lf 7181475939)) (node (lf 9445872513900345131196) (lf 122056126218266) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728186064937) (lf 1144021519816441908) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794255) (lf 9127223304) (lf 1794255) (lf 1794255)) (node (lf 136905372803303) (lf 6936615359831718608908) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 999906875724562468) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 1062971565098647588) (lf 548883)) (node (lf 7315267597) (lf 1026927930309902400) (lf 7315267597) (lf 7315267597)) (node (lf 6376005711) (lf 9395658764) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 8707556834106585333772) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 3244363) (lf 8117450194722365145136) (lf 918820095354028164)) (node (lf 1515671) (lf 131956697751652) (lf 1515671) (lf 1515671)) (node (lf 1108007568553951430) (lf 122052099334180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507057660081) (lf 8707854071681992327180) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393353) (lf 3408255) (lf 8781641085360360095824) (lf 12416393353)) (node (lf 139100906021045) (lf 1135039058096914462) (lf 139100906021045) (lf 139100906021045)) (node (lf 105784551419033653416149022) (lf 1112516665268830288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153058410315186360) (lf 8560172033800502018062) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15100797081) (lf 878300894658461736) (lf 15100797081) (lf 15100797081)) (node (lf 125907571875973) (lf 1117015866312949856) (lf 125907571875973) (lf 125907571875973)) (node (lf 134706081112293) (lf 122054918258696) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099733975230) (lf 8191246166121964421146) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3309861) (lf 107764756545596) (lf 1597587)) (node (lf 131403519221903) (lf 123158725222496) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 990868890009886732) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091627) (lf 103363488743436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1712271) (lf 3162463) (lf 8191345257408394657840) (lf 1712271)) (node (lf 4362543145) (lf 139654083993726) (lf 4362543145) (lf 4362543145)) (node (lf 1549304248956272664) (lf 16577429564) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023635) (lf 6936669404126758780942) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069837) (lf 963877532842246168) (lf 9445795942803289505896) (lf 51129237069837)) (node (lf 4228341807) (lf 9298113868637915480104) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 6936606350433440595976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9372081034554964132026) (lf 8707854072781503954958) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528088969251) (lf 1116985075893731368) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486430125394151096454) (lf 1080987070233313366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 7305793433487435923464) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 14167680482238152835136) (lf 8707908122574102265882) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 140750642741316) (lf 1006706695)) (node (lf 11879702697) (lf 139651399532611) (lf 11879702697) (lf 11879702697)) (node (lf 16175079633) (lf 891811142040076302) (lf 16175079633) (lf 16175079633)) (node (lf 13503584176538450182222) (lf 8560081960708442816524) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14161240211) (lf 3539303) (lf 8560280145480326545468) (lf 14161240211)) (node (lf 1531963) (lf 9150548914451132366872) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 15839158380) (lf 1810525) (lf 1810525)) (node (lf 7852433461) (lf 1062927584633061390) (lf 7852433461) (lf 7852433461))) (node (node (lf 1810589) (lf 109964250284060) (lf 1810589) (lf 1810589)) (node (lf 70922862567473) (lf 1080969475362652206) (lf 70922862567473) (lf 70922862567473)) (node (lf 123710025212113) (lf 8117206978352254140424) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105067049149) (lf 882790193923653658) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745419399) (lf 878304193998700596) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249747592) (lf 1117024664419237990) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 57731273498665) (lf 9445723832432693313544) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956250849) (lf 990888681219162148) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972292462395396) (lf 3522881) (lf 129757136912476) (lf 1188972292462395396)) (node (lf 11363464596172608782372) (lf 131955758227542) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 121510330785989) (lf 974884) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762097385646) (lf 9445615748240659480588) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838659603) (lf 3424627) (lf 9445723865418042146884) (lf 5838659603)) (node (lf 68723570860085) (lf 1080969474154692636) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 1112516663121346608) (lf 139103322218701) (lf 139103322218701)) (node (lf 2040055) (lf 7305703364793423233038) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 878294296917508126) (lf 10671579287) (lf 10671579287)) (node (lf 17248559281) (lf 1080987068354265146) (lf 17248559281) (lf 17248559281)) (node (lf 15369789603) (lf 846751500763168776) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 7231916395095520575514) (lf 2089087) (lf 2089087))) (node (node (lf 89464347826474012186542088) (lf 1008908580441292858) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925315) (lf 1112485874110955528) (lf 1925315) (lf 1925315)) (node (lf 136904835915945) (lf 8117206980551277395980) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 936857579513495588) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1153051255569743908) (lf 1138821)) (node (lf 7315365901) (lf 1116998270033264704) (lf 7315365901) (lf 7315365901)) (node (lf 7449731143) (lf 1112485874379390988) (lf 7449731143) (lf 7449731143)) (node (lf 13355992209000642732130) (lf 792710503452672012) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 9961593097067773902854) (lf 3211601) (lf 8781532981377116962864) (lf 9961593097067773902854)) (node (lf 1466519) (lf 1135032463510175844) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 135805524607012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818464107210014928) (lf 8707863078881247084556) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 32437673631771) (lf 3277185) (lf 8781650092559614853200) (lf 32437673631771)) (node (lf 139100905971869) (lf 1080969474959999016) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862875) (lf 1112518865231642718) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615675) (lf 8117459183229922230286) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953297049) (lf 109962437615656) (lf 12953297049) (lf 12953297049)) (node (lf 8412634141899923931268) (lf 131956697792612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 140746616209416) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841401) (lf 9445624763136495632410) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 872488965) (lf 3522857) (lf 122058407919676) (lf 872488965)) (node (lf 1071961176731410598) (lf 125357748158531) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 1044912086343639052) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590605) (lf 120955675049996) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1712269) (lf 3408225) (lf 8560289146082511536176) (lf 1712269)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 6241869851) (lf 16577511494) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 8191048001141289992206) (lf 1859763) (lf 1859763))) (node (node (lf 10478164998020038606860) (lf 1026927927625547800) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 8486511172588747358248) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 8117197971152999383048) (lf 1843297) (lf 1843297)) (node (lf 70926889492573) (lf 8707863079980758712334) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528894308389) (lf 878300895061114926) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147973) (lf 1080990368768245846) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 8781532959386884407304) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 13153894436) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 127556637229126) (lf 4764852231)) (node (lf 16174817457) (lf 1008922877850550356) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 1044933529370951694) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735787) (lf 7231970430594467725324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670937) (lf 3391851) (lf 8117459212916736180292) (lf 14295670937)) (node (lf 105016045559963) (lf 1144046256949018648) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 17180917811) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 103363622961166) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861581) (lf 963877533110681628) (lf 12684861581) (lf 12684861581)) (node (lf 11806492703664705601592) (lf 1080981569990737966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321425) (lf 8781289765007005958152) (lf 15101321425) (lf 15101321425)) (node (lf 141304224653533) (lf 1062934181702828058) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1384489) (lf 963877534721294388) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 135798813253640) (lf 876635) (lf 876635)) (node (lf 1621353597059760168) (lf 8707908112678497615880) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770506747171700960) (lf 882808885621522468) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13490135177) (lf 3227973) (lf 129757271130206) (lf 13490135177)) (node (lf 12685090997) (lf 1026943873429831776) (lf 12685090997) (lf 12685090997)) (node (lf 14832804037) (lf 103358119960612) (lf 14832804037) (lf 14832804037)) (node (lf 132507192107217) (lf 8560181039900245147660) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642899) (lf 3375481) (lf 8117504250012521594950) (lf 14429642899)) (node (lf 4362575925) (lf 1080987066340999196) (lf 4362575925) (lf 4362575925)) (node (lf 8265136760400524181660) (lf 891820490371940420) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2039929) (lf 8560081961807954444302) (lf 2039929) (lf 2039929))) (node (node (lf 10671546511) (lf 109964250300446) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 1117002671636545600) (lf 680003) (lf 680003)) (node (lf 8634112179769926238370) (lf 990866690986508296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023595583) (lf 8191147086930162090010) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 128105521160329) (lf 131954483085370) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478226382986) (lf 990866690986631176) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835899593) (lf 8781289767206029213708) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227913) (lf 1071965570347876388) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 1062963868517138468) (lf 90117)) (node (lf 8560118009301034123400) (lf 1144021520219095098) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480325) (lf 1112518859460280328) (lf 15906480325) (lf 15906480325)) (node (lf 132506789159081) (lf 6936669403027247153164) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 122891) (lf 3211591) (lf 7231970450385677025328) (lf 122891)) (node (lf 974911) (lf 1117015862219309152) (lf 974911) (lf 974911)) (node (lf 5839151175) (lf 108863664209956) (lf 5839151175) (lf 5839151175)) (node (lf 141303419363537) (lf 8191291194421656813580) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410057) (lf 3187075) (lf 8707854103567829532742) (lf 3825410057)) (node (lf 4094074909) (lf 1144046257217454108) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1044942877702815812) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 8117414147233648443406) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014032031887) (lf 131951999672350) (lf 105014032031887) (lf 105014032031887)) (node (lf 1859779) (lf 1135039060378615872) (lf 1859779) (lf 1859779)) (node (lf 64328477483077) (lf 1152996279987765256) (lf 64328477483077) (lf 64328477483077)) (node (lf 141304358887647) (lf 7305757414586021543962) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204359) (lf 3277083) (lf 114361021104176) (lf 1204359)) (node (lf 61026184060943) (lf 1144019867797536832) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448519) (lf 1112496869495832588) (lf 14027448519) (lf 14027448519)) (node (lf 16846282987) (lf 990868890009763852) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574514024582) (lf 3227993) (lf 8707755012281399296048) (lf 7600842271574514024582)) (node (lf 2023591) (lf 1135033563021803622) (lf 2023591) (lf 2023591)) (node (lf 6510272537) (lf 11811577904) (lf 6510272537) (lf 6510272537)) (node (lf 111830139851395718072385586) (lf 9445777877827245113356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 878294296514854936) (lf 8781650099156684619868) (lf 6862900449933387776138)) (node (lf 1135011022429913244) (lf 1117002670025932840) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140202699612375) (lf 1071984266676387944) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599019) (lf 9445624756539425865742) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843353) (lf 1008898684836642856) (lf 1843353) (lf 1843353)) (node (lf 12027664488512300269574) (lf 138554572865660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008067021611204) (lf 8191147077034557440008) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 70927023611969) (lf 8781587012478017601562) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630814725) (lf 3440943) (lf 108864805060676) (lf 4630814725)) (node (lf 1450033) (lf 16107765899) (lf 1450033) (lf 1450033)) (node (lf 22549364817) (lf 1153057303689166860) (lf 22549364817) (lf 22549364817)) (node (lf 1135037413930598604) (lf 140746884644876) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1712305) (lf 3391845) (lf 8781713125362212110384) (lf 1712305)) (node (lf 16711622837) (lf 1080956279746527256) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 14898937907) (lf 14832853147) (lf 14832853147)) (node (lf 8121131109) (lf 792711602964299790) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537361549) (lf 1135014318682636312) (lf 10537361549) (lf 10537361549)) (node (lf 12819325103) (lf 1080989266169593896) (lf 12819325103) (lf 12819325103)) (node (lf 8657838175) (lf 9445363544462503018504) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658419772) (lf 9445777878926756741134) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6912548903) (lf 1026916381881040942) (lf 6912548903) (lf 6912548903)) (node (lf 114912455598217) (lf 1135039062526099552) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266394310) (lf 9445624753240890982408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358904033) (lf 15570108452) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 122059750096976) (lf 11208351879)) (node (lf 417827) (lf 1117009265149542484) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 84670381588506) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 7305793435686459179020) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954862087250788484) (lf 3211631) (lf 8560226106682844512324) (lf 954862087250788484)) (node (lf 1126003273486450842) (lf 900815593455075356) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669852) (lf 1112497971423395888) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 122055320911886) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044242358287) (lf 131954482839580) (lf 17044242358287) (lf 17044242358287)) (node (lf 17248559295) (lf 7084387492795500675124) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 7305604282303086018568) (lf 17248821457) (lf 17248821457)) (node (lf 139104664395965) (lf 107762474844186) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31338833158153) (lf 131954483036212) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925325) (lf 693629112828510216) (lf 1925325) (lf 1925325)) (node (lf 136904835916005) (lf 639588115316588556) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482761497348356702400) (lf 891820483057057828) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 155655) (lf 3211535) (lf 1062970465587003428) (lf 155655)) (node (lf 7315267621) (lf 1008913531800387648) (lf 7315267621) (lf 7315267621)) (node (lf 15906480269) (lf 98415686221836) (lf 15906480269) (lf 15906480269)) (node (lf 8855486620552901755048) (lf 8117261023746805940236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269899) (lf 3342663) (lf 8707709976285125509168) (lf 1269899)) (node (lf 1515699) (lf 1035953267949748324) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 120952453488676) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057856689) (lf 9445669791436188024844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893321) (lf 3539325) (lf 8191345275000580702288) (lf 10268893321)) (node (lf 106115557187765) (lf 8264898036627138740254) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451359) (lf 1112511167039520838) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445854497302812360888) (lf 7674728318260832927758) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302685) (lf 1134993976845107230) (lf 1302685) (lf 1302685)) (node (lf 1459221259480481796) (lf 131955758268502) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307766132963) (lf 108860778528776) (lf 130307766132963) (lf 130307766132963)) (node (lf 140203773386943) (lf 7674728324857902694426) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3359007) (lf 129754184122416) (lf 1335435)) (node (lf 11142328850567662002214) (lf 117661167083606) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 1112497969007476748) (lf 16040714439) (lf 16040714439)) (node (lf 8389501035) (lf 1071933684510392332) (lf 8389501035) (lf 8389501035))) (node (node (lf 11879440521) (lf 3277149) (lf 8560226095687728234544) (lf 11879440521)) (node (lf 3825639465) (lf 136355549569144) (lf 3825639465) (lf 3825639465)) (node (lf 8120868889) (lf 12616958003) (lf 8120868889) (lf 8120868889)) (node (lf 2007251) (lf 693632410356760590) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 109964250251288) (lf 9445795936206219739228) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 8265096200508301541416) (lf 4362592303) (lf 4362592303)) (node (lf 140202699514015) (lf 630578717038575624) (lf 140202699514015) (lf 140202699514015)) (node (lf 17114816731) (lf 9445669792535699652622) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235080355) (lf 1035935127954047016) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044231) (lf 9150548947436481200212) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273252903) (lf 7231970428395444469768) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926620958785) (lf 8707854079378573721626) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 127556503011396) (lf 13221601413)) (node (lf 4362477609) (lf 136352865214584) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353737) (lf 1112485874513608718) (lf 132506252353737) (lf 132506252353737)) (node (lf 61030076833839) (lf 7674638245168773726220) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269907) (lf 3424615) (lf 8781532987974186729532) (lf 1269907)) (node (lf 12416524441) (lf 8265096191712208519192) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 15570231400) (lf 14698569883) (lf 14698569883)) (node (lf 8389566517) (lf 936826793187639310) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 878307490923020316) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 1080966176827719726) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313297) (lf 7231763262812585050120) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768189) (lf 10335059994) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15503532199) (lf 1116999921649516590) (lf 15503532199) (lf 15503532199)) (node (lf 936859236700815496) (lf 1080990369707769956) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870067985174806694) (lf 8191345235418162102280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751809) (lf 882802288551657508) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 140751448047696) (lf 7305658333200028598407)) (node (lf 1466531) (lf 1026938372113596502) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 1112485875318915098) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017710) (lf 8560172032700990390284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 3482023) (lf 8560280149878373056580) (lf 2080579607)) (node (lf 4362575931) (lf 1080962877084827676) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766869) (lf 990888681219186736) (lf 139103053766869) (lf 139103053766869)) (node (lf 1040503) (lf 140747018862606) (lf 1040503) (lf 1040503))) (node (node (lf 52231030431759) (lf 1135014318951071772) (lf 52231030431759) (lf 52231030431759)) (node (lf 141300197728433) (lf 1080987067951611956) (lf 141300197728433) (lf 141300197728433)) (node (lf 7181492323) (lf 8781343808202534502408) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345000124) (lf 127553684439066) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727649128457) (lf 864793392365174842) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925327) (lf 12013600776) (lf 1925327) (lf 1925327)) (node (lf 132506789404873) (lf 7231763265011608305676) (lf 132506789404873) (lf 132506789404873)) (node (lf 3318163) (lf 1062957271447273508) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 1071978764487606308) (lf 548899)) (node (lf 4093943821) (lf 1035935129564659776) (lf 4093943821) (lf 4093943821)) (node (lf 7449747535) (lf 12013633548) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 8781343810401557757964) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3260747) (lf 8191237171017337569328) (lf 1171471)) (node (lf 2023609) (lf 1117018061242564708) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951382) (lf 129749620252708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419314385) (lf 8781641047976964751372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416393353) (lf 3473791) (lf 9445723872015111913552) (lf 12416393353)) (node (lf 106115557138589) (lf 8264925063722461151272) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664121374) (lf 1062963873282097232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2056315) (lf 8781532962685419290638) (lf 2056315) (lf 2056315))) (node (node (lf 1581215) (lf 878304193193394216) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 1135030264822464608) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132933) (lf 127552476479496) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881518900173848766) (lf 8560181047596826542106) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597603) (lf 3375401) (lf 108864268189756) (lf 1597603)) (node (lf 131403384938639) (lf 123158724870211) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 990890333708189708) (lf 16040714383) (lf 16040714383)) (node (lf 139104127639781) (lf 107761535320076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155209) (lf 3277151) (lf 8560280138883256778800) (lf 1155209)) (node (lf 4362543129) (lf 139654084452478) (lf 4362543129) (lf 4362543129)) (node (lf 1549304248956256280) (lf 13154803780) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056419) (lf 7231817309306648477710) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 1008889888743620632) (lf 9445804952201567518828) (lf 51131384569883)) (node (lf 4228341791) (lf 8265105207707556298792) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 7231754255613330292744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2072701) (lf 8781641049076476379150) (lf 2072701) (lf 2072701))) (node (node (lf 6778298403) (lf 1116999921246863400) (lf 6778298403) (lf 6778298403)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118569510) (lf 7674728314962298044424) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 14167680481138641207360) (lf 9445795899922336022554) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 114362497499206) (lf 4764803079)) (node (lf 132503030849705) (lf 139651400097918) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609906966728) (lf 1112497969141694478) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503516619794991923246) (lf 8707655913298387664908) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12147990681) (lf 3178857) (lf 8781641074365243818044) (lf 12147990681)) (node (lf 11584834534455804051482) (lf 1080987066072563736) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725987057755) (lf 15838666860) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980582645) (lf 1071934784022020110) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861581) (lf 954848892238331932) (lf 12684861581) (lf 12684861581)) (node (lf 70922862534705) (lf 1008916279371497518) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345490653) (lf 8190993954647226564616) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719085) (lf 891797393312612378) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503581351) (lf 878307492533633076) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249731208) (lf 1135043461646352504) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500754985) (lf 8707863076682223829000) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250817) (lf 999895880608120868) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1188972293469052934) (lf 3547567) (lf 130856648556636) (lf 1188972293469052934)) (node (lf 93091568025198314593337380) (lf 1117010368419266646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 96760446189604) (lf 14832804051) (lf 14832804051)) (node (lf 9372022478413690945710) (lf 7674737324360576057356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838725143) (lf 3473779) (lf 8707863109667572662340) (lf 5838725143)) (node (lf 4094124061) (lf 131954818383900) (lf 4094124061) (lf 4094124061)) (node (lf 139103322218653) (lf 1112519961656279088) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 7674638246268285353998) (lf 2089207) (lf 2089207))) (node (node (lf 10671579279) (lf 837756401438113822) (lf 10671579279) (lf 10671579279)) (node (lf 9445602264933595545776) (lf 1135039059975962682) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772475619) (lf 882780298319003656) (lf 15772475619) (lf 15772475619)) (node (lf 70927023824991) (lf 7305703371390492999706) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 128104984289447) (lf 1008913531397734458) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 846751500763291656) (lf 1925339) (lf 1925339)) (node (lf 136905372803301) (lf 8190993956846249820172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3383707) (lf 990900775847247908) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1153052355081388068) (lf 1204357)) (node (lf 1351139265865973796) (lf 1116998268757762112) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 5302181903) (lf 846753699786547212) (lf 5302181903) (lf 5302181903)) (node (lf 16040960235) (lf 846753699786424332) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3244369) (lf 7674737344151785357360) (lf 9961593105863866925062)) (node (lf 1564839) (lf 1144039659006836836) (lf 1564839) (lf 1564839)) (node (lf 6510272597) (lf 130853897093156) (lf 6510272597) (lf 6510272597)) (node (lf 8892402629997261095088) (lf 8781650055176219508748) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85231410240267290920763402) (lf 3309953) (lf 9445732879214366670928) (lf 85231410240267290920763402)) (node (lf 864795044787683484) (lf 1008916278968844328) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140202833862871) (lf 1062977062656868403) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 8191246159524894654478) (lf 8523833435) (lf 8523833435))) (node (node (lf 1581213) (lf 109964250382376) (lf 1581213) (lf 1581213)) (node (lf 8412670170696942895236) (lf 1117018065336205412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008067021611234) (lf 7231916385199915925512) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841377) (lf 8117504225823265783834) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 127555966140476) (lf 2483101701)) (node (lf 1071953480082833550) (lf 125357748936804) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580942) (lf 1044912087350706188) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167116) (lf 122055186694156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14027202701) (lf 3514795) (lf 8707863098672456384560) (lf 14027202701)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 13959299123) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 8559982882616152113166) (lf 1728691) (lf 1728691))) (node (node (lf 1279072875734867980) (lf 1035935126880305176) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953575611) (lf 1080987067146305576) (lf 12953575611) (lf 12953575611)) (node (lf 6510338141) (lf 8190984947447971807240) (lf 6510338141) (lf 6510338141)) (node (lf 70926889492541) (lf 8781650056275731136526) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6778429477) (lf 878307492130979886) (lf 6778429477) (lf 6778429477)) (node (lf 110514274869385) (lf 1117024663345496150) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777063) (lf 8117459179931387346952) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 13288128548) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 129755660517446) (lf 4765048839)) (node (lf 1080969475564880040) (lf 1026937272601968724) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150867) (lf 1112516660839645198) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 7305757406889440149516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295670941) (lf 3441003) (lf 8781541999571487998020) (lf 14295670941)) (node (lf 138001394393243) (lf 7822176177757792567324) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 1112492473865175088) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345229) (lf 1008892087766876188) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705601584) (lf 1080987067548958766) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 17248821471) (lf 9445372551661757775880) (lf 17248821471) (lf 17248821471)) (node (lf 141304224653501) (lf 1071941381091786778) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 22542605918217) (lf 1008913530995081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063621130) (lf 630578718045208584) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13282196222757368004648) (lf 8781695088973470040072) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 9482770506747171700928) (lf 891816085010481188) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13490266249) (lf 3260741) (lf 130856782774366) (lf 13490266249)) (node (lf 16443220149) (lf 1035951072684589152) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 103362079457316) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107185) (lf 8707754992490189996044) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 3408249) (lf 8191291226307494019142) (lf 14429708439)) (node (lf 68723839311925) (lf 9150593952646429409308) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 1112497972765573188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8121131113) (lf 8707655914397899292686) (lf 8121131113) (lf 8121131113))) (node (node (lf 14966579351) (lf 963877533244899358) (lf 14966579351) (lf 14966579351)) (node (lf 811075) (lf 1144024269400817728) (lf 811075) (lf 811075)) (node (lf 1876069) (lf 999873890375467016) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 8560081968405024210970) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 828759099802173576) (lf 1116994971498381370) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432133) (lf 1044909887320383496) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 9445372553860781031436) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293449) (lf 1153030364848504868) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 1071971067906097188) (lf 155653)) (node (lf 1044936280432255112) (lf 109964250579008) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13758931085) (lf 1071955126732570632) (lf 13758931085) (lf 13758931085)) (node (lf 136904835670185) (lf 7231817308207136849932) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 221195) (lf 3227975) (lf 7305757426680649449520) (lf 221195)) (node (lf 974887) (lf 1117015865977405536) (lf 974887) (lf 974887)) (node (lf 6376054855) (lf 135802974158884) (lf 6376054855) (lf 6376054855)) (node (lf 141303419363505) (lf 8560226075896518934540) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1261038683667218440) (lf 3219847) (lf 8781641079862801956934) (lf 1261038683667218440)) (node (lf 8389107765) (lf 9298275991627431346204) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701911) (lf 1112516664463523908) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 8560136005003482988558) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218076303) (lf 131954482855966) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 1144046259633373248) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 96766150443016) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358887615) (lf 8707709964190497603610) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335431) (lf 3375389) (lf 120958090969136) (lf 1335431)) (node (lf 61026049777679) (lf 1144021520621748288) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966989007) (lf 891789696731340812) (lf 14966989007) (lf 14966989007)) (node (lf 1941613) (lf 999876089398722572) (lf 1941613) (lf 1941613))) (node (node (lf 9597722761) (lf 3277145) (lf 8781541988576371720240) (lf 9597722761)) (node (lf 2023575) (lf 1144040762276560998) (lf 2023575) (lf 2023575)) (node (lf 8120885273) (lf 12013928496) (lf 8120885273) (lf 8120885273)) (node (lf 2023669) (lf 8781713105571002810380) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 878300893584719896) (lf 9445732885811436437596) (lf 8043492070650799079562)) (node (lf 1135012671898681500) (lf 1135017068535447592) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 122610245099679) (lf 1071984262649856104) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 8117504219226196017166) (lf 16980599003) (lf 16980599003))) (node (node (lf 15101075609) (lf 1008913530189774888) (lf 15101075609) (lf 15101075609)) (node (lf 12027736546106338197510) (lf 139654084493438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 8560081958509419560968) (lf 1892455) (lf 1892455)) (node (lf 70926889590881) (lf 9445669799132769419290) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122437) (lf 3457327) (lf 114362363281476) (lf 1122437)) (node (lf 3288719401) (lf 16107765827) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 9529876494) (lf 14027448521) (lf 14027448521)) (node (lf 1135039063399366860) (lf 6936768482219049484300) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 936845489046913160) (lf 3457381) (lf 7305793462074738245692) (lf 936845489046913160)) (node (lf 12953526441) (lf 131954818351128) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 14899142750) (lf 14967070931) (lf 14967070931)) (node (lf 8121131061) (lf 846754799298052110) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684861595) (lf 711654512359882780) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 1080990365681238056) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 639585916293333000) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658288700) (lf 8781713106670514438158) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6912598055) (lf 1026927929101942830) (lf 6912598055) (lf 6912598055)) (node (lf 128106595131529) (lf 1144046261780856928) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394278) (lf 8191291192222633558024) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358904001) (lf 15838576676) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 127557308317776) (lf 13355835527)) (node (lf 417811) (lf 1117009268907638868) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 10335182874) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452495) (lf 7674728317161321299980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087519223940) (lf 3260783) (lf 8707800059272789360708) (lf 954862087519223940)) (node (lf 1126004372998078618) (lf 1080959578549895196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 936845484885434416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 127552879132686) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636696870927) (lf 1116978478823964700) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557171377) (lf 1080966177230372916) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942032) (lf 7674539163777948139528) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104127525053) (lf 108861986488346) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728185999397) (lf 1116999922052169780) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679499) (lf 98415417786376) (lf 1679499) (lf 1679499)) (node (lf 128108608659657) (lf 78074720927756) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162371) (lf 936856480001851428) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 1071977664975962148) (lf 286727)) (node (lf 4094042125) (lf 1026926277485690944) (lf 4094042125) (lf 4094042125)) (node (lf 1695823) (lf 76973800194060) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 8191048000041778364428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3162443) (lf 7305793455477668479024) (lf 1155085)) (node (lf 1564857) (lf 1035953271707844708) (lf 1564857) (lf 1564857)) (node (lf 118211661586583) (lf 120954265763876) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347153) (lf 8191345237617185357836) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253513) (lf 3359103) (lf 8560280156475442823248) (lf 1253513)) (node (lf 139101174472891) (lf 131954818400286) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 1112516664597741638) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315284664) (lf 8117450176030667472910) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302681) (lf 1144001176099864606) (lf 1302681) (lf 1302681)) (node (lf 11953940565910645915652) (lf 1035951073020133472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474425541) (lf 114358336749576) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445881521099734106334) (lf 8117450182627737239578) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3440927) (lf 130853695766576) (lf 1597579)) (node (lf 131403519221927) (lf 117661166649411) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 936847138179645452) (lf 13893165199) (lf 13893165199)) (node (lf 8389501029) (lf 1152998479011020812) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026924169) (lf 3293533) (lf 8707800048277673082928) (lf 14026924169)) (node (lf 3825639449) (lf 138554572365948) (lf 3825639449) (lf 3825639449)) (node (lf 8120967193) (lf 12617932860) (lf 8120967193) (lf 8120967193)) (node (lf 2007219) (lf 84671925010446) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 954846693215076376) (lf 8781713150650979549278) (lf 1286173)) (node (lf 4362592287) (lf 1080980470076440616) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 76974940848136) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816699) (lf 8191345238716696985614) (lf 17114816699) (lf 17114816699))) (node (node (lf 124256760676515) (lf 131952670761000) (lf 124256760676515) (lf 124256760676515)) (node (lf 8486466157489772093634) (lf 9150593983432754987092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214782563847118798918) (lf 8117414143935113560072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 14167680482238421467232) (lf 8781641055673546145818) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1613957) (lf 3391797) (lf 129755526299716) (lf 1613957)) (node (lf 1369129474381430824) (lf 138551887888451) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101206729) (lf 882803942785318926) (lf 15101206729) (lf 15101206729)) (node (lf 69826438324271) (lf 8117360102938608271372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1728659) (lf 3457383) (lf 8117459208518689669180) (lf 1728659)) (node (lf 16711622825) (lf 9150539907251877609496) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 16577790056) (lf 16846119067) (lf 16846119067)) (node (lf 7852564565) (lf 990869989521391630) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286285) (lf 109961632899100) (lf 1286285) (lf 1286285)) (node (lf 17114325151) (lf 900825490267832366) (lf 17114325151) (lf 17114325151)) (node (lf 8657838161) (lf 7305550239107557474312) (lf 8657838161) (lf 8657838161)) (node (lf 139105067180253) (lf 792718200034066458) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745419427) (lf 1135014320159031342) (lf 11745419427) (lf 11745419427)) (node (lf 8560226109437932765320) (lf 1117024664285020260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 8707854069482969071624) (lf 1908841) (lf 1908841)) (node (lf 141304224686305) (lf 891809487940616228) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3440961) (lf 122060555403356) (lf 1122313)) (node (lf 1466515) (lf 1026938375871692886) (lf 1466515) (lf 1466515)) (node (lf 6241820741) (lf 417828) (lf 6241820741) (lf 6241820741)) (node (lf 8855513644349823500462) (lf 8707745985290935238668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838675991) (lf 3359091) (lf 8707854102468317904964) (lf 5838675991)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 999895880608145456) (lf 139103322218709) (lf 139103322218709)) (node (lf 974951) (lf 6936768483318561112078) (lf 974951) (lf 974951))) (node (node (lf 10551960982613777399830) (lf 1144000076588236828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 1135039059573309492) (lf 17248559293) (lf 17248559293)) (node (lf 106993846205060452603936802) (lf 9127100424) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445872513899808129212) (lf 129752707727386) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57728185999369) (lf 878307492936286266) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695883) (lf 16577003528) (lf 1695883) (lf 1695883)) (node (lf 132506789404841) (lf 7305550241306580729868) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326211) (lf 1071964470836232228) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3358995) (lf 1153043558988234788) (lf 77978150488493595035746308)) (node (lf 7315365925) (lf 131954281373760) (lf 7315365925) (lf 7315365925)) (node (lf 5436465167) (lf 9396215820) (lf 5436465167) (lf 5436465167)) (node (lf 7449960547) (lf 9445426597056309575692) (lf 7449960547) (lf 7449960547))) (node (node (lf 43432789794823) (lf 3342667) (lf 8560172052492199690288) (lf 43432789794823)) (node (lf 1564851) (lf 1117018065000661092) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 129754385448996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419314353) (lf 9445723834631716569100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269787) (lf 3539327) (lf 8560289163674697580624) (lf 1269787)) (node (lf 139101174472885) (lf 8264952085320225423400) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424395685918) (lf 1112518864292118608) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523849851) (lf 9445615749340171108366) (lf 8523849851) (lf 8523849851))) (node (node (lf 1843359) (lf 878307491728326696) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 1144037464077221984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134705812644037) (lf 129751499767816) (lf 134705812644037) (lf 134705812644037)) (node (lf 9408965512754617893054) (lf 8707755000186771390490) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 114361826410556) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 123158725681248) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 999897532962947084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 108861046964236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026907785) (lf 3318163) (lf 8707854091473201627184) (lf 14026907785)) (node (lf 8120705081) (lf 1135043454868357240) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 16577495108) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 7305604285601620901902) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 1008913529116033048) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228243487) (lf 9150548923247225389096) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 7305541231908302716936) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889607277) (lf 9445723835731228196878) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 3557105701) (lf 1135014319756378152) (lf 3557105701) (lf 3557105701)) (node (lf 8486466157489704943750) (lf 9371954913417183887446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 8117450172732132589576) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002361) (lf 11811553316) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 120959567364166) (lf 1543626759)) (node (lf 16174686383) (lf 963886881576763476) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 999897533097164814) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538449985582) (lf 8781442889593360089100) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14295474329) (lf 3211625) (lf 8707863105269526151228) (lf 14295474329)) (node (lf 11585104751533025091634) (lf 9150593950447406153752) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 51133398294557) (lf 15972810803) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114405) (lf 1152999578522648590) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345229) (lf 954870333855924252) (lf 14832345229) (lf 14832345229)) (node (lf 11806208975238779568176) (lf 131954818531374) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321437) (lf 8559928836122088685576) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719069) (lf 936833390257405978) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515783) (lf 109964250480692) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 1144050660901109880) (lf 745551) (lf 745551)) (node (lf 66527500738601) (lf 8781650052977196253192) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 1062946276330831908) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052932) (lf 3178821) (lf 140752253354076) (lf 1188972293469052932)) (node (lf 11363716799950966136882) (lf 1135024766928781398) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 96765009592356) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107241) (lf 8117459182130410602508) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 3539315) (lf 8781650085962545086532) (lf 10268893331)) (node (lf 8389107771) (lf 1144024266984898588) (lf 8389107771) (lf 8389107771)) (node (lf 139103053717661) (lf 882808893070671932) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023655) (lf 8117360104038119899150) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 864777999202385950) (lf 12819095707) (lf 12819095707)) (node (lf 565315) (lf 1008916280579457088) (lf 565315) (lf 565315)) (node (lf 15504007331) (lf 891787497707962376) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 7674638252865355120666) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 128104447402121) (lf 1026922978950807610) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794187) (lf 891787497708085256) (lf 1794187) (lf 1794187)) (node (lf 132506789388489) (lf 8559928838321111941132) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178761) (lf 999907975236206628) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 103365904662576) (lf 1335429)) (node (lf 1433647) (lf 1116999922857476160) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 846753703746043916) (lf 7449862223) (lf 7449862223)) (node (lf 15906726115) (lf 882782497342259212) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3260753) (lf 8117459201921619902512) (lf 9961593105864873598986)) (node (lf 1564823) (lf 1144039662764933220) (lf 1564823) (lf 1564823)) (node (lf 8120885333) (lf 130849870561316) (lf 8120885333) (lf 8120885333)) (node (lf 9445818464107209818288) (lf 9445732841830971326476) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85232590831888008332066826) (lf 13422911555) (lf 8707908152260916215888) (lf 85232590831888008332066826)) (node (lf 1135012671898730676) (lf 1026930677478359080) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025162911) (lf 1062977067421630568) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 8560181040999756775438) (lf 8523833403) (lf 8523833403))) (node (node (lf 1843357) (lf 954855489308098600) (lf 1843357) (lf 1843357)) (node (lf 8412670172895966150788) (lf 131956832010342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070778040516) (lf 7305703361494888349704) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70927023841345) (lf 8191291202118238208026) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 129754989428796) (lf 4630585349)) (node (lf 1071961176731410574) (lf 126457259802691) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 22549241934) (lf 1071933685114978316) (lf 22549241934) (lf 22549241934)) (node (lf 1135039063399416036) (lf 127552744914956) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1450121) (lf 3539297) (lf 8781650074967428808752) (lf 1450121)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 13960110160) (lf 14967087323) (lf 14967087323)) (node (lf 9224480056518695862450) (lf 8781343811501069385742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286299) (lf 131954482806808) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 9150593959243499175976) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 8559919828922833928200) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889361469) (lf 9445732842930482954254) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88255274414891845003001860) (lf 109962840858670) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 9150612004428334268512) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969585) (lf 13959299108) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 130855172161606) (lf 11208302727)) (node (lf 1466419) (lf 1026937276360065108) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1071955127135223822) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 8117414146134136815628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733705035399300) (lf 3539307) (lf 9445624786226239815748) (lf 810733705035399300)) (node (lf 855787295844221082) (lf 8264898035527627112476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057693) (lf 1112496871911751728) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 108861181181966) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607389) (lf 1008913529384468508) (lf 14832607389) (lf 14832607389)) (node (lf 11806492703664705568816) (lf 9150593962542034059310) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345474257) (lf 693629111821877256) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224522429) (lf 1153006175592415258) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 57727112241161) (lf 1026919680415924276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695949) (lf 806221308240166920) (lf 1695949) (lf 1695949)) (node (lf 1621361843598311464) (lf 9445795890026731372552) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 9482770506747171569856) (lf 990895278289027108) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 7379454317793297612932) (lf 3293509) (lf 129757942218856) (lf 7379454317793297612932)) (node (lf 1098981675520925874) (lf 131956428857440) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443416773) (lf 107756703342628) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363561) (lf 8781541968785162420236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429642887) (lf 3424633) (lf 8707800060372300988486) (lf 14429642887)) (node (lf 4362575901) (lf 9298167905236374257692) (lf 4362575901) (lf 4362575901)) (node (lf 9298167940976811278492) (lf 936856486645727300) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034793) (lf 8781442890692871716878) (lf 8658034793) (lf 8658034793))) (node (node (lf 12819095695) (lf 1008893187278503966) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 1080987068756918336) (lf 1614019) (lf 1614019)) (node (lf 57731139264581) (lf 1044909887320260616) (lf 57731139264581) (lf 57731139264581)) (node (lf 115457138711704186634616894) (lf 8707655920994969059354) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1044936280432255142) (lf 1116999922454822970) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14832771277) (lf 1044933528968298504) (lf 14832771277) (lf 14832771277)) (node (lf 128108474212521) (lf 693631310845132812) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326217) (lf 990906273405468708) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 1153035862406725668) (lf 548869)) (node (lf 4094042149) (lf 954870336271843392) (lf 4094042149) (lf 4094042149)) (node (lf 15906611405) (lf 806222408020246540) (lf 15906611405) (lf 15906611405)) (node (lf 9150666052579048063176) (lf 7305604284502109274124) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155211) (lf 3260743) (lf 8117414165925346115632) (lf 1155211)) (node (lf 974871) (lf 1135030264486920288) (lf 974871) (lf 974871)) (node (lf 6376054807) (lf 114361222430756) (lf 6376054807) (lf 6376054807)) (node (lf 141303419347177) (lf 8707800028486463782924) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253527) (lf 3391869) (lf 8707863110767084290118) (lf 1253527)) (node (lf 68723570810909) (lf 9372062967922403770396) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 1112519962998456388) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956185273) (lf 8781496933888400261134) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592719) (lf 1116979578335592478) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459221260487139394) (lf 131955624050772) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 59930162274341) (lf 103363220307976) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358756543) (lf 8781496940485470027802) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597575) (lf 3391773) (lf 122057602613296) (lf 1597575)) (node (lf 61027123585039) (lf 116561655005251) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040730831) (lf 891811141905858572) (lf 16040730831) (lf 16040730831)) (node (lf 68726792478821) (lf 1044912086343516172) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171597) (lf 3178845) (lf 8117504237917893689392) (lf 1171597)) (node (lf 9076653869361316282518) (lf 136355549110392) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120967253) (lf 11812134960) (lf 8120967253) (lf 8120967253)) (node (lf 2056437) (lf 9445795892225754628108) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 878307490654584856) (lf 8707908158857985982556) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1144024267790204968) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 5239505895649074839560) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980598971) (lf 8191291195521168441358) (lf 16980598971) (lf 16980598971))) (node (node (lf 1843393) (lf 1026913083346157608) (lf 1843393) (lf 1843393)) (node (lf 98531217821735768159698950) (lf 1144050658216755320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273482311) (lf 8707655911099364409352) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590849) (lf 8191345245313766752282) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 120959433146436) (lf 13221568645)) (node (lf 4362477615) (lf 16107765955) (lf 4362477615) (lf 4362477615)) (node (lf 15101206735) (lf 12013649934) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 7231916387398939181068) (lf 1957999) (lf 1957999))) (node (node (lf 10109185075051814371347) (lf 3359079) (lf 8117450201319434911804) (lf 10109185075051814371347)) (node (lf 12953526425) (lf 1117002668952191000) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 15570108467) (lf 16846151899) (lf 16846151899)) (node (lf 8389566565) (lf 882783596853886990) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832345243) (lf 878294296783290396) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 1117024660258488360) (lf 17114325179) (lf 17114325179)) (node (lf 6510321745) (lf 78074452492296) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768237) (lf 9445795893325266255886) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766243) (lf 131953073414190) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035209) (lf 9298276029010826690656) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076843046387410583718) (lf 8707800026287440527368) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751857) (lf 15972810788) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 129756331606096) (lf 13355901063)) (node (lf 1482931) (lf 1135023667417153620) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 792718200235491354) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 8117450174931155845132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519273092) (lf 3285391) (lf 8781587035567761784900) (lf 954862087519273092)) (node (lf 1548349) (lf 6862999529118679597084) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 936845487502917680) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298276040562678857908) (lf 129751902421006) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 1116999920441557020) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559225) (lf 1080969475765305396) (lf 12953559225) (lf 12953559225)) (node (lf 6913040483) (lf 8117261021547782684680) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345131228) (lf 114359544709146) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112224777) (lf 1135014320561684532) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695939) (lf 74774776938504) (lf 1695939) (lf 1695939)) (node (lf 128108608659625) (lf 6493893502061884063756) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195139) (lf 990899676335603748) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3260687) (lf 1153042459476590628) (lf 548871)) (node (lf 7315365937) (lf 1026926274868174912) (lf 7315365937) (lf 7315365937)) (node (lf 5436465223) (lf 135799081566220) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052578913616040) (lf 8559982881516640485388) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1206980094170578948) (lf 3195211) (lf 7674728336952530599984) (lf 1206980094170578948)) (node (lf 1515687) (lf 131956697292900) (lf 1515687) (lf 1515687)) (node (lf 122609976533143) (lf 135804450734116) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 8560280119092047478796) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1515673) (lf 3383707) (lf 8707854109065387671632) (lf 1515673)) (node (lf 103916399665309) (lf 1080987066475216926) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424664186958) (lf 1153030368271532102) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1121531563521933496) (lf 8191237152325639897102) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953313433) (lf 878297596123529256) (lf 12953313433) (lf 12953313433)) (node (lf 125908377215173) (lf 131956429357152) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681093) (lf 120955406614536) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099734106302) (lf 7674737332057157451802) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3490079) (lf 140749300564016) (lf 1335443)) (node (lf 131404458762415) (lf 117661167542358) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 1112503466565697548) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399517284) (lf 96766418878476) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1450127) (lf 3342685) (lf 8781587024572645507120) (lf 1450127)) (node (lf 8120639541) (lf 138554572824700) (lf 8120639541) (lf 8120639541)) (node (lf 1549304248956272724) (lf 12617441340) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023651) (lf 6493947546356924235790) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025421) (lf 954870333587488792) (lf 9445795937305731367006) (lf 33537051025421)) (node (lf 8523358271) (lf 9150539916047970631720) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 6493884492663606050824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846250171) (lf 8560280120191559106574) (lf 16846250171) (lf 16846250171))) (node (node (lf 2751766563) (lf 131954482937896) (lf 2751766563) (lf 2751766563)) (node (lf 7896134315035445444742) (lf 1144046260975550548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 8707709954294892953608) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 14167680482238421270592) (lf 9445723842328297963546) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1105927) (lf 3424565) (lf 130855037943876) (lf 1105927)) (node (lf 106114751783081) (lf 138551888470140) (lf 106114751783081) (lf 106114751783081)) (node (lf 16174948553) (lf 1112496869630050318) (lf 16174948553) (lf 16174948553)) (node (lf 69826438291503) (lf 8191147079233580695564) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3506535) (lf 8781541995173441486908) (lf 10403111059)) (node (lf 16711622809) (lf 8265105198911463276568) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 15838576691) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564533) (lf 999877188910350350) (lf 7852564533) (lf 7852564533))) (node (node (lf 1548445) (lf 109961632309276) (lf 1548445) (lf 1548445)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695248) (lf 7674485120582419595272) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139105067180221) (lf 846761396367818778) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15503515811) (lf 1144021519413788718) (lf 15503515811) (lf 15503515811)) (node (lf 1044945627757707400) (lf 9372063007504822370404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500755045) (lf 8781641045777941495816) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224555201) (lf 936845484885409828) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188963496369373188) (lf 3506497) (lf 127558113624156) (lf 1188963496369373188)) (node (lf 1482805) (lf 1035945575126450262) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 1466404) (lf 7852433477) (lf 7852433477)) (node (lf 9372026984762365821102) (lf 8781532961585907662860) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080563219) (lf 3391859) (lf 8781641078763290329156) (lf 2080563219)) (node (lf 4094124085) (lf 1080966175619760156) (lf 4094124085) (lf 4094124085)) (node (lf 123709890928797) (lf 1112511165563125808) (lf 123709890928797) (lf 123709890928797)) (node (lf 974935) (lf 7231916388498450808846) (lf 974935) (lf 974935))) (node (node (lf 10551960982613777367054) (lf 1144021518205829148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17248559289) (lf 1080969476167958586) (lf 17248559289) (lf 17248559289)) (node (lf 15504023779) (lf 792708304429416456) (lf 15504023779) (lf 15504023779)) (node (lf 9445872510601273245884) (lf 6936768489915630878746) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 89464347826477860678582308) (lf 109964250529850) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794243) (lf 806241099449761800) (lf 1794243) (lf 1794243)) (node (lf 136904835915977) (lf 7674485122781442850828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 1153029265336860708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3391763) (lf 1071986461069115428) (lf 1106053)) (node (lf 7315169293) (lf 131954483134528) (lf 7315169293) (lf 7315169293)) (node (lf 6375989319) (lf 16577036300) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 9395535884) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961448981879698046982) (lf 3178833) (lf 8707746005082144538672) (lf 9961448981879698046982)) (node (lf 1466535) (lf 1135032459752079460) (lf 1466535) (lf 1466535)) (node (lf 1108007568553853078) (lf 129750358917156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419117745) (lf 8560289126291302236172) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 17044376608787) (lf 3178881) (lf 8707863116264642429008) (lf 17044376608787)) (node (lf 139101174472861) (lf 8265006128515753967656) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025195735) (lf 1153057308252569680) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615723) (lf 7674737325460087685134) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286297) (lf 109962438205480) (lf 1286297) (lf 1286297)) (node (lf 7822338331541218279556) (lf 1035953272043389028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079493) (lf 130851011411976) (lf 134706081079493) (lf 134706081079493)) (node (lf 2105473) (lf 8781541976481743814682) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3457321) (lf 120958896275516) (lf 1089541)) (node (lf 855780697969049742) (lf 125357748478052) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 1112511163147206668) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 114358605185036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1450125) (lf 3342687) (lf 8781641067768174051376) (lf 1450125)) (node (lf 3825541145) (lf 1135043458626453624) (lf 3825541145) (lf 3825541145)) (node (lf 6376104027) (lf 13288128563) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 7674539167076483022862) (lf 1859795) (lf 1859795))) (node (node (lf 1279072875734867994) (lf 1026904287253135384) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8523341871) (lf 8412724196293774934056) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 7674476113383164837896) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68727732019293) (lf 8560289127390813863950) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6778331173) (lf 1144021519011135528) (lf 6778331173) (lf 6778331173)) (node (lf 114912455614661) (lf 1080989269256601686) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643271) (lf 8707745983091911983112) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002353) (lf 12616957988) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 122059079008326) (lf 2617368583)) (node (lf 16174686377) (lf 1008922874092453972) (lf 16174686377) (lf 16174686377)) (node (lf 5704933395) (lf 1112511163281424398) (lf 5704933395) (lf 5704933395)) (node (lf 13503584176538181550126) (lf 9445525676248111906828) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12147957893) (lf 3309929) (lf 7674737355146901635140) (lf 12147957893)) (node (lf 94905178124558541550665754) (lf 1135039057694261272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 15972884590) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114389) (lf 96766553096206) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 963856091493089308) (lf 14832607389) (lf 14832607389)) (node (lf 96718788228421268288241712) (lf 1080980470479093806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345490641) (lf 8707502788712033533960) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719037) (lf 990876586591158298) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8486285992611741450374) (lf 954870335466537012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 1144052859924365436) (lf 876623) (lf 876623)) (node (lf 1621361843598311524) (lf 9445732839631948070920) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303419248833) (lf 1071953475719790628) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11342651529) (lf 3195205) (lf 127558247841886) (lf 11342651529)) (node (lf 11363716797751741530148) (lf 1026943869671735392) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134705007206597) (lf 135801497583652) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 8191246158425383026700) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429659287) (lf 3252619) (lf 9445732872617296904260) (lf 14429659287)) (node (lf 68723570860061) (lf 1080981568782778396) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344076) (lf 1112496872717058108) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023639) (lf 8191147080333092323342) (lf 2023639) (lf 2023639))) (node (node (lf 14966579355) (lf 878307491057238046) (lf 14966579355) (lf 14966579355)) (node (lf 581699) (lf 131954818678848) (lf 581699) (lf 581699)) (node (lf 15772442787) (lf 936823494652755976) (lf 15772442787) (lf 15772442787)) (node (lf 70927023726655) (lf 8117360110635189665818) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 128105521225897) (lf 1035935129162006586) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925259) (lf 891811141637423112) (lf 1925259) (lf 1925259)) (node (lf 132506789388457) (lf 8707502790911056789516) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211529) (lf 1062958370958917668) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 107763951239216) (lf 1597573)) (node (lf 26941189316623) (lf 1135012668542779456) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 882782497342382092) (lf 6375989263) (lf 6375989263)) (node (lf 16846266603) (lf 891789696731217932) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044522893318) (lf 3293521) (lf 8191246178216592326704) (lf 81605370723245044522893318)) (node (lf 2023615) (lf 131956831969382) (lf 2023615) (lf 2023615)) (node (lf 5839167513) (lf 140749501890596) (lf 5839167513) (lf 5839167513)) (node (lf 9445818464106941382832) (lf 8707908114877520871436) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85232590957988797898440714) (lf 702645114081869848) (lf 8560289170271767347292) (lf 85232590957988797898440714)) (node (lf 9298023808194401697948) (lf 1035937876733116456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862863) (lf 1062977063395098728) (lf 140202833862863) (lf 140202833862863)) (node (lf 8255266875) (lf 8707754993589701623822) (lf 8255266875) (lf 8255266875))) (node (node (lf 15101075613) (lf 954870334661230632) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 1117019164847833190) (lf 1630279) (lf 1630279)) (node (lf 1099005867797004484) (lf 7674638242969750470664) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 70927023808609) (lf 8560226083593100328986) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 130854501072956) (lf 2483134469)) (node (lf 8781505959783715618958) (lf 126457260564582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580942) (lf 1112519959240359948) (lf 184724396580942) (lf 184724396580942)) (node (lf 1080994218402152652) (lf 129751768203276) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1712265) (lf 3195235) (lf 8707908134668730171440) (lf 1712265)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 16577593424) (lf 14832853203) (lf 14832853203)) (node (lf 2007157) (lf 9445426598155821203470) (lf 2007157) (lf 2007157))) (node (node (lf 12684861595) (lf 1116976279800709144) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 8707493781512778776584) (lf 70925010329693) (lf 70925010329693)) (node (lf 68726792364093) (lf 8707908115977032499214) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 109964250431534) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1080990369439334496) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526599) (lf 8560181037701221892104) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969569) (lf 14764703780) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 140750776959046) (lf 13355786375)) (node (lf 434227) (lf 1035944475614822484) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 1153057303823384590) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735759) (lf 8560136003903971360780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954848893111255172) (lf 3195245) (lf 8117504248913009967172) (lf 954848893111255172)) (node (lf 1126004373065261234) (lf 1080956280014962716) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718556701) (lf 891811144321777712) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 114358739402766) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730829) (lf 1026906486276390940) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664571351088) (lf 1135039059170656302) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15101305041) (lf 84671522357256) (lf 15101305041) (lf 15101305041)) (node (lf 139104664527069) (lf 96767358402586) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26940786647049) (lf 1026927929504596020) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679555) (lf 630578722608611336) (lf 1679555) (lf 1679555)) (node (lf 1621361843598295080) (lf 9445804897225986129928) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482770506746634698944) (lf 1062952873400696868) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1138699) (lf 3342661) (lf 130857453863016) (lf 1138699)) (node (lf 466967) (lf 131956428505155) (lf 466967) (lf 466967)) (node (lf 1098999269653364932) (lf 107764152565796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 9445624755439914237964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 3449251) (lf 8781587036667273412678) (lf 1253401)) (node (lf 8389140541) (lf 9371954881531346681884) (lf 8389140541) (lf 8389140541)) (node (lf 9298154428528259072156) (lf 999906881429028932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8121032761) (lf 7231970431693979353102) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966579343) (lf 1008913529518686238) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 9150593972437638709312) (lf 1630403) (lf 1630403)) (node (lf 59930430971973) (lf 1062924286098178056) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358985967) (lf 8781442897289941483546) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1044931881915957384) (lf 1135009370007896122) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906513101) (lf 1112516660436992008) (lf 15906513101) (lf 15906513101)) (node (lf 136905372803273) (lf 84671790792716) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178765) (lf 999913472794427428) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x287c48589ea931b1c349068f6f123e262c08c8a1f13fe242e8e387dc86bf1c343cb894505ce0ad41af887110e6242c37c920d1ede247c36089fb238e1f7450f898d0e2a1d0c3128ab8943f02242ad8561143328640988ef502ce42c250cc0870112379c0b38e4e93f72514096891f06411c369068f6f123e40bc3869089023228648e389eb13fe1e9c4fd4a1994322af450f879914451c364a2812d003200a4378870d04f61b5c0724abd8f421e9c55e4aad955a2a9a90dc099242b01bc404c80912061fd2906d20d242a021c71752159ede04c4812520d87ca0fd409691cb832a13f2844c97513161e9c4c350878aaa13f27b7c08b1ebd225644a83da9ddb0dd4020843b0712336e43b8898928b022c4a28f5e93e310ec4b6c80710ce22824b4c2c301b90b761a282dc928b021c4b483e5025a0fd427e8555123e02240ca8945025e379c727816712ea0c044c5494587ca0fd427e81a3032a1584817855509fe247c00c802901123bb466d908902ce037423d897513161e9c4c382c30e19247e1fa83e5010e069c0cd84fd13e2247c4a2896992d204cc0988e4492d339340979086928b022c0438f6e923f27c40c981a10336069c4ad891f12d240bc4a287c1095a25924a2c94512b60fd41f6853312da141c813496992d21e5c90a920d05920d041b949f1834e066c0d0801900520db41b3902f13e2472c4b292170dae037a90bc6f10e1927c690b836d205e0f940d383f5033613f40c989f10a9240924f8c08b12fa48644f852178336068490b42d784c21c64199811905ae217e42f890f104a04da90cc1191ebd485e00c80290616037256ac6f115a91fe647b87f8a42b472c4b247118de20b242ff8710a4271bc43884f6f9ede380409a8f76a423241446f515d8de24572907c2cf22b948364ad879b12d9481e300920695631e64558520b84c2046416b520984c20b5a4b9c329065e25cc8e3898c921b243c48652078de20b3438552058976059c08e5203901621de4828876a40301f406251ff85021ffa8fec37523ef01048fb808e95ab181456a51fb81f647e622d8494a3ef0e248fac80710ce21fa8f9c88511ee20328f8c8b11206225a8dec089237947be0438089089e01ec062484f91fe213a8f6c90f10bd47ae0e48237051a07f28f4c349046d479e2f681caa3cb022c18891988397072c2e351afa35e09d28f1c86b06a9477619e91dca3c3093c11d51df8b161af28d4c6f1059a46a28eec1c9049e08da8edc6f10bf61c2a8ecc6f12351475e36d86350ecd475637882cd0da6180438551d385d640728e8c34b0cd9473e53e8aa70f5628528e6c1ef22a70a248a98832966b05b41448b351059472e4ad87a512d1471e1a391c684eb097c13a51c98de61c843c64aad955a1e9c50a483791d620da8e3c08b238b09a439682e491fb23fc47e51c38116021c7ee8f4f0262386a8e0c6db0ed546fe22786a0a37b198411d51b3811609a48d951bb8e421da28dcc84d11f546de3598766a36b1b7c3b547f18fe221c28d9c33b05b9233647588cca3631bc436a91ad051e1c2a476c6f10db20b0c38547f38fe623b435151af909a206a8d6c56f0b8d2136484884ca3571cb43c848538fe6214c144483590da23fc41a48c7921e231a8d4c6d30e15469e39086bca34b16ec153481d90d20d523f7c7ef1039450e1349142a34709a4379872d0d7946860db81b513b909f6133827c9573021c55acfb52056085c7174a19956a2ae43ce8a18a33f086480e519d86621c6416ac26105a9450e3969142a33706dc0f7423d8e421e3a11dc23b053608f23b7c4c302491db63b786a70ed94666134872705c5465e37b80f708b6124a8cac6f10daa2b328c8c26905b926c63789190933b268c4d884a71339464e195835d0512454c4344b298de22ca22d1c6f5039e15d42e2459d8b3a1aa42d15191859a1b5c387518f851a0a6c1004bd397022f4c3ce8bd4a31b054423c84f8a3171b842cc51898596080a46bc87d0bb21fae3f588d690f323dc43c5187858a080c8c2c29b06e545161648710a27b012c89e4b3591fe215a1d8c37f07612cce3788ad5859a1c42568cad1053a1e4a489c6a70d6a11fa422c91311d6211207ac2cb04da03d48a24ad18de6124c35a878c840b072c2e441ff83fe0a3c1024acd859a1c3a565cacb159a2b4424d8ad4965f0b3c3884b29859e1c3a567cacf166a2cf424d8b2e959f2b3c599849d16552b3e25084a716512b2e5648acf093a2b2a564c4a1094e2b228c1c1d30ade17128c0c6d50e1145fe1ba857f007a0e2a8bec8e7115545ee1ba858700860e2a8bcc1cf039a19b28bbc03b03ce01c28bac3ff006600ac21391738c360fe2418c8b5106145c626286bca2df1d7c35e516d8cf2186c31f516b80b245a6111915aa2cf13241fc51658d1218fa8b1c04322c3077c8afc05300e14576369870ca2b7020c04d5159859a07ea8abc90911dd22064818880a2ab0a244259153921e214a8a8c0590135451e1a68721228d453e3ff914d920620228a5c10b054d0a06481881e84ff09fc1408358a29313643648744a28f1bcc29087b90f21451637a81cb054d0b4e13082eb05a5450e1a382e4a2830d1c39682e0a27f10cc051513d880a0e6289dc6f30cce44e60e985ca97a32f442e88b46a26f072c2e241f781ee124a0f9c1f703e60a9a89ac5670b5d) (ReplayFast.packedGroup 6 0x1dea1d2c377074d048604281208237021408d411f810a047a1d0c37707410e8e1bb83a4823b021408e409d81060272138c25f04e109ce12f827284ef097c13b40978106025a04fc083013d0266041809886630ddc1d142d386620b4a047c081011d237609e910a917709a491448938856262a439c42f241921964398864907321cc41c486791fe224a40bc8ff102d1fb643387ec9027219c409456d920a15b242cc90510b100564828014905322ec41448c591d6231246dc90911dd2236484888c8fcf24243f348d99212241a461c9091185209e4848826818f243c063483f921e20fa415c90f105522d645a891a917f239c48c48a591ce22923f4c8f70fd1228e47b88a2910b23dc44248579206215a3f2c9030fc922c648188b08d4723d4351489391e21a8a448c8f30d45186646e8618911f236c30c488d91b218622b6c8bf0ad90f6e44983da90b722441ed4859911e0f6a42bc88d07b50a2642d828890ab2164144481790ae0a2240ac8550511031e40a80c68fcf205c06340158fce00523f6c7ed00291fa63f480148fcb1f9400a51518836020c8a8520f808e09aa8f7c6f1241d14d604385348e231f4c38851e784ae47ba0e5c6f50395476e37a91e68f2311843c8423d8de608f28d8c2cd23b546b62f191b0a3071bd48d6476f81161dba597c6f1165d46063789180a28b1bc48a24acd8de22b3289fc6f52305081637a8204824f022c09341238116048a094c08b025104ae045812a876b0dfc1da43ad86fe0eb289cc089227d028e04480a28f1b1bcc3c642e584d20b92171c26905c51e5637987948f1f1bcc3c7412581160492232c38108c9024604380908e1f1bc4387470b8de21c2a384c6f10e110e5e1be83968f271bcc3c945c78dea171a89bc6f52271172e37a85ca8b871bd42e145c98dea44da2e2c6f50b8915e637a85c887670dfc1d943af86fe0eba1cec3830af10e561be839487370df41ce439986fa0e6a135c37d073106b613581ac83ef1bdc0fb44918dee124224cc6f70931124e37b8492892f1bdc24b51d58f8e47528cac5fb232944f61be913ca533119c27c529791ca22ce47388b2a52b1bf42ef529390ee1fda948c42b07f14a3e3ba8bd4a4d31304934510b8112442a946c48507b60e8c447890511054a2e1ee83e909f123a645a88e8a51316342ca86bca50f0df41e88398a50b1dd432a4983886212f42aa8982a50708c4336409b80b2020c1bb87f71016220c03780710132026c1d180ed066a070493f52818b4a182a93bc08124ed49fe511806f056e473293ec5a90bad49ee21784bd0aaa14ba93cc49f00dd201e0208806a4ef00e4403490b86fa242a93ac06f0ffb219c3fe52738dfa2e42403c08f100e219c450843ca4e3085c7db526f80a6288a8abc2890d46455c42a526d857a0b1c06e526b88ba133a934c4bf0d7907e60fc82a690bb0a24439885c9043241441052678e061f8a932c4730d79498e1be83fb072d49861088e30a4bf07ac0394801920a200292ec38107f1496e01c924ca113022c844514184d2450292cca0b144a1e7c50e48ab9156239c43d5257897a13e292ac4a909cd3e9e7d38e8d026638327d3c12f026a3e9a885c1732215494e395835e903f00e440f42e184d20d1417052518d7a48e41c183f8919723fc465524f88b61af2926c1eb22bd23be47786a2905f22ec417524b86fa0f14485524989c6491e454889891bf237c482889880eb119c27f407380ea0004039524587f60f04349524388da47f2920c47708e248e291fc37d009a0e728fdc6f723f548f633f8452a477072411c42df84d20b7a349c69308a5421e25e9086a3f31bdc8fc52398c46188435e523782a213f291ac54909c148ce0a884f8a46303fc06f4a1f8ab6287a917c78b0a6548b63c1866ea45715548c6c401231948a639382dea44f0e0c35e52258a7e1392911c37d0786242a910c20f041a39ea90fc867100d487633e877f0cdd22a648288a8892b1bdc24a521b897a14ca906c4bd0f06154c29951ab8a96110a892c6dd0ed1446e045910b81961dba878c54d0885422606584c902493dbe37b86f30a592af61f183dd0b721a0433648d791ae0e2a40fc08f0ffe20044818905103e1fdc08e800b00e11c1638286bc944700e4038482391ce208a50fc7830a651d5e023807c8e971d2c3ab86bc9433017c1dd83b093ff0f8c1ee867d13f716e4334436386c60dbc15349eb84da09ac01a498d8a8e3a324c5c5b907720ec24c3c54d21e1212645a8848930705fc297497d914222bc21d83d509c525d64b989750a82151c892497592e6444c29d911a92e7150c2a6854922152516014801b08160242088c1f9022201f2485c04d080211e41cb48e182f205f415348bd838644d2438c8b511c114d620280908a6314d41f485308cbf0fac1f9852e8cb3197c32c83f88f2303e4249470d8de60d1c8d5435f8de61e4216ec26905b901fe00c8029025a251403f8279021e037203fd20d0e1a0d7c485898700fe1f444c1407f8e1a1e5c48f920d121625d44a282e712e60d6c4388873117a262c09683f507ca021c03f808909fa25f426e81a91c9a3bd407f810d018a368421b803900a2153c20f921a92171c349068f6f128a04b448f83f507ca0fb40448a1f09fa242c2998a189217471c190435f8e1a48347b7891f0df226341af89750232)) (q (ReplayFast.packedGroup 6 0x489625b9224a7e712f421783f8a7e319ec219866ca7df104c21e53af86ee4eba9f6c5a927cd4fae02993e9a7ca4a6a9f3c5d90fd622229f2d3a1120d4f8e1a68794a7c3152c21c465f87d6197c296834d0f1d20de41b8850a6e74dcc93f53df87e618fa9eec14127b7130c27c53d9843a45429ebc3f309f14f562a992c4a7a701240ad8090a7a34ed421d53cf8c3e18749e6c47d25494f2e0a1927ea7934e9c21d53a5898604a2780d3a51e014b1621792c4a5834b043fa4f019b0e40cc7808e30a64b04f40bb927e9e0340d478083d1264a0f2a9e3d3290de21822994c6450c7e1c8c99453258072014c9dc808f025a4f1c93090370a8e04c421d8f61112e032c4408331090a40e42649324a78f164c7db93c5842e40f29e1c7e910054f062c992e4a77f1d642b084fd07e618ea9dcc8012772226421d53bd89ee4eee30f861d08ee11c435e53b980a61ffc40188810ff201bc2518330a76f4b0444b53b1882a4ec421d53b5902622829d9c857112d4ec644b914d24094ebe94d861327054eb644b8438a75700ec9a493a9920e4e9e3fe88a0902b00543f3c7e710294e7e9cf83a2a74b02dc80e53a38eb213da780c4151e014e86442889aa10b12e442c4f01881e42140578f00a73f17448af539d86fe15c42b7803507660ec42148790a737154c27e53998b7a0a9a9cbc42907614e5601e92a6a727186c3375089830a42229c8c6e304f94e3e3998642a71b1ff4038538b8ade1af29c4c4c7098a4db29c3c1cd03594e1602c841b01314e0e442885aa46300f41c4806f08ce48c299dc3c526754e063c18668a6ff088c04e537d82524d340925169884245a29bdc2af0e014de61508238a6ef13f427c86dd0e461af29bac7ed10fe0e2a1a3c72d068e1e3a9b9c34502514dc646c8742a6df1334265936d8b1e165c35e536b8ca623a44084575839e15d40d653698776242a9b3c16124fd4d9607d849683f307d40fc53638db6166a9b0c41d10ad4d7e1198235054d4d76239932a88c3118424a535b828e032c09452b1882e1214958472f87f204a439782dea6b31fdc400927680c70334245846480c3018403182a6a537106494d41838252060c45d5357a6560fe299ac37726694d5691c9166a67f0dfc99f535380d20a9a8a7c099229e023a9a8c4070ebe11ec27f534f8c36459e0459166a69b0d1445d534b81ce1af29a4c1e722bd4d1e020857f23eb47d40474a1f8856287a9a2c53f09c14d0e0248090a68316e4305533f8c364a42986c6d926194cf627e817511754cee2018593241d4ce6242932ca66f0b140fe533588da243a999c41f02ce0272998c0dd0dca037a170c72705c14cbe2b084fca65b10642d483a0a3eb47d41c5532b8c3e4ca630e86bca51f1bf4947532781ba037c372827ca64b05dc0925323874608742d2866ca6431ccc270531f8fd6177a98ec485066145be20383f909fa187c8b7531ba4d21af430f83f8a633164c930531786fa100c1fc5315883e44d2989c1d900e14c4623692e2a61f0134135520d8c3610ac33a920ca5f7107c97d530d8586485a073c0cd08c903861d191f322a1006e073801b01c14c2e01c81e725b64a4c511530982e6028a983c4030b1e165c1c7926909fe18cc1fc530589961af2981c567038616bc36688c39192230c2c45301880e18ec97fc75f24bb1d34934925d0d794bf60b992aaa5b3202c40688770ff24b6297dc16701314be63a986bca5ef1d6431d52f588be148c24952f38fc61f843908794a5e3062c05152ef868e1cb43ca51df8b22477a976c56f0b8922462c488c511214bae3da876a919b0f741f5863e90ab233442a52e988b6124a973c61b0cf618fa957c421255d4b9630d86750c7d4b8e0f5807125260e228a5c4b9023d044e089914aa57312dc95c52e1a43e023a96fc33125bb0e244408874a5b716141c552d9808249bc96bc1b707154b5628888b3110d4b4e20185970c861b741cd52d18bba06dc2eb52cf9106200404752cd8dba1daa965c8810fe94b26201868b0b2618fa4ffc78313fd4b1e02480e4a55b19f447a878325594b163c1852ca587058443a92c1a29a026295fc4b509f2119c1c452bd8d6e168295dc5b907594ae629d84e2a2cf10bc8b352b7872e4ad6370859aa5674a4c1c552b18fea220419852af80a245a2956c3f30cd14aae09e927e874b19cc29885a509020e92954c041254f11b41c452a588ea1af2951c46701bd2b4609e8ad0a543132447a529f8f061f7a94ec46709c54a6e2d483a290cb014403742d590ca0b5293fc0cb024949de01c808ea4c3100402684790735490e0208388a45f121448d52298772242a90ec42b241b16e4336520580a202628fec107021e0a9a8fbc42b075d44d6028915aa21710b403280a295a3032c06f4ac980160482558c72d068e0b7a553c22322a123be0b388ef0016026250fc5b90761262e0328892923701641984919807249fa46bc37511ad243e04091f69213103c93b4907881e10f2482c20f24c1240e040924291ff02048fe48f78c464872088c045022123d62178a1e91e710bc91748f195622a9a477c085240922f637688bc91d71bcc56848e7895a2b223bec6ed226916c637685b08b671bb42d945ad8dda16b22d7c6ed0b5d0e261ba8388871b0dd41c6438786ea0e1a1c5c37507151c0637487008ef71bac3be43a78dd6) (q (ReplayFast.packedGroup 6 0xbac54b91e513e955de10b8fbcaaeb129c549557382ae5572ab8c6d30e1155be4278274aa87022caa1556d8e324822ab5c34b0f2555a63ce95678e2a1deaab2c34305c92b36ab18a930db22b32ab1c4a7095a296c06c8936aa2f1084a8b5561a76a4ccaaafc555035155763ae84fca6b300e4028935900e1556e2bd91f4aab30ef450f55578db2554a1aec2b106ba07baaaac18b033a14caaa9c2c30e1d554616186d904f9553e20d9322aa9b0d7c334554b902e210c11555498f7614caaa3c3f507ca55162af84f8aa870d0c8c855418eca1902a9fc87910b554f61bf8381297554ee3da915caa731b5c594553783a608faa9ac787030214caa99d1f325354a5e32b92970a1d22de40988b6aa630d4439e87aeaa5f105402881eb2a0d1d8e3b186bcaa5712f4212952a903f020440f552d89fa13e41fc87630ea211cc913552b8aa214caa94d14d290152a620f94a8aa4f0fc433942cb859607eaa84c0532a12241aa92c1ad006953fe032889f29fe23a41ec8650aa2f545c8ad552380b24a6aa90d24709c94b06960806eaa3f014401c843d1132225c44d8801229a1fe493b809900de04b4a8ec1612a3703fc0d4476f81964aac265876f2a334cc423f80deaa2f20444748654aa2b00942d183b0a69300ec9a455138832537aa88c7751791543e02f83b0aa1b15bc2e1550b882a014421e9509a74e01c2a83c43d274e288aa82c907274e49ba8afc05322be4b2c94d40cf819e05c40925503828a4222a80c0c90212038aa7fc42d113e225c47488b10a26143c0b0848101460ed410e85a50cad53f60ca80a2a8b714f4a2d54fb86da0da434f54f98826104487a53df87c24f7aa7bc047073153d61e98423079d53ce0e185670b614e7e01e8899112e226c43b88810ff24e7c1c554f1882610fa48dc41b123553be3098617112153b630d840727e6494c1fc54eba8ae51fa991c059229a2204991915aa9d3014c24292d50661539e01e8388a9cb0f14907543d87f60edc1ca491b9102453402c891b01321204a1e54e380a224640db8a22a9c301449854631880e0fcc31884fea9bf014c1d154dd8e6618baa6dc1df00e1536693484f6a53304b494c48ab871222ac27054d781f6124aa6ac3fb076e0e5a970c4e525c222baa69c3ff0aae1a3422954d18262240aa67c879070d0d961b2825aa99b1d6c31e54cb897a154c9d15353807252e2033c06726a54f6e2028396829305249ed54c991de1ffaa63c18d0a5d11062a68440a98b04bc47754c380960e6a948c37f252153060288415240a2024a4554bf8ace455aa5ec065085a0eba95dc42b257552ee07b8494a973014420a93c9a79201baa5bc401073552d61d193a1087952ce2008047073552c624094af8836246aa56c415087552ae26192aaa953059c90254a788020e52a52c15d0035528e27686dd0ecd5286290834d0f254e5e24a93970925527e37482bb01d6205aa4ec49311cd2d8e17e830305e62d8aa48c2192921526e02892c100e152666ff82191ed9525e2a0843aa907525c730d4831cc1525ea4a919f1c5d5256a378e52a887510c72452678eaa499aa49c157064152461098fc4a91f083c1058fb6a91b054423c804d01c9522e01e806ea91310548ad5487882a4856028921522b54b1e133826d258d52160ab875d09f5520e108946ea903225c21e48ef8502453420f88eea8ff15fc1c5547d8cee4feaa3dc58b24d151e602880591a6947d602091f4a8ef01649fe547581f200d2a39c5b50cd951c62df83b4a8df51b484582131fa951b610682091fbd39864828e6128d7081c7144e279c4e161c74f54698eaa1b8427d409780a2025a3a2c74511b22442a33c2490382464aa32c4150139518e2c08b1ca8c3016420d809ea8bf43840b38f0aa8bb1504a2dc4110881516620a843ca8af336c21e545599b60e1aa29c1eb03c235fa9bdc6c526f5514637a86f30cd1513e02c80511b39513601d944b80a201c2a24c06707614b8e02893fc975700f49714ba987de0fd414c806b13d52b2e2f7870e91cf2b2c4738ba90946127c5d64ba9975612a45d948e78956239c2528ba8a88f17948c1544596422e642ea8ba0a88712147275441884e1a0c229543f8c26104c42b451582c2120428a53b3a76610faa1ec1610a5d047609884b9023950ee400941ea87311b42705437913250c2a1ac4b708222162a19c96d2839140602c83a289f713ec1f08500a863151c21d542f8eea144aa16c1410edd50ae26481770a5d50a61c488ab09c5246601c8051226a0264511806f066a03ac12281c11231509e13c80dca84b014c19854238a8e11b421d942199b60e22a0fc131283b0104047541ba48e10faa0cc7930f1a0a3435392168c8b1814566463d8c7a0f8c32254178cba20d60e985c48e4b00d44f581cd054d0d7641a835c8e471c8c39283f8a82b0cdc1d35413877e017c50f541186fa10041fc540f8812055427c49b1a32a26c41cc540d8fc21f7c3698acca8171c843dc87668e3b1c7490454098d92137c3a254078e2a0e9aa02c7b70696198411e54038f3a0cbc1ac4b9b8d4e1aac28d8493053a0d7a5cbc65b0f25196632c878e963f2e5c5918b1f0b9e2c725cbcb9b0baa174c5cb4b9b973e17445cd540188224ffe21c91f10a1d4ff620a843d276a456a9fdc61b0c814fe6390835ea7ef1a249fac3ff08a5) (ReplayFast.packedGroup 6 0x114065810d027a02f403e80dd057e07f28ffc131283e47fc8a5548380824a6465d5437808a0434568514b84ca09848a553c384ca098c02093c3283947468e88668a80f15bc2f385c8a71b47f4a13537b897a4d862aa84f8a64b010494cc41528452286921929928391fb620a8375010609941318051007a10f43f688a08a6b012c29a531d8776483a988c4c126d94a1e029948aa4f3103ca6f523d8986052c27f42d9827e0b640ba8122a46305dc264813f024945ae02c841b2a6645aa913c2cf242d486644c9201882a50c28f5c0412845479e93c8330a3cb21d443f914d0ffa24628f1c03d2621474e27483f8a37b12a4a7351b991760b7c30f8640a3670e0491351af884e48f28d0c1eb123e45fa8c8c03d2845050e0a180cb2461422e1ea843a9c8b00ec0ef9508959b1b5c3844acbaa9e1fd255cc66d0cd60d343118a9b8a420d7a54bc04d250d2a4e2649324951f100c91f4a8b8ff2226ca184a7780a60b42535c3c127ed296e20183c10b2609aa51bc4e30822506a506c415026227d693b8801286d277602383bb072d270e0f3803b2a1505262048148934f077ca85498190ee4a9a4afc161295524de20f8098923f4e3443f48698782242a38ec08300b24eba374c45b09211b6625b93608ce315ec930466b8ce20fac33546bfab0646e49bd430f88160242169c0cb02450b4620b931c84eb167c201859a84e31e4c38683410641095636185d505721c020c4c0fb0311058e13a81630d7e269a0b1c27107ee0f9404386d90e3a058c31f8e43042e42020b1c71d23420c3c53b86d905a22a4c15c8275048609c41fb83e504b209542288a0d13860cacabc835710da21a447e890d02c627d48e391e515362a5c32186c1280e1c0432385cd0d31058e13a824304aa270c12c8a0d06561b641688a9305721c748d0957906ae21a48f6886d03820c3c53b86e904e2022413082d3032a205c775816313011c7636c82711f911b661688a93057209d4547825904aa28344e187a70f561e8419581c1152e29dc54d9147238e26044fa826105d60b4454982750486068c1aa8937293e21b2168ca8f04e24c344ee82750486095c12c8255134e28344e182b123420be419582d1152e1b2c139884d23c50b4613886d30e1217fc51b427584e20fdc1f280870032008404482d10c7e190c13a8a932b0e1b4c8f787090bfe1a24900427584ea27741f283f705a218fc138958f141a0be436c8a770f5640bc51b824b23ce269a36cc2af0d8a021c0448451032a068c0628981126e01b407591af020909d61fb83e505a2190c31f8271010e02249868a9304ea28341878a7708a2068c0628937094a12ac51b8a6b14b601ec27689a70aca092c28d902f0f422a6a187c271261a558c54942d1861e2a4c16895908d2f066c191430f85a2283413880872afa0b24986891f242e1a9ca41869713860914187469781160cf40cd82e506450b4613882d115262ae4125830f934e561c54742d181160b443d587a1151e29dc54d8195238e46f40ce898113ea270c4af824724310b46138902f04960b4213ac271261a563c549427184e227d48e9808b010e09d48d991992a86283454b89c305fe091c18783599c8a467c845430f84e227d413a91b3141a022c8cc8a9705fe0d6413889f5011609d417186a723220a3413e4275a3a609d41878255151d0c3e36c827113ea0c3c4af82e70f2e471c54d91e5152e1c548e9827504860dac506832f0d7e269c158835710d62364a048a5b0dca21a44869569280e270c12d864f0d2a1a5c54595530fba28dc0ca80bd13020f4428683a914d51b6613889f523a609d41b582e706b30d6435fc257151d0d661218a0d238e2a6c197879713ba0aa41ab886d109e022c4d391a12b0a09cc54986cb152e1c9c3e382e50686096a13acab904ea269c125835884eb2ae413a835986da283213ac089048e2a3c4e1823b0cfa47aa138c271141a474c13a42d1951e564c4d34275810e0dc41b6948284e30bac168832913ba0aa43cb835910da213c13a82710d7e1b148d08a93134e191451b435b8dae1912168c2eb06520d3c168879706b6269c158824b06ae21a443591ed11b22b3453b871d1302099c1fb802b031a062c49b84ad0952128c5498a3714b629ac37882c30db25544565845b06420e743a5471d94ee0bac194834f0e3a257c0cb958d126e55442568a928e3b058453b812d023206a438e920915361c6406c8a9714b61ed4aba558d94ee0bac3cb8319152e1c648a4958c959b0bac1948acd032a260408c819d12bd563606d8a5a959b1c74ac6920886b70bac1948797010e02245668a77146e113403d80c5048609440ce819513860d6c4af898110d204648f682d2ab27479c51b558d95361c643dc8a96959b28dcab18acd0c0a2a4aac5c1c103dd56263658274a3a72a3c044868f0cee08ec4e195891526562cac689f523a65646506958f834e068453b84ad126d474e12391d2ab1b2a4c04591c72366464417191990fba0a7435a81a30ab624dc24984a514d5562e34780890cee08ec4e186870d1a18943cb82e70eb653ec54b8a0d0d820ad4195835910d623643a187190e2a27d48e38a9aab130fdc1f287c70c85561e3008b32ab0b0ae44ee91a12b071b141395581857a55fe36f827caafb1f2c164915caaf71bf474f53c59f6e4f14718557985fe)))) (q (q (ReplayFast.packedGroup 6 0x220453b55f984163ef2afbc61308322162afac485145d57ce1a08792abe31dd45d255ef843a19aaaf6d423213957ae23690b4a607103c981843aabd317041da530380a6103c01e8899112e226c660887711021fe4a73838b29be4c0c03855e788da151c67655e5920e578e44c887729ce226c3fc88971102103ca12849f250d578644c95df90ee4e52aeec03d081e508aaedc4ab0bb92c761e98b1cabb3002436c55d78a8e110a9cdc4bd273557561058d6c8c4f0f6443b88a9070e189c27048db8f121cc2461c567118616ba45ec8db119222f2ae9c87729cd574623f80e2a6f30a749bc55cf85f61afaae6c26d04ce038a084c0432845032602281090192037aae5c90719b7336ca4155c9a8463a42ae3d4ab1c215716a558e00a8af515c8bd55c3828a04a2ae0c24b048e2c4aadfd17b081e515aadeccdb28b956ee2338386a7330efc088939907610d0e1a18238830f061c11a910a9f5b10b47d655b98f2200d2adbd43f112d56d626184fe824f130c0934cbb810a32eaad9d37707f14fc630d93f0a6b7130c9ad55b184263ef2ad7c4b902621392ad6c369064956ae1f083f30c813eb637a86f700ca0ed27c3cf87025e04d47d64f879f0e04c486955a9880e18f43188642ab4f116c23f55a588261102accd5991f8d35a625c84b71ad1567e29e854b1bad566e1b4837120815666109903eaac71d9431e5467880e1d94a338cd8a6371bd41da5305880e4c6a04ac3dd012947fe20c94249983103c029939e8307032c0c1927e997712ec42b4c6580a64a6a622d08b09c90c8e1338269064501d603a8c450162566c6328cba98cf13349824c6598ce15ec0208c65080e1d940ab908726ce10446614c6598ce15ec020838b10f2226cab18c6523fe3302ab1ca932b3e3302a33c3f309f9319ea338c672b31554e106903498cf558c0208c67080e1d940ab864307e618c427e84670a7232ec676c38919d7336c2214c679976519c6768c6719d647fc1048c6099d708246454c6798ce47fc6754ceda8ce0104549955319d633b4ad1c411284556861f083f30c85567ea2d8cc2ab3b2264a2d5563aac6566ea339599994608346555563a7be558c8ff92fd18c9565e20991eaab2b4d7427f5467815e519a4f8c9f1011d564e1e983b0ab230c74ac7c13f05c9563635386b30b3d561644d945aab071bdc07d82a6ab031d6c9fc53f18b724fc2abcd4ab05c955d62c28bfaaad31f943fa5541880e1d940ab9086a50b107494255358db6167aa80c0412236241aa79ccdb28b5519e03a8c44891b03e4246471d88321c723b7c13d0edd4e7615894668d5f1abc9ce4271a39209c2a74c41729d14efe20393bea9a7104c9f052ad885e4ab235fc2af0d7d530e2ad9534a45f106c91754858422467a938c21924e151b6108946c97530a5c5d453f184624fc2a41c04325b515b601d92da818f0994063437b86f615b2a38c0452a014f6e19795688a03106c28053d38ba253ca9e1c42529a54e8e2159470a6eb1584a4252a182ee4a8245ec5d111794a9e20493d2a3630c54ac04bf98f9247ba5fac04b27b52fa620294c297c703dc8fc47918dee1e4212ec6d5236102561f5864080eb4f0c04a804106ea01d495384070eca2fa40288be319aa186c9fd86430cf215eca414075a786025412e8041010601d42bd937517f21d945fa954097f30dd4041826504c62fe29bac37501060994131840717f34dd45fc407584ba330404a876500ea18f25fac3f317ea4e8aab1c63d0eca3302a41c041271a32ea9e1d4832785554e1048c6ca907025402092a70eca550430d8cd500ea18f42bd80c1290501d6aa0861b19aa0fcc04a8765080e1a4465d93ef1132200443b941d248604b403a5541812a1d9420380410c8619042bd86910cf63354a41cbfb19752f8e5f18ca2a78731b41048ca2a74701041ba826504c61f949e18875025a01d41c6537580a24dd29c6c41526cf446c21e4cd9880e550204accab041a328c05e8cd9012932de1bf83f8812b4a9c203809500820dd4041826504c62fa46328cb700a2022c26187e5267e1ffc43a889719aa22849f7855f1975336666c92a6a237336c1c54cd9812a01041ba808304ca098c02c841b0fd24f0c406812d0132058488d8c64850304b49b34095812a04bc655411b882a1534776409586ea020c13282612786507402887ff1006200414088ef10f2226408d811f012a12d4661825d1982101c2aa8be9017e32ec921844108ce4e8c66c52a98af6190a953c25d198147c6261814109f945fe19e823ea2971d9491e4bfb87162f6666d93ee84bb4aa443a828117b231945fd8045255221fc90f941d025a21d48a6825d19aa10841c2914b044602740b0810d0edd452e5fd80bd19452fee95483750082020c132826310ea1f945fac05117d12f8e041826504c62f8a5f9d1f10a252f8e3f4880d22d12f66098914a84bb520c05f825c891b03dc246951884bb01041ba808304ca098c12e80590fca21d4954425da2fe47fca41804106ea020c12e92a717ea2f645f18bfb01960ef450f8017009e01a49e1812d026a2fccaa982d927194a9e1ba808304ca098c02892a6aaa7008c12e8bf517b22f8c5f982d900cd4a9e3f28875254d45fea4180bf00820dd4041826504c62fa4028930b0fca1fd443a8071071645fc0f5857b192631cc1ff92e6aa67) (ReplayFast.packedGroup 6 0x5a0e0208629162a15ec345863d0eb64f7c1b4814f2d1a2a4c065927f025205840c683110036119c1c4887510fe21e48a687fd1136025c6bb8d792607567ca56409780a2025c0388c99843a076412d4c97912e110258acfc5036e41c48338d95026201447b6807115261fe4ac2907893f7453489a4825829e0da4a3f857b0c523b9c345863d27be1d6c41281bb036e312476f8ee11dd6152c0988ead019649fc06782d9025206540f98b14904b1d6c7698d451d963b3476a96830c36152c54980cb26060b6476493f913f503be2bd862900820dd404095631dce03bc0d981b720ce365420a968681df053c1b4947f0c52010464b8c931afe400c80b8051082a1a04b1588770712119c9ba901901de096c0ec80710ff208b644d844081df105464c8369029e0874116822f226a47f48a6801b112e09e421d96770a7215140d4817b2021031e02880710fee0054a4d956901de04dc0638824ac33053c1b4947f0af618a402086472d125864210968b0d1618f49ef875b2d1e06cc0db96911526032c93f80cf23920b640b0949b17da36646c881f30eea2d22b48c04106ea0204b4896939abe04c46c75691884255a4a858f66ad1f10840a780412d1a032c93f812902c20634188801b08ce0e2443a914d013201446b6568d9f7e04c47a5568b88420104838942320cd58660208edf2c323b82b44c57b0c5201041ba80812ac63b9c2108fc5036606dc6ca9687aad2526cb42c95f1ed95a060179680ad073aac0988ecca85f108425d8167285d55a6028949b00e2045cab45681803a037a58ac3111629558e3459562acff1d94ad455ef8b4a57bab3ec3410cdd59ee24d94aea647106c2179322acef08b4b3b4145828a49fab3cc161270959de11782a6ab6b457490b86d709fd4d36a55935b269a56d2b3ac7fd10c942268448f4aace71a541b556718f924c321b5c36b04b559be2dc866b0f821822314c0af0c513e6e09a812f1f3533066608906acdb586c474889f27dd57eeafd9394acd72264ad256698a8a10e2b33c5b92576512433491d109261ad41af5665883e215aa30c05f07652ffe10e946097fb2ffc5fe82a6acab019c24783b4aca7157c1fe84fca583184c3174d2580a24b02314c6291a4a5942b27c6f30cd5593625b84e0ac7b161cb1e4d259a4a085c0618fbcac7b15fc7e14d258082105410b8d248c53085c3148ec0ab6f56dc9f74c79912e226c438d14d0ff22462314c871042e02f406185cd008255dc20a966118f20da4b29868128b21fb444c889f112e226c43b88e9229a1fe41c589190c52590c64e4c79882a086410b85cd0082410463d8c792c5643c443b889711360e2c8a687f929c558ae3fb880b123151fe13382690635027620a9459276a02729a3c46d1af14d061de9340a58712f448d500584323b62800ca771e5935f61d488e690e302f44384d558de21bcc3f04d25a9d63f0a438d64f1a4a3554061962b1afa1a14b1e8041071621f4438887501020dd4028821723ea086480292c30c2610847fe885709ae18ba6bed63d008258ac1c5887f0ffa21d48a6837100a2085c038900103b235f412d855b043a4c547ff4f0580a201c40ec825b043a456c20f90629afb15fc020838b10fe1ff443a914d00a201bc9a3807101fe04b40ec81a92c9a096a6aacd2501863b7a692d64f06e201046aa841529d6085c6be8d250d0a594a692c041082a53aca2c87ed1132227c44b889b10ee23a48a687f90716246431496431a493556b2780411aaa3c146aa85612c9e0dc4020868504323b9476c94eb0eba10443ef87831dc53c1610c965528fe0e24782966388ce4dd26aad64f0082355443e887f10f221c490f889b011e3b94770857f29d6110c1eb84dd0c5d59565ec8ee89aab0104a3f8d55272a3cbab27c0bd2ca9287e34a842b0b72287ca24964f03e55956b2a9661842e35b250fc695143d597e1ee852eacbb119ca10d4210879596e4068885245d59660989358acaf2a4c7555655842e030c34a83712ca23ef4b29c04125c6087412d81d92a154b0e2b08371206a40140ab875d26ea56b4210846701b20e2496181a8aca3085c7604a1f885616e450f860d289201a438382a72c9f08bc3c2866aac9b058410e8096ac9705840d455fbabf621d2b24c80110ee2282b23c3fd0aba5102b22c065075d590e37586ed0ca1052e261814b09f9479e02991e68d270ff42ae8692ab6b051cada5635a3fa5822b08d635205658d4b129610ac8323747a6563f815235bab1ec2171aed51c624886ab08b60324a38814f04f958ee0bf92acac734dd481e563786da1f7ab1ad61104225884b0841278282049ab19c36d027e06a2b18c33b061a22eab17c15109f558b60f5915eac57161c2bf90008af3074c2bc56298db61682b0dc4132c35589e02094eaa9df055c27d4ff784123fda30ac61529dd589610b8fb4ac4717b434d562184123f12b0fc0cd08fd5876218817f0145586e3098652ac33104ca1155e1abc2516ab08c0a72c214eb620993acac2f51749d082d0ac2b1bdc3798530ac2358447175613a84638e2b08ce3f2c1f082c70b560d8e7e04cc272560b930638eab04c3670351189e0548d2c800711b42a3837528ba226443b86270712000ca1a560791365172b02c50d1749580e0e481fcac030cf41b955ffaafe006aafec33d047155beab78860abf7)) (q (ReplayFast.packedGroup 6 0x1d6c31d4c9583d65422600cc0103be3252641cbf703be320ab68c2fb05da2d92b67c08706fa012c4f556cd842e3342b65c04d08f25732191c15d06455b268a6889728615b1e01e9298ad8b128c21d56c3a9c2025ab60c04d00695a8e20183b92d450c8e3b28322ad7f101c99f56bd98de32b61098cacad770a5c14a828b0532305ab22c5a5046210cc30d867b0cd90b0606f82c101c95496032842d06fe0224b2283b10f2216f4a9253058b224c12adcc065085a0dfc04495b8ad1f079c03955b9ac8a5454adc40098012003ca1f55c3ad1e389216dc0cb05b6570a383c7e30fbe1c1c3c382a6ad7315cc2e2486f905e21baaddc57b2b7551ee2c8947aad6f02ac6ca56b5880601342c9868b073611d491256b388060df40ae8765121611e493093072d630fa427f56af8f665ab645f889cad5750d4ace56a98dda537a93ad27510fd5a9e34796a68ec7101c3b141b383661f92a6ec57b29b94c4625f9310ac0f581c53b56a78eb218f2b52c2cd04015a8e2c98394aac7164cab156a18832121453b87752d3f221c459850ea2bf00ec8af53af88324eba8afc1e722bd5a761bb84b72d374e0c53b569981563622a89c73925814f9e2d481e70b024f9ca89569794ee3a725d9c6fd090a2ecaa88c6fd2a215a5699c9607910a581ab49cfb9042e38ca07bc0f7092d5a4681882131f7155d6021957497b32f648bd4c17982e304c153553587060f7c1f886412a6a18fab47c7751c595a3620984111d3556a6ad48fc2ad17117c24955958082200443b808f07160e240969594a8cf0574a334b87970e2b14b44c4ab17411d8e3b2814a8ea31d443b15491a0b6085c7dd5271a4e25242b43c473019a037a919c40724655a0e370847f0d6e167ab25c3892c57119c8dc5491a92240f2b0cc3fd258615443ff8875114134962108d2481df02f407780970c52365431494e11f8956c644d90f0ab53084c81d559f87160e24acac57b08ce56a2abcd5b120691c96207843a83a31c940e882a6aad33b641098ec0aab7361c1098d6ca9eb096c120c28f0481538e09a89029e0b101c31e95ab1e0a13f2a4cc21d03b24d2a9dcc6cd08d618525ffc16117fd4d8609888ee996f53d465b83cea58710942a892c284830a34120534b834e096a6e8d59f1b9615146e85281832e039292bc40726a213fc3a6934aa44b18f43b09328a37312f40a89360a1ab1cf49124bb5890a150c3ba8bb49fbf103c9dc4f858c763d861f984fe99a7104c79d4c718af64a02206c6291b290d168d8964a812f0d1404b82131f850d1605e80c3012e084c2068ec100ea01041a2808f100256c46b68c71082a58aa1a2c68b04260b9c09781351e963efc9ad94ab080e0d148dc4ccf9dd25694775440d818602f420680ef0c5201048fa808f0ffe200c8a687f920ce36546678cd3082a538a206c0970c5204bc09a8ee70c523654314808d00a2419c8389499082a52ac20694589e0b04b4aad4daf8aa2495a675c0cb18f704f406e40978186025a58ac31101c920961df83ae812f02f404b40c799d60e2a04bc0972076025c81a8ed9162a361c34584150082031c1c5887510fe21e48a687fd113644d4a25821d03b2096c220959a818f01d420a8041018e04b40479359100206dc63d962a818f1a2c2bd93df00ea105402080811b5e20940d981b726b2526c063813102c249fc7b0482580a210540208c7b1fba58ac4008877011e507c1c48f4f09b6209493f4daf8af601d434584150082101c9df92e720825664ad2950b112e226c0db914d0ff231ec48c4b158c5201047ef8daf271a10540208375010206cc0db9359289655a406387f91f0a226c549945b21a9025e04b80411dca2c541c5930320c92c568328d9300823f0c0db950a921f1d942038642812f025c020838b10fe1ff443a914d23ea0da458a95950d16243c981906102623d9c6c68a931e091ac6358847e921f1a2c1b4814f19b21d94a33890f0c3e0c840ca829f2af156563149067260721e444d945899333264a254d83a3fa06a258ad1f500820e2c43c889b01de3b7c58a8ee10262516c7568c4595263b8a58acc49121f1a2c0a7836928fe558c66c8765080e16441f99594904b52b4206c161276d025e2bd862900820dd40a78097081a31146c18b15011e243c400846711324c0c21d853925162092981d0031b8e06dc9ac4b158af6311420686290082020498181b3036e2c546ca84d1018f0dd402880c700e21fdc43b801508ae0e22981c6291f89360e2bd80ef188b1a2c46640ef8c523b9a04bc369029e15ec314804101de023c400889926063114412868b0c7a1ccc3ad8097036e4d646c68d8f2c32366204bc041011e200444c80971b0635dc6bc96198a9652b204bc041011e200444c880522fa200c3fc87ff229a4d64432809703b203fc0b0825b0352087429c9135295a0f542728ffc904b2094481900a988b01040478801113220148be857b1dce1a2c31e87330eb63b8476f8eeb0a963112981c57b0c52558c7738fc5104b06dc9ac8d9481df0da40a7857b0c520104b0c80ef104a2c54345863d27be1d6cb4181b3036e5a1c54980cb24fe04a40b0818d0622006c233838910ea21fc43c914d0ffa226c04b8d8d2606363ab43d69300820dd4040805100e21fdc3fc8877002a226c1c484572d0e04c426d94ad1ecd5a1e8308415018d) (q (ReplayFast.packedGroup 6 0x2d0c2e78b44979717542e98bca87571e4401a83ab01fa125a9a1c1b91f8505660ac9342af1b0a6c14681faaf13059ca4d51a1807a46829abc37d27124d5abb7c8ff10025dbcbc4578ba70a4ed4392578991321c92bc3c12d11fd5e160f39358a59f00e49678500af07186c2179316af0304b429a577f88062772bbec04d26da09aaa1fc54127614eb6a1f93acaef705449839260aef34e84a2c53c980a64f22bbbc91b2eeb0fccaa745518aa25dce2128452aee316dcb73576facf61ffa265c4cd09964a229a1c40b26855326b64813129915db6a2587f710ee15b241bc5d5037220da8cdc1c1048a466abb5c2bf2afd5da613382bf054d5c263de970e945729242528a2a97af1e845a34bd3ae122f4c5eb8b8486b340f448283588d5f011c357516180764582bb3c0470776017c03e576583be07ac7e157098ee25c22997c407265d5d8e10496e8aa6b0df4a9a53418cfe4d02bb0c2112c495d562aa975496c70b245b1537381964dca13bc6d104ed018e2628062ae4f1b5cad3446181f65c9a07cc0f908c1344e1008d128137106c04d552d82ba54b21d2c42f07491cbe045872ea60f0df49835297883a4a5aa7fc41d29fd4dde1f99376aebf1ca41fc575d96b655ac5e2575b88ea4a22bacc897292d5d5e261804d08f252ac8c6819115a15d5625e940eacf72204b3d575380b21e0c21780e18cde19a410e85a501c15c0620a9700a733017c9cc57519132575a90cc8012431506ea0d84e299b7336c21e574f80865d362c280c6a9b700eca6d53058b164c12ba5c04b18095d262df96e6ae8f1a3cba2c7592b564cbaba1c82d02d951360ef944cae83088c9fe573f887a4e9c4324a1f8772287a96bc03d0ff221e496b944aae7b224c00b8c04a793103c9e4459b8d6e166ab9dd1d1046d5ce633491d124a5577e95795df10155cde44587fd1026082448c5735809a3012a20c56328810fae1f5863aae674604566923eae630f048d7572f88f25cb602694d4ae570ef48d7537f88424dfa9b1c63526c55ca61d6935ba8924ba299ed4ab267a4d6a59ac33516695c9e28e92e8ae4b08447fb5723851a08dab90c2112c415c7eb5e80e2ae3b4c3406e571b8dfa2e82b8cc7710a1d5c5e37e85490f595c562d486130832194ab89c16725a95c467b8909302ce3bbab87c66106961e3a8dbc6db236e1682a37d48528dd5c3610482112015094e129923aae132f4c5eb9708ae170d2411f4bd78f422f5ab84c79917052f5e3d38bd6ae0b0a6435d84929c4f5c147135707842e08447e557058afe1614714560384a6580ab81c0450edd198e33181d32d710b6e26682da8d5f4c741dd805f0d5e5bb2a38d26924ad48f6a38923cae03150421d93a1245d4cbe3ac932eadff2fa431d932188ce4c8295ac5bf25695bf621786730cda1e0c35056fbac220312b72c61f07d6017c4ee96e508b60eba915c4bd24555be6ac6863aadef4eeca0856f5802e01a4976826aade705dca1656e1807251f640096c8a53f156c94f538b898a131c1f9842f0f0619dca3e863f0cd21d4c9c55241a4825b82b78c75b28f94a76402804d22fa4a74a6a56ef8aae5102b76d31d256a2772b75c13124ed573e2099430a997101ca65547182ba032c58a935aa5ab107c24292d5295d420ea38849696c71f4c2f9870a8fab0b2436a87d5242d20de3d395ce83e309cc41b81f084ef0ab413b4aed8be6460245ec6ed0ace22f2358c6b1041a08247ec46b1a106084c7e546a58d4a1ac2574c6bb0d5a11fa573cb6315da2b9c1758ae895db0be41778aecadd3084c80e56e78c3a0e729cfd39f08795b969b6931cadc712f496291fb10e55b861be840127e55b7e8b496dda76a110ab6dc51f0a320fe2b67c4070eb251f2b64c131011d24de0288936ad7b1b5c90b54ef8c36413a9f2d3e524f131ee032842d07612c76022826704da043463d4201963a080465952c78d5a1aec133826d08fe0392623c41522692c7658e831b86365af4623431b829e0c6a691c5cd19bf02bc04b431b84d2099c1b4831a9907010cad14c5d885e48b2623c0b718252fbe3b294ee963b311c668820118ba2f9401e8b1d17dd31760218b1d1a452fde0bf910a963b2c7414b8295029a4b1c053823708ce0e2443c889b087a4fbc20a840f18ba31649068bf6963b2c74b6c8c831993102c0a6934299072f7460589c3180d2c7605385cd0d721ab42cf8b1d17df5b646054b1d852e0a2c2e68203086e161458e81e703c22fba628d3ef276a4aba5fbcbf71906542c6284c47808a311a656c61b080e4fca623c2010d5a1aec133826d021a0374ae6815108fd30ce0559610982f5b248ad4beb84ce09b4a46420199a2305c0268c470402301466f837d052e0a64049806b13d60fdc9644201999201346238c1719be31bc5f58051082a45dc3fa87f9229a226c8ad821d18664fbc1008cac986710545f5805118de45dc3fc889b19be02dc133826d291a50c46194cdf99be348eb6c96ba99bf31bc5f58093052e0a64b67806b180a270c6644c9b829a14d260bc0bd2db20a5c14a828b053202cc60b4c479936337c6234c058806301266fd6d91a45320e6418cde9a470a5c14a828b0532029c60b4c9b815e311a602c593077209aa100c297051608041b4825b0cf6301464d89c31a455b66652820918dd5b5e20185930c755b561ea9428ada7) (ReplayFast.packedGroup 6 0x516a455c46d115561f698f838cafcf1d94bf3583589821c8c27f57e799b260d4bf353cfa79e2a3ac3dc17f035161e65e08bc30f4e2df2aaec5612ab961c6997868730e161de32d87dcb0eb460456694b6b0e70db494f5871a8f64efaad9d2692b6561be37b86f507594c4698895a0b0db4de4249586b8d12108c1de93f4804b100425f84c125120e5423b83e907e649a42db839d004a0ec2c34d5951131619ea8e8098b0cb19ec9fd5863a4d211c491c9410b0c31d6c343863ca2cb0ffc8b246398c6618e41fc585f8eca5f9a91ec04d080211e491e5305897e0fd41f49304af074e24bc1585d8dfa1ec2c2dd8550c81616601e9366b0af1d1c3a991b2b0ab1d3c3b091b2a68b12dc39c9344b0a7077c01d8808b0a3057cb3f51258e464492c27c57b018d535e20480908a4b1494a6b584d838a193c3be5209866648240b6882f10c5612e0e0824903dd61263ba92850cae0f642d2850f09025182c23c3fb07291b1e172831e8d47186c1ff86792f4115a636387170ad21a8aab9c4bd2ae5422e43d887922fa226c84584e0b08b105494c9431276f00049db58398992049251bc53d096e28dabbac42f10ea5dd4c1c58438ee219bac20c05f077e01f2265c04d25560f84265826ab07f4e149da8906b07b1c64905583b858a07240fd583990ea21e448d889b0a721c92c1bc425098a0fe2c08c3ff0d121644c088640b06b0fcc9a8935caf0f154cbc3583380a24b5c4069488b0632d54ab58ba4b05f107c11187750cad45b61ff916ca34301448d04bb38a862ecac16c0690b820ec2c15c6790cdd60a62a3941aa57312dc95c830109c12026028944b101245a2c13c04d14b56096a8593fd087a2b740ed81e3112e453404c833501d6552abb6c1e72ed9608e10b8918b043186c33d8cd8b03f1bf498fd31f10f96076a6a8017075d2b2e0298acb00e1606e1fd83c104d518ae25c854701020ddc21d88991152216431595aeb03301040989817897250a2c0ac403009a5f4c0319356b0270f4ca5e58118e9e1af2c07c47501bd48b62178677245959960419664a3a7097c19691550d9513c627891d2b01b1ed49fc580b85921c2ac04c34124a51b2e36582fb04e5601e36b9226b00b131c2965475863246d240dc7bb062a0dca13fc2b3103621ac13f810481fb03f4a3a580388b64e5ac00c729239219029d0c3d90a7650e21ebc48507b20f5c2a097ff1166143c324945d27420e82bffc89d28b95a862a196a0affb10542098df897fb0dc494f4a2b94562ff2bfdc4ef08fd304e276847e97fb304c5fe48958c26108444a4c13994a18a460980b719495fce2e680969457030c6524929945624a2b66c4b70a7a4b82b5dc54725c10c6e18d8ca48aa30ff42a840bb81765b6463796cd0c4a080465e80b92d755b3666880bb0416329205dc0bb18265fcc34896cd18dd02ee05d97f3afe602dc6378d13042e304abfcc065085a564a90dc4310aaa05fc90d53438ba24d0abfbc0392c595fd6134826706da0c7abf9c62517fb080465e4be5aeca0a5c14a828b05322ff40f08be4afe3153481748939126005c1dc92bb07c6188c1cb826b08b64a228cdc03d00a2105421e93fd15ba542c44b81c1056e45348cd809910665fbe19a80eb10a55b1602884150fee220c44c88652d8a0cc29abc59726ad5fb680f97eb842238cabf4c21720f95f9e7b08cd884eb167c13a8396afcb38e4bf1d0252f9308247df573f86820d7a72bce570e72394a598ce911cce161c7114ab5ac1e2ad2570d02504163efa56ec4152e7d2b6e10b907089b32b8456e84dd09b22b6a570cb31167e136c570570dae1a3a441058e2295bb5f2456e57e1ad264132befd72115695f761f283f509fd5f6e6978e5103ce3862becc0412bcd5f5e2a4853b1d395f561ef83f10c855f4e201839aa4170ccc90555678a0e0ce4ab3494d929a254401a552787ce549abe8c5f92aad2c1e3d2879b160d5f3e205863aad630f74b5857cd87ca0fd427c4d679ace34e40978dacaf97407409a81331c015f2659584df167d5f1e1ee83e10a653e9e7d390389613410481c854520692bfe3cf8b0895fb2bec57e879915fd57a6034842b2bd15f1678a80971bf5254e4a98965093a255a7d4cfa91c1e397c0998e8e9f533ea481d57c387be0fbc27c4fa9825e04d47d457a3af4643227b0c3e31ec15f061ee83b0af7f1bc437987d897a308648264bcd955617544d74b45968a2f445e657bd964217445ce42df86760b7abddd7bb041a086485d57bb9c9e083c74c570b83920284b8557b982ce4ec2bdbc9072f6b4e84a575703821a5c0abd9c62307f15ec60219298af5f119cb96525589724954ad757ad8a921ce4ad75291875a0ebc2b781d50d7a4bb4266862325215eae9b69260af5300ecbd3c1e72f1150fe0b3943eaef3058449b529b80b25de494d57a5883652bcba9848107e64b12b0cc4bd2c315e8e04b8e5e81c3016420d80e0af431c248c086d30c755e7e217954f112e241abcec57100691ca6394878caf370574b3f56d588da5b54a115787880e12f43ac94cb09fa119cbc35799890a150c25757978cf24fd29ebc1c9047d45ce044843322e54dc61f193d691f74dc447d57958b0e1604875579388fa2fa29b2c5710359147628e9364af231adc35984cead3b105cb4e578f8d4e1acc2d04bcb8d6e1aa423f4b459796))))) (q (q (q (ReplayFast.packedGroup 6 0x17442e98a9511da47644ef82c9036a28441258fcaa99f533c2e692830c6a24941c1837d003e00c41bf98c50b3e1b8c37098c731820f34c64c07901c5631e49286fd136563162278451318226d44d987a5134963062e98a4aaedf0df41bf807b07991ac63588e591c8e081c70e54cf8b9a095c0ff825d0c6a249403d8a4b149e1e9c3d28a05034e28d28eeca4b149e1e645294cfb86fa0dfc67d85a91a0d275ea6789ba84af275cbb7825723b962fec5f89b4a3bb630c1be837f208616a482749d793ae1a441bf976f0706095c2e191dca5070e0c1be86d50b3d47761be837f079228fa5e6ca3b0b9e292a4ebd76f2a69095ebb7837d13ae095c82549d787e219ec1ef97a085d70fc41ef91d90e161b5431d425787ce19ec5e685a504ae0fc43348ab1250619b4a2883df06fa2aac4fc85cf0ba62a444d791dd30ca285c4eb82eb19e92f361f383f10cf6514412b976f124a0e0c1bf98c1153e072c2e38bcd052e623454889d7148e1134be258c1aede19ec1be837f0792291a4ebc3f107be0e0c01683e725fe1c848e04257aede24941f8837d07ce095c68289d71a0e19eca2849d786fa0dfc67d86f30de21bd42d48aa1154a1e841b48a1284af5dbc4eb8257318162f6c5e8aa2b1830fc41ef89d701766154321837d0706167c36a86e306fe19ec2e1869107926302c61c37d209563064cd8a4b13aa28fc2e981b51f8562fe4ca87a7136562f655087a7142562ee5028a4b0f4e293a4ebc2430636275ac2dcaaf15561e9c50b57c595022abc3d28aaaaedf1a2c061837d06fe02f41e58a46ad2f2acc3d08aaa93d3276c3d189e8996b0df465a554595661e74557539f8bf2291a7c0c1311f014a8e2508a2ea42b24ac2568a4aa1ef47cc89a4dc98072485264fc5fd135d310e4e982f113d9310617582ef13a50bd662089e705ea2742620c2ef060a280252ed54f112d24964928e43016636646218a5d2bca3102621c37f20bd24961bf905f1b920df4492837f193e02f4621809314ba025c2e683cd01de01649f490f71bbe19ec52350f780b210549cf4dc9924a327c05e8c430126297404b8dc929c2401a650d359259e17448fa4c9f993e310c52e90f71942106c0209420994329746218c9f21ee49d40968ca1003e00c49515275aede507287bd02f124a43761049006994302346218093124a04340624c9f86fe32848174c4386fe310c8178c9f194308247fd4c9f98862974020892521ba584487b90071942327c207989f30aa5f548fdc57b26cd43de6218209205d4376621902f1ab7082476a4c43811a29741be837f017a02bc6ad97c51e463b54029930a988324948354a5d86fa41424ebc3f107be616a4cfc37f06fa0f2249cca2113ce0ba450049259886310405f837d06fe47ec4928a2931720f3c9868ad50bf2275c4cf954514b924961bf837d23f602fc6218c41003e00c493a83cf21ba249425484ab150a4c34071492586fa24d42538941261a2b542fc89251246551449c50dd86fa02fc1bf8c4323f6437493a83cf07de0e041f394bb2d2e1214a6390f6ad2f0df453484a714e64c3456a85f913b22684536954583723fba93aca35093612a492eca2f2a7a24aa8fdd25d017211b493a8c4123f63a5293ac0c3205e49742368209188247ec807525d86fa02fc1bf8c4114520f3c62198b90bfe29828fdc1512a89310e620801f006206740d180de9883310c0a880b91882310c1f7965323f6030cc4f51fb8eca030c81782112033082480c4c43817231041be801f070200c423f86e10dba1b94621933101860684192989e9887053c820821304325f547e24c41817e0df400f838100620dfc7388e7f1a86014c01e98bb188211fc74a9331272a03fc93a4c4186fa39c405f8d43007a0dfc73f8c431882119c1f883ef07be0e0c01683e70abe594c23d952d24ba1da4390838910ea22048fd9696b1770544096837d1ce202fc6a1803d06fe39fc233838108fe3a5406a813d0dae4e5470a88750972220405894291bf652bc25184a1128162e652c8a65316f0e041bf84ad094224bca5d8a54b16b1b6c2cc551986fa007c1c08031021a5462aa2c3ef07be5512c59c211205d62c64a589ed05ee2882bd9c4310112131cbd9535788064d5a412c05f1049601604584c32d7d47eea9591fb300962be43c889b0e4960ae30d8427305562b627b80db09f9587e00d961f01b962ae55393b527dd2eae0288baaacd31044b3458a989724b82c53c427314b62348c186688f971f2cc0558a390ee5b12c50d8831e25627e820820d205d5ef6bc1840304d55e761c1979c97335ef45cc567594ee59d4445589d87724aeac4dcd2b0c5235fac4cc7210da61ed43b454098f321c54a0454cf939a1e9c4e547b78f6e08f242dd4cf10b5117622e847eb07703ac1968852849f093cc1d46bf836a1afaac5c25d0c7955b6122958a96c71b545b1485f90be55b232cd75f0cb1482608c920880c3018405158978052006406e5893855a56224b0c11931251b3e4a38949037225820f8c6cf037207c2c4ac6ed038a5fbac49c0eb241162460219420b11f112c2fa83c8b11b19a40e9866eaefb100cbbe588b88060e5ac44c61b0cea19a2928c47308f64942c43c68d0c7d5e5687697951fcd4dae957822308424daac42c2091c65620e111904eafbf6204bef8e3eb1035f7c55a587faac2) (ReplayFast.packedGroup 6 0x1edc33a82eb04ae24941be80a3057a0dccb008341135622ec2e340a384ae0bac8c291dd0f6e19d405d837d014617d44dc833b047e22ec4df433b87e20fbc1c0829f06820cec39891de93731edc12b82eb230a19d44e240a381461edc33a825705d646148ee8b630d1233f449289b9138b57f44d549b986fa0dfc11d88bb138a26e44e689cb03721e947f18fe51fda3b1c02c96dea3bb1edc17580a30c6a46c44ef914786fa3ee25b1c7b701760bac051837d0de22d8c8a398552aa2277c7dc51478f6e0bac5b197d48f6f1edc89bc3f107be19023dbc2eb04ae0f7c1be801f0f6e0a4c14598550d6226ee0cd80908f6f0bac8d88cfd0146095c1be89e3048a06d44e48c7f19026154b0042eba26e33f417580a30396095c492837d048a26ec50b80bb228e3414c2a97d514424a0c50e87a50f32282c3db8a24a28f285c05d8245137619d41be823b228e077cc4280a51b11451e1be8c8130aa273cbea513799fa0df481882071f71341e1c1837f0cba44da4efc1b5036e277a67ec37d19f9304e5028c130bf2616a4e7cc13139d0bae1be82eb19fb095c80f4c138bea17ccc5d4a8d951a2afc3d18a86951b1ea43ce8a88939f4e7cc2d49b38f521eac55b498f951a2adc3d58a8692e3007c01880e28f6f1984228869e85d7092c05142c5893a29a20cfca931ee1028e16280a30da61bc41f883df07060df400f8381005a0f9c018915d261a47bc14592ff2ba1028e16280a307e20f7c3db819f280a18fa0cfc92505d6067c3db8971131e26cc3018a4a931f1e844db860314a525c61f883df0c7d1ede0cf82c5124a18d4b4b82c505d6028c12b862506fa0e04379834b0e42477c14b8923016208da0cfc19f05d6265450b8603140917ee36e8c12858b067c175892512e20b122f3cabb0f3a2ada162c19f05d62494c5f89af0bfe266a051c19f05d6095c492837d004e0f9c1628995131e179c4da98c50f5226bc4d286752942028a2f3c2c5135e249412b82eb033e0b144ca85e70de20df405d98552aa240c417c89908bcf263c4ca837d004e0f9cc5f89b30f561e844d289b7135e451c33a80a3814622ea162c19f05d6249416285e713761edc2fd89d68f6f24943db89cf0de6615405d89c88f6f1e844e486011395179e162819f05d6095c492837d0bce341c67e86f10f6d341e1be86f30f6d33f61c1837d06fe33f450b8a25017619d48ed98551426193c6834cfd86fa47743d08cfd155547761be8ab319fb02ecc2a824719b931061a6823c8bcf067c1758257124a0df401383e70bce17ec45d80a3188232d455b87ab0f422a1ca508abe996b249454687a70f3a528455d4c41924a288450e87990f4a2894a508a0a858b067c1758925058a25c62fd985b0c0662ea2fdc3f107be18042fd863a91773b6cc41901e858b095c1628971117602ccbc64971833e25c24c9c2cd22b925c6bb5837d2062251e62089ed05f22742162c37d0d61067e175819f058a251a2f3c3f107be0f9c33a866d0bce18ea4a3c3f107be19042fb97d4858b067c1628257128e0dcc18b876506fa007c65a92c730a9251e14f829530aa5dac018801f067f0684163c19b01b9067e175825707060df41bf819f058e26bc05d86750c6a26a48d8899103763f2c640985506e60a6c2e5833e9247080467e47b799666152163c19f05d6249414682c9136626bc33a87b7136e1e7c8ee419f85d6095c49289b5135e19d4a6789b30f321e944db89a506821e3c3c994a10e261cb4281851b12e2264c4d080f3033e0b1c2528922833f0d041b9819f05ce48244a354cf85d626bc1f883df0be6190a8eec1a713492a363d387a9150926ae01383e70f97064c05145c7939a273c3cc89ca867f26ac1be802707ce0cf41a0833f131e26dca9380a30c9e6282175d8c30397095c1c1837f0b9a533c17587cb23ba18d4b018a8d0b8e175451f81cb1335580e1c1837d06fe2a8454a85c3039619744d989cb036e09147e545c785d64774a6785cd04ae0e0c1bf8a8d0baa171cb0198cf8cb6170ab01c9ab00f607fa2e3c0bb124a63443d0879f319e171c4d58a7b2c06112ca93869eac070b14b0145c787060dfc37a85c730aa46161479184b1a30e0c1bf8aa5039626dac67c38306fe284c0e58994951b18d405d892507060dfc54686f50b86171c32d9855051e0a6c54e83730f4228428eec37f0b9a0e0ca6782eb0f96633cc6885c30cf2196c492837d07924772c68c92506fa0dfc5508aa30baa1e945468a3f311e29eac67c7cb05d6533c2e68925319e2a84c5e8aa30f4a069c53d58cf87060dfc2e1838306fe072c32d89b3136a1e644db47cb8b9a0e0c1bf87cb0b8e0a3c90958c5936a1e744db47cb8b9a23b437882eb0176533c1be89e1319e46a4369985513561f2c0da98c51425633e2e694cf124a2a8cc678aa50f3a451450958cfa99e2a8c17585cd07e20f7cc678a1316c6190ac67c92507020dfc3d48a7b165e2b3449d8a5f093e29bcc63c51b09210bae2e694cf07060dfc54f85c7051e0bacc6358cb834e5f12a67d4cf0b9a0fc41ef97a1319563362e889aeb197533cc63caab0dfa2492c60c6f30e4246ca365c2a90d95533e12b85cd318207fca6798c700f62f32c63d5873183533c05d85cd04ae0df4bea98c11352173c4d986f111da4764c2a8991059206ec4ca98c585f23f62c60c5cd06fa)) (q (ReplayFast.packedGroup 6 0xe04277896284a70e0c1bf8a3f23b6266a0e5c82f108d06fe49287a70396259a0c8c1910cb61984c5e81c513ad06460df892530b60e0c1bf85cb317a07140e189d7317e0d2c129415f924a1e9c1a7801f006204b418089cb30b6263c27a85e702be037499880df0d9e27f4194819113120d342908b9708c106461be83810232217c268847e82bf04b449289cb131e13d42f3834f30b60c043d3837f032226244e6832d01b22f8c4f2815f14e6097c154958913fa1bbc079884b109a1cb43868853105621acb87850302de0d5410f89d6939b0c04096801f0062039453286cf09be27f4194811910bd272e096801f0062272cc03930d01c9272e096801f00625c72230d8bd13961bb4492898f09ea0d3cc2d83010f4e0e0c1c084d108f6468c4fe82610652057c06c89410566217c08c8989196a11843308a7313ae03b40e2881710c246720afc301025a007c01889e501ba0aa4ac4884b23da60f40af49cb8dda249427a898f069e616c3d3837d070211fc48986e517365c3c4f28a7313ae097c154958906560714425885301e626244ddc34d1535264e1be837f12df11341e4496b893e28ba4a4ca8d144a28843cd8a0a9243273450b4769955e1ea454046e793264962367c3830702450413d91a28bcf0fbc01881290b22049227ac5e70f4e1e8455f44f38dba0df41c0847e82bf06444c440a38146057c09683df06fa007c04897e0839706744c7415f92421b3c0e5815f02ba55420afc1cb0ed2248436780a3124a057c3d3896f124a13cc18c86e682bf072c3b489210d9e028c492815f09ea13cc373c6df2376264a0afc37d02be5f8227ac92501460df48268ab70e7640c20e5c0a306fa25244b584f5209a072c3168ab6839725ac4a4857b09ea1b3c49089250ed2263c27786e703960e0c1c087a70f42279c55f91a314020ba418e837d03763f6227ac96b0ed22484367892509e613d44dbca810f562aaa27ac9250ed225ac367892109e6264c37984f512920e0c1c080bb0ea226dc3d589e50376264c1ef837d1fb20ba44fe93dd228126de52c8a850956127449a953d14d1264e4c98a890f422a124c9c7ab0f462aea4b5c76912421b3c051892512d613cc36989bb139662644c99207134a1e8c4db4993932626ba4e6cab30f462a024e5c6f112420e0c1c08751051645724ddc96b0d9e248427989490af61da4051892506fa26ec4ef8c7e93771b4c378838306fa0e043a891b331321c9c4f481b91fb20ba44f987a3140525ae4a489bb13ce293c4b58ad5136925ae49081b9139625ac7e149cb87de0f7c2e68acd155e255427b49bb81460df4826862d12931da449086cf014624944a4838306fa13cc4dd962914f21eac54a49bb87060e04378895914f21e8c54889bb153925263b4892512922a643d387a915222a544caca79147625561be837f0bfe112c1e44949924a0df4051859d0396273a3b4c1cb014624941c1837d0ed216842ce86db18251da649086cf039628444aa89cd144213cc27a8a0b140e1da44ca91d512911da60e58a11139a2884051837d12aa413405d89210d9e0e0c1c0876913961d444ef8c808ed3072c4e68a210d9e24842798a0b0ed2274c0dc91468ed3072c05189250dbe55443b48a1d0e421e7c51249cd81460df4316904c93970c643168a209293129c50e49218d9e25240e589cb1442028c3b6831913a60df48db89211421272e0e580a3124a0df44e5859d14225e5439c904c9397072c49280a306fa1ccc826862d182628424aac1cb142d25264aa8948938b0e041bf98c692ab2494051837d209a1ce482349498d9e25544a486cf12de24924d9c6e30b4125be4d9819d150d25ae2ff8aae92c71b5c23f495987060df44b149498d9e028c1c1837d129225644b1c6d50b4125261be89492aa125664ac8a991242279a4acc6cf12ab028c1be876d1293054cbf0492186fa06ec7dc46cf8396028c492894b12b224844b386cf0f521e8c4b5896f0da61c843b346cf9242259c367930d12911b3e4ae801f006209bc06e892112ce2564051892506fa2cbc5fc922712d61b544b1904d0c021ce43678fe6924325640e5894b014624943d387ab0f4225ac4ae896f28161b744aa84ab1242068c4ae49598396252c49289b912b2259c3d5895d09da255425581a3124125660e5894b1372028c492838307021bc44ac895d0f46258c4b789bb81761d44c4c49598396252c4dc8bf9124213b44aa83ef07be0e041bf95b50522125424f8958937324941f783df003e00c44b584ff0f4e259cc03971c9357127c53847b78f3e2aaa398c925003e00c406e80e5034a601cbe2433d867a59f2175c01f00625c7a0e5c0a30d2e0bac1b4837d03950bae34b80a306fa0baa34bc3df003e26ea2c8c5210e190cee1c1837f319d0bae7198bd1206108fe1be904c83975fb482640a383960df482591dd16c60bac49283830702028cbea859123460c2a051c23f0146477434b82ea8617069c12bc25706162a243cc8a8686171e7c3d28abe84af2adc55d879b150908fe05182e723ba2d8c3db867501760bac12b892507e20fbc1ef801f07020c2c18997d5012217d419d823f135608e415181a123be1c4c39895f30a06421c0bf81a70b8e293c3d2896712c31374bf245c792fe25744f98961126908fe1be823b117627344e587a5034e2702051d1dd16c6) (q (ReplayFast.packedGroup 6 0x16142c390be8d2f0df41c086e508fd149629289388cc30e0c1be89b28a4b1494621465fa07a51bca3594948be71bc437987da82bf057c53845eba046088c76f420385220a84101451db172147425584a91509147649a851d1281171e2f589310b8e24ba2f5c5eb0b8e128c52c45eb94d212a452a45e781f6172e2f385cb14d212b453945e7926a2504250893081f70fbc1c083e706fe124424a80fb0a6512661c0837f01f612622e5c4a509462a122e3c49f093624d22c8c64f282903b607680e9144116261f883df06fa19042ce452585f60bb44e8452187e6197a139c29904e5097e040825e8a3b129cc5b44f582ae5572277c381306d13761a0881a88c31a145fe44558aa655ca1a3c04107150ce63cd95668657109cbcb431387fa36ba128c2512e150c2e20193c08613117c2924307885660b2074c73301d1026e01c809a85d7102cb7f42d79aaa1c1a163c41b2ea50abe215966685570f8cb7242a987c24e2a13bc67d2cdd09ce148965484c30f8c9bb425f881e201a12ec4072e8d095e20397448377154cb71419986ee57da0c8c0790795057e252893c8233277c4d481bb132103a6076811902be03a45058a1703220b3c50285ff2425064650b8927032212a45034191837e2812074c15f01da046412e80e9144a271450481a3140e127c493415f832204640af832b2faa1a5cbef419182be1a5c1f883df0c825f7a0afc36902320b24aa8815f03320baa0afc36904b20464aa88730823324940af87a501d203b412b8a2514160464386851b141212940d18926823324940af87a501da095c505819501da095c492815f0f4a282c0ce80ed12ee27b438c894b3162482c08c886110c6213c414813709be281c0c8892701b2274c157958883230ccc13080e901da2894492985b0322527a12bc92502be1e941f7803104e604b40d382572f8a0d040c981a112fe049449a830904be27cc1308719066660f42e388610a06527caf98b970cc229ec0e289c084e7069c0cd895c831f1fbc082415f81d203b450e8abb0682057c15e818f06e61a5c189896707de0f7c0d38a8509fa25820c7c0ed143a249412c98ca82bf27940768a1d02be0c1c139415f81da28744f281a702be063cc49894084e7066c4b3418f950a03b450e80e915760fbc018818f03322624092896709ba097c16b89fc84bf0d048e2415f81da28740748abb06820fbc018884b23da057c4a0818f033226240928967307a47144fe415f81fe03b450e801f00620b1a074c0ed124a1dc4074825702be1e640d38a1c83e355bc905415f8ee2249407480ed06162882074c92502be03a40f8825d14c24c3413989e70da245143ea85cd04be293a139c92501d207c412e8a610d92057c8a287d50b9a291c12fcad50bde249455786eb0e2a278c54889af153e097c15581b90ace09dca9e8a7108aa1fcc42588c104e61cec2c4427788ce25c20f8caaf0f362a02074c15f0e22293c19589250f3626540af8711124a1e6c07481a5946a097451440e9924a1e6c0af86eb07020dfc51a91450bd2180451f899b03864c344ea825f055606e40d28a2f092a54f428e80e9125625e413b833922a90696492879b146a127c0d2892a82bf1dc407689251292285c4aa8a0481db24941a780ed0ee21e744a484f52a8a255452740ed869e24940768abf03e2616c55b82a91532057c2e685cf067662f20afc0ed157e24940f8898f069e2adc15a82a9153262ec4e28a7530b6112c1be837f02be198423089d711a220e4252849d0792250c533860301b262fc4f381b93095057e0768abf124a07c44c7834f156e0ad41548a993176271453a985b08960df41bf83471402129424e83cb0792250c533806d0bd6180c06c98bd317e057c4f34461b0b6191c330865b13ae62f40e2877c855324941a781f1317607c4492898f069e616c1be837f311d07c6076892503e20cac3b48a4f0bf2264a0f8c0ed03e22aba12ec01f0062601cb5e82a912d107c607681f10bfe293a0f8c0ed157e07c455188ed149e2b544f38a99268626d20f8c5e9067506fe2ff8acc82bf17440e182e903e103b649287a902be06fc12e80ed151a1da4b8786a7240e13ba076c25d02be06fc23085210b2225546838a53138a5c3c35387130e5a489c903899b145228ec4958a2f13de28fc15881c30d9203b4377845504c20ca4a5f45918a4224941c1837f2a8a298454889c522761b245238a71153e2b543778455319a159c4d7930d13c6097c0dc86cb109621443f988c50e6a1622290c9250daa489c195954514c224f44e289aa84bb057c0df892504ba148423085cb0b2255144aa8a528b230fc41f3837f138a1644a5089bb0e2617cc2f391ad065619b22f9c3e7132625542f78ab88bcf191c523899b145228ec51789ef0cb61b2422a8261117a28fa2e5cad514a626ec3539207148d148649287a90b9513be29084ee84bb057c0df89250f5209742e5ca8d0ed2561c2e584ef89de0cac53c45cb924a1da4290c5ff146913be4d288ed0676276c9a18a7a88c30df41c086d7055226e423f425d82be118412e432b8be64a0a12ec1bf124a0e0c1c09545139226144e2832b14e21bbc07984ef1522097436a89af244e468c15881c1049224f44fc826105da60ec40e44ef948e2b544d7930d056207044f181b923a511860af81bf12aa06744a842a986fa) (ReplayFast.packedGroup 6 0x3a4292419181d2036c076837d06fe4a0c013819112de1f8a0c8c02706fa167407480db0d9e03b206dc0e9034e064400f8031067e0fbc1ef80db09fa1a5a152c44d05f109561be859c837f009c22682fa8323007c01881a10336037a074c191037e009c22680e90dba094e1c0837f058a62e428e8a85093652ec53940e981d206440df8027089a113c15283ef07be0df400f838107ce0dfc12a825331820a64515849504860e9c1e385cb063203fc96380b90162063427a852f28de0dfc5ee8c07184e30d401e9674874f0e041bf8299092a0fc41f783df06fa00b465b80790b950c662e580d5058a1cc212ac191037e009c22680e90f7603ec0d085ca81d306440df8027089a113c1f7838107ce0dfc492873504aa1c84b9f80e9074e6302074c0e9032206fc013844f089a249439a86dd03365f0a074c191037e009c226844f124a0954379872101d21cd4152801f00621db4279831701c90c061c1837d316906feabe86d30f6e06440df82cb889e009a0dfc1bf124a06441658920837f06fc37882a503220e0c1c0874b1456090c05c97de837f1b4c0c883df037e1f241f387c708a61914152849906020c621b9c5f9004d0c1608c89471c3506fe0c882a5313224940df82cb03210a960c882a50597113401342a5854a1c8416587a506090b2e1658925054a1c843798191004e113c39a83412e7e141cc2a80c303361c4c1b9450787de0e041f3837f074f0a640c984950a5d0b2e15287210de603a43ac985709e6007c01892812b990a9616587470ea60a94182828b0e1e0b2c152819107be0f9c346845307e217e4c4342a583220f9c165868d0eb20fbc1c0825301f613cc29683a730ae0a940d0949c874f0df400f819b258d0b2e0c889250596009c2278254859724940c881bf804e113c283419186fa007c018837f004e0b2c1d385910322249437389210bfe06fc1e688ed319106461d382cb004e0bec03c81910eb21da224cc38306fa17e42cc4191874e0b2c2c8849904a60c0401382fb00f6064417f8319aaa2251c08c8fb6860309a43938304832316441d384991aaa0b2c1298191004e0e0c1c083190eb61d2c4ac8a2b04860c0403d811918dd1266013837d06fe12641e543398db60ce224cc027074e01e43e384988b23066c0c84507aafa24820c8c027003e00c40c882f90a0e1bc406e80e90e924c32283c3a7004e0be424cc2cb0bcd0646013837d06fe06441d382cb0ed10e9e018819d004e0be400f85fb01bd0d5e301976e86730e0c1be87d4860b1bc436991b286030f7c00f96fb0123054c04842ff87060df4b1442cb804e0df41bf82cb0b420a6414591f905f254ec57484ed0b950bee1bf837d07950be61be837f03210b2e013837d06fe0644379872101d225c215cc99f004d0ad61f783e70f0214b2158c2b114420c144e942b185fe0be44f342558e222aca129c7350fc22492128c25112fe14144bd42518a0e143453441a5844661fa074c38307021e6a069c077059500ce36082b511f61c02013ca47017603a40d2802700661ef438380ec806706940198a34804f281451a8a53004e00ce5259215146a0dfc2538a2917c64a8a013c7a3124a00cc00f802700621f1c527825106020bec4a689d501a624ac06d84a9145109463d189250f8e293c12889150fe2244446c8715229228a4a0182b10566266c49586012a7109469ed83390a0614144bc8499145d03a60d280e904a2068452380bb0e5a6302074ca4f01d209443e081a5146a068490a4251834a28d407d8a2f0946068449541a5948e06944cd825306ae292c1d387970fae1f343e18a05149e294c38a82550bee0ae42c88251137d0e9e0d2899b06ae292c05d892501d2293c0d38a050f42294cc6086dd0fe50d5e3e89586857303a43cb86c107060df41c0891111b21fbc51486e108fe462c26886250e810946197871501d21e5c1c0837f27b609441d34255865e1c5415a80e90f2e1be41c0837f14762f3436188f9118e2434c2693db074e26fc128c5030c8e12441288a2f0a1a25e20d2c1a514960ae41ab8255149e1f34492881b0f4209245299405137d09560d28a4b14760e041bf80e90f2e1f5c3e18255140a294c47c8249118e24344df93db1a0e140c51f84912bea4f4a1abc81d149e03a43eb824b14090ae60d28a4b057200cc00f80270062201c40e8a4f01d21f5c3e18a0514a60d5c4a687f306fa0e0437097fa86af0cbc38a80e90f2e1b041c1837d06020d5c436886b11fa236438094090e86173451486252315207605d87cd0db62494c608a530f42206e0d38a04900f06945258a3b100e206c2fd8a4e90370ae4019801f004e00c407487970fae1f0c12a8a0514a6240441b832f0fe227541ab80db06022532403c1a514961fce51487ef893a12ac92e41a58a720e041bf87d1034a03a45278bf922ba24ac148849512d51f5631a85f50b311edec6087a5851654ea3cdc2670dbe1af2398c73131711df639086d325d51da607d84f30b8d1cd64db8a16858b1474c5c953d05891cc6542849b14e50b1625382c48e5b1b74369851c8d871b0c2e787008e27007c018926c8e231edc54047078da663022fdc37d070217ea2d0c6dd318106d60ec838306fa046436d85a10c6a06d44f146d1ab323902367c37d06fe1a1c34683c889a7134c42c46cba156426c2d490ae8d93)))) (q (q (ReplayFast.packedGroup 6 0x54920ead24709c10746b088ef682974e94188814a839f184c9b541bf88ce257c17c41b9828e130c065937d295610248e541b5880e452c9a64191857e4e420afd18522fd046600f81cf03aa00d207dc01f06960742076c01f24a65d7c1af40e9881e52d206ac53b090a143a051c377096e4a32048cddb03c2360202ec05d03ad00c6c3b87e2804f60fcbdb947701e6009a016c42307f60edc1d796f50759009e19a954a803f00c4051801f005a009c1be837f089a0f2438183810632024401880a3003e00b43e88027054a24f424f8a60812300c4051802d06fe0e04048855b0921024600f802d0062028c3e88a70805b03a400f80270062028c01685f90bfe1c0c07d80ed012203545388a810946126c49e80d914c10246074803106fa0dfc1338cf919fe31fc242809081db03ec00f86f10062028c15a80ed236503ee00f86f10062028c1c0837f09220ca407d402d804e0fc41f783df06fa00b41bf83c9017e32da074c01f004e0df41bf807b0c0a0f3a06ac01f0de200c4051837d06fe1c0c8d982b501aa3f8c7f4848514e1035600f80270bf20462048c9d914da06e44d0401f804e0fc41ef837d06fe007c06a809101d211340af863b0bca0f220afc091003e00c4051838306fe19dc34385c281d3024406a815f003e00c405187e30fba1a1c19d409181aa057c00f80270062028c04886cf0fc5024600f80270062028c3678091004e0a9449d8aa102be035401880a30fb627142528a6e81ab057c00f809101d20354509819104ce09a44f082e913ed064604880d5032229ec00f803101461d4c1f7837d07ce615cc6086f71ede2a9453785051a01064604880d51542007c01880a30c4a009c1be844d0bf6248c52f98570dee127453740d5803e00c405187590c4a009c1be86f530ae248c22680d482bf007c01880a302be1f3c3ac81910dea06d20c8c0310146057c3dd8091154a007c3ac87cf032206d606a9856832300c41f7837d07ce1bdc7b78d01032609420afc15f003e00c405187c5226d057e00f8031014644dc34382b9004e00c4051844f089a1f6206ac37d01a9036e01c8aca81ab2ba412940b586da1f8a048c0b501aa007e0af803106fa036c81883df003e00c41be80912fc1057e018823e81b700c41be82151f71035601880a307e20f7c1be8625310e190c31f89230cee1a1cc2b8cfb1a0902d6013803101460fc41ef80b501b602d406a803101461d6c3a3802706720df41c0953501da477c1498c812afe06d206dc6cf0c8102d60af80b501aa0df417f978f0cc2036c17382b105be0bd206dc03101461e5c55586bf13c5035606a80db02bf009c2fa825481b7035406d8027135e17f42c440db804e0ce464f830081ab0354013803101460fc41ef837d01b619044d785fd1a063414c2b40ed80620df465940e98062028c3ad837d19ea33dcc2b40db804e00c436780a281ab009c01880a3016a1b3c2e69534816b173412a4079881e246ca404031816a00c403d8026806306fc05a803101d2036c07680270fc60d6c3028078816b0bec1bf8381016a52ec06a80311502298424d8a70816b036c074803101da0bec3ef8027065e0b2c05a815f0e060f7c1f881910c7617cc1c0837f06ae0f1c1628c0114550d5e06d80e9006203b417d87df059602d40af870307be0fc40c8863b0be60e041bf8d13058b46cc3c08491058a171a19fc53d2f150b161c180e901b603b405a815f0e060e0401882fb0fbe468c16583df07e2064431d85f307de0df401683e708fe62b4a9682c520790bee05a80e901b603b40af870306fa0e0417d83198ac211fa17dc319006224f40188a61093e0bea194c781092a0a648d942fb81d2036c076853905960f7c1f88191006218ec1c0837f08da0ca424885570aa6009c17d8c332206443c79897b50e490ca60188a70859700c41c0837f059652ec06a8a61004e0a94538849b1501035605a80e901b603b40af870307de0f7c1be838108fe035427e8319854a009a165c03101d20e041bf80b501b603b40af82cb092a1c0c2f98299236612443c0855b0fbd0b2e19783190596070c0af80b500620ca454f43198062036c50b42cb865e03a406d80ed016a057c381803106320b2a197c031135d0b2e0188191127a03a405a80db01da057c1ef83f10c760f9c1978243059629c42518027150217bc3df86692c2208ea197c03103222a4405a85cd01d2036c07687970b0e0d72194c5ef004d0c661c18381065e0ca455991a313f1057e01880e901b603b40af87da859700c412489c8816b009c1ef83f1032203a4018863b01b603b41f7838306fa0e0401682b9196e0c6422680b50182555c3ef80790dae468c23f82c509fa05741ac407980620ae418c9557005a0fc41f783df06fa009c65b807912e100c616580310bfe009a165c2cb057100c6013844f006203a406d80ed033a15841be802706fe54641e540318062094a182c03d15b90be621e93b7284100c6013844f05f2119c1ab837d003e0e04018837f07960cfc23f869712264cc409688ff0322036c09e80b3029e0b8c182433f81d2036c076833f0ac21f7219fc0e901b603b41f783df0f8648da0c8c191067e17d4013433f83220cfc1b9815f81d2036c07680270fc62aac15289c502bd0cfe0c880e901b603b41b987da863303a406d80ed004e11343f142c581b6) (q (ReplayFast.packedGroup 6 0x3d7c302902686735e0c54b432f838a41ba0e3c0b3038d0bae217832e838f07140e3906f1982363a0e3c907113221dc0e39483198235b20e3d5dd1b25071605980b70fe607140a681c705d6186c33a83392bba0fc48a6954f270a0fa4217816124fe364419f8d5e8673363c17581c50cea071c3f983390cca1c9498194e72cf61fd43dd4665870a103c21b839f0db10ce601e8159038a19d430d840b00b20534043842f07be1e6cbba954f29ce0e2c3fa84670af6522cbe780ff236a006a175c1c70f6e206caee8d94838f1fcc0e285cd0dce1da433a81c71b12186c32382eb28b652b42a587f085d7020c1c08fb8838f1da40ac81c50cea186c20586e70fe61edc100814d010e164cb6b97930d86071c900861b1132225c454914d2a9e4e141f4816124fe35a42a382ea838f0fc40e2861b0cea5b5c02485932fa605643db8201029a453419c954f270a1bcc390877d0cca05840e347698dce1fcc3db8d950f6e071432385cd2402020c1c08fc48dcf1fcc3db8201038a021c3b4881b0c3619d40ac86e70f92164cb6b97930d865c046e546e7838a1edc10086e70fea1da440e909122c23f9a40ec159038a19d430d87b70402021c2c996d72f261b0c3ddc7bb2e0242c23ddd1611f7d1b9e0a6804902b219d430d914d11024e148a8850102c2087482385a50b265f4cb6b866b0e421df437981c78dce4b3430496e70f0a1eec3dc81c71b05206e3db90708fe7103c05387f328623b823f9c0a710361edc0e2864711361fe43f9881d0cea0e142078437073e0f2c1d181091a8920762e68efb05fe355a40dc0a7081e206c40e94311e1920762079431080a1edc10081c5010e3cc46a887f30c3619d40ac85930fea5b5cbc988810d86400240dc89b0ff2326c7778d4b22c23b1a403cefb1aae458476846c3885e1e6c361876b0b6a4e023f9cd511dea458476647b7816602dc3db47f1a0920b1c82847b78fe21edc64d81c5100e1fcc6c24807900e3624207843d112e220428085a5229a4e140b0889910365c046c8481b91522a4c9568d5f1b3212e42a587392871201eaee8e451f711fce2079191203d1fc631287f12c22351a3f8c7b72bba326c3f7c0a71db51ede64d87b68fcb5c04813479b885e1e6a3ebc4c707f11f260598db4838b07143e480b31b2d1f561058ec08f93071405980a7016e1f220e2c5cd016e07123e7d0bd15263dfa3e4cd853156351a0e2c0a7038a1f2476b8fb5204a329c651835924011f267228c511d81071666a87c91fae42dc77e81c524011f267e3840f22c21fe444d87c9240241ca3e4d4311e651f1ec298eda85ff00f49f2950903be0bfa3e2c245169d1f0630d867526451ef630880848f6f411caf28d8e8f4b00f4a85479b898e188c1fc472f9d4a1cbc6a042ff807a103ca8481c305fd1da6205840521d91476219861b0cea514428e4743811217ea3a0d24b1a8106d60da8dfe8e6b52ac7094731a95637f2397cea1267639ba396c42f097a3dbc20480870b96188c0ad925126e11c9e30d92f68e4758447734715881e010c9b347138e7206dc9604711819660e485d470788ea0b6c944470398663b42380c4672689171e06593730b8d1b9e5f4979325491b661e583a391361fe4029803d2626226444b887711020e2c63883a28d8710bc2f386c28d9f16d4b7346c3885e51448b883f88d8318147bd4085810a421235fce4d1c46458c69c46978cf61a5a269c4d30c5d1a5e3a793fa874b058410e83a4803f007cbd94639803e18e2333c01f3069198600f95b28cb3007c32c4645803e4492278c01f09e103f600f80fc8c33007c8b943ab803e0eaa302c01f269d180600f96da8bf7007c65645f5803e53b22f9c01f13d5179e00f87228b97007c9f945c7803e1cba2d0c01f22dd166600f93548b23007c8b343f9803e0fe201ac01f006916263b285248aa725b4b644525ab2a2264483451d803e19d42039173260a4f7a283c61b081e241c9b388970af62334aa74505881e0422279c4bb2e25126e2a2978a85ab0b5430c4499956219aa23fd14d07e3225c90043ef8a8e492490043e791de225a1efc61b0cee0b1a19fc167067d0f1e3248858874f4db454b438388da151ca14437f80a612f4439855306fe4b121c0c03b00a60ddc44b8263038b225c0e288810dda49e21bfc161090202648f9942486fb1bd4b274373b14645ea1aec4f926e24a2ca39926886b3020c01d840f06ee226444b914d110245449c29279284a5424112864b044e03cc0f188590db20d621adc7fd26910716041803b00a6103c1bb8899112e226c8a688810ff245449c29279284a01c40e2833501e6078c40b885d105a23442d7856b10b250d425c816c86b3205c25c974286af15ec1a0d2e3307e0cd49f285ab00a64fa4483889b0ff2227c3f586ed004e08ac0f6884300e6527c2ef433b86821eec9fc433980a6453444094892bde49e2197c78331490ca625e93d4863312942ef430182b614d217fd36728421b3446142fba74e516a17ac547240252e444b889b020604048a687f90132456c038833503b6552a16fc051082a00ecc1242d38d56133a165c74725f10b1600f80cb2d810ae609e82d284c7098c13287e4856b0b9c1718ae685630d2c333823c854b1d647824255a56e483a129c167083e04c48a742518c3a4c5c5e5423f8dc2493a0ebcc7b0b6e) (ReplayFast.packedGroup 6 0x43047eb803f0e4a42dc0788da91fbe581cb6487ce81e33f5c99d8217218500561e387250e8200546b78fd100723f7c46140158e821c9439783c7007e00546d290b31fbe0f5cb6490b915263dea00ac03f01023294207843706ee231c20185931096013491f826b08ea11f4430805304264074c30902f0a96534ca8493c91132225c4f893e503b2078c0ed81af036e220413181310b4a1bb400a816323fe4f1c07884590bfe1f9c1938777094a2ef45e785650a32147c32c4861881e0f5c2a38da308762a4c44c947d1ac1212e0e297e48e830f1c7da83c70e4a00fc397840f118e4cec85983d70a8e10ec85c889910022a4cb648f7a8e4b1cbc1e387250e8248ac7e94741878e1c9439788c70e8242e4aa096e88e83164c109901d02ae2182392c741078e1c94b038d6e8e4b1d0439783c7042e084c80e815710962184b03872490c33294487967f10bf32a49dd484bac0e369a3a0c72f078e492c814472f878e407a313c4bd02a24cba26bc8bb22b50f1e31382091f723f0c313819f1f8e08441e384d7109635b226bd607263248ac80843c7a7de225c8a68aa7078e35b499d8702878f08049f788971132226c3fc8881113e22d4207837700a600e4484950527ca509403781d9049612942518fbf009a16940408fc50806164cbe9847508fa4f1c3438fc90f661ec426b83c68c4f232c39787c1033e07143a0820b0c4e217c69e88d1038a218242fc1c500a6217cc299617090237d44c18e968c4f071446c98ab0c4d23660e2805310be614cb0b84812c1637923a0c1c51d4239143a0472f8e5e232e0e28e328e5f1f040cf81c51c72071420785470876225c44d914d0ff24584105872f154e189c4688d3c8c4f189c46c43d787ae232a46ccd27267637da468c0a91be9232e20785470876225c1bb95d92c2d23060548df8909b4b2c8ff47f3952637f20cfc7f31182067c426901e918b243c80e484d918a40a410b884c918b3f0c4628fd110e6231e0e297de918b103c2a3843b11322004b1f88c3ac0e5bac41c8fd2833f23043f9819f1dde3b0c77c821706163bea460c7f304121fcc7dc82091f860c2cb9048bd8c562a4c6ae488f84123b1a425d24b1f851fce0cf81c5109637ac3f980a91a65212e0e2884b1bce394470c80a91a5e014c01d888f1c9a585c9158e4e911f014c0e2840f06ee151ca1896171132225c44d8e4f115222043fc94df23ce2a4c2d28e012c7612e404284e10c221ccc72b86752dad21ce31282010a39212e43180a90f820714425486d8c7621ae9908a8e90c707146f2485f881e4584965942486331204b8c419f833e0c647e1885f10c6082484a48639f860824b80922b21712186b80922b1d2d1fc60e28e3c8633067c0e287f110be492c4308863212e186c33a831890c7214cb8082091fd121860cf87f110be492cb83485f833e5c044288853897a10bc03cc55500f121460e28e3a909f10dc062484d861640aa425ce451a591f060e28e1686333364358419f833e41bc0cf87c10fe2411c99d8319216a1b0610b8fd08633071499d970c833f1f0418c819f212a3f0c01f97012172480444c8217100242fcb6484030d81067e18c87c10fe25c044258fcb212600fc900889910025b240cf484ba676212c7ea90bb240200fc44c88012d922a4c7be484b842e103c7e9862b10732a4c7a64837826a435218cc7c1063220a61048fc2903b186c9164319ae021f043f88319042208247f48feb085e480430d867514b90c6699d82110c8e082420783772022151c9008899112e2a4c4548f592b5e021438b83188f831fc40e287c11c8e394499d8ab51ca51f060e28e390fe2071440e8e3d038a5c049008897105239b43e08e689053071499d8e3e874b01648a6888122b60e949c2481d838a583a40dc2091ad91fce0e28e1d1c8a391a3f8c437038a1f4e04980c48f93071469647bd8eca61923a4c74909f91eee95891608f6f12dc29e952128b51da63c092888e4b369c2c98da48e43520c8264711814e3b02373d2412ea91b6676195751df9174601e976c8b5f584477d43e79b0249ec6bd43578c7e190c3ad869e868302bc772432f8ba20d02187c153061d0c668a6888122a2140410f856b0b5e232c447415b87ce516a0a5d4ab0196130c0ad8409009206340ca80dd09fa052c9be41c5a54e07120e3c9811015071605b832f038a029c76b41c5838a071c19783570fde029c059839f086e101454b857b06311996105820720790c66483889b0ff2225c440889f0fd6103c6a381eb063250922ced695204d0d5e19781c5014e3b92197c0b706ae40940e38357065e411c20281c5086e0e7c48397b7113e226c3f587f901662a5c6c7857b0db10cbe197835781660d5a1f8c7111ef90d5e05b83f11992071c0e28437073e19942ce8d6f1f9631cc2028357152d167602c839f120e5edc074889f112e226c2d287eb229a1fe49c28161086e05342ce8405152e15ec6b686d983d60c6618c80728b3b07fc1e68d730b3a2e640f58b1f0d4201cc3e887d32a3519960a681c503fe0fc42078665087a226c3fc93491b0919961f88cc9038e071421b839f03c2270c29a83cd1b6e1674a3143f1816e0714207902907e210f444b914d154e41fa1f8ccc9038a103cb80843d081e10dc1bb8899112e453444091510a0208742d2907715265bf43de8f6a867f))) (q (ReplayFast.packedGroup 6 0x227c44b821310021fac8a68881011e04b4199805925363354a3b97b7270a1404b8083350dde03cc2d5822b1086211c40b882f03ca1bfc0b685df022e06ca199c25d120e227c3f583330dfa4b442d480bd015e3562199d0412a820ccc0558ddf2d2a375a199cf3d2d2a3d2203fc703066600542ce807e8e2b11c49b6877f0fb21f7c1b7870e8b3b085c1008209120e226c10988a3203a55043f281572a821d94b67902f08061bf481397990b3a119c5f883588b3b1bf420197990152119c625835880ff0ccc3818403002a085c1008209007e173421b89071132084c400901d011e1d94096807f0e2a1a7c9cd859d19e65aca38accd910be617a381c703042e02f46ca437386e63652381c2090cb3085c8154505815e3b821bfc21306fd0cce1998015120e226444b88771102520c32c85050c3619ec6c480ab1db648bcaa7842f20911416483889910ee520c8278907113221dca41929b0a09196600a8907113221dca4180f08667005410b8907113221dc39042d58ac21d8a08fcf5115263fa208ecfed0c52405a002c90711322084400840f06ee04c425c80852d92000400280e9023a047c2d3871f06660b5222cc5970b1e51c21d1c67729990dfe30d96cf19b241021b9c0ab1dcd0d6698884fe81e3082480f401581e21fc400a80f10f81005622c80f1002a19641ac83730d160e14036840f086e0e7c1e583a3120d0dce01d81c5081e0dfc39283732b910dfe38181c5081e155439283731d4a1a041bf8715192e3a9a381c03b038a103c5ec95e3087602bc6fb93a92d8a4a1c43b91bc86b30d643978459002a090c3814715885e5dda1acc72f0cb211640788741010600ec02981c5081e0ddc38a889704c638e460a83588e8307149158e328e5f00540788725815e218a38ad4311c710dce01d83728e07020c01d805306ee4f9448386ed112e098c16f465988b203c40e296071c75126e0558de488b303c422c87c8868304d47df40f181e2337c00a40f181e23f0c04080150486103c1bb831b0682126c02c865900721c0c38a87252862225c44d914d1102098c3fc94df0dda2462392cc8f2016164c9e792c88e2b5c042078fc115263efca18862b112e226c6318c6110e11c0eb80922b1f811966b808fc3002a19643818715017a35e46bf859315262a3c6ae846702620fbe25c83ee8e2b0054b8086590e0602f420788bd1af11c0e05e8d7a8cb33f0cb80922b249635ea2c4ca931eb1126e00a80f1070302bc76043419f7203c6078849b002a0d0483780bd0702364a1a0c3410029126e07885890936005432c870307030e049004703842e02f43818d948cb300fc00a821704261c546c78adb0d1640dc1b486588e2b4cec838449b8b1203c4207904709360e04a18449b8936005232cc40f087a542444b81d9229a4f6412d438180b200fc040840f06ee225c1c0888104c65aa41ac458981e200542c48659015e00fc77096071fbe3b8cb648a931d59196632c80ab042e5adc381c68b0b26100c121831b2ab62fb49128475151d196610b86592676351a32cc0bd1aad16260788015007e14140578f0d2c0e3f7c78796c915263aca282d6991db503c60788505002a1624b0390772a8256a22c4c0bd1b25149641f822a8a0b5fa4078c01504860c6c21b839f01e21414ab1933b0b26084c9648cb11e024eeca53450581e2101c00a868b086e0e7c24d806d07965a443de815719b2550412b94ef0e524124af89050893702f46c440f181e2005424d82430636085c109903d0802055cb80804d08f2498491585950b1a3464934918d09fe068cb43875089370714bf04459817a0052078c01501e202bc76d956304bf084c76c40f1802a02bc10b8ee6802b071400a80f104be386424d84590a0a393222cc1c51bce071470c8459080e103c1cf89073122225c2338881295e46e4a21449b802a03c412f81c5120e02a4af18d2e88b30714adf8e5284bf03c400a840f0082116432c825f1d861c0c93a85250b121d6480e902f025e3d3454994ab1fa6058424d425f8cb203c422c80150082103c12f8703a8463f4235fd4371e99097e2c4901d04be04bcb20465988b203c4bb08fd488b3005446380f104264074020840f2846162442541afa8463bd2078c1af01e21f021e3cc371d3a0bfe0a89870835f06bc00a8043041603c40e2840f05fe241c44d87f9078e1164a1186be8a0f1dc49c94459838a34fc69e8d41086e21cc06243c781e2071471e801508b20f1c2078043035e03c40e280a91bca141c2ffd4231d25141e33a85068a3f508c72e4459878e005420780430e2a03c41c281c528462cc21e3c0150e2a15ec0d780f1038a081c46384071c82186c972890f1cbd06be0e280f11c8a06bc6964327a84637c20d7c0f1015262ac43140f1802a03c42078041035d06de08e81610a6103c6078801504123f0c0cf84070a4a1d94a80820d0af64b947f0419f84223f12078c40f002a01041088081315610f412f95012842226c104820d0ff203c40db8075064e067caf18d78833f1b3420783772bba11ac26d84d517ce067a193c40f0082508423395010af6097c096967f2bc635c20dbd611100d03c600a804101e2005420781afa846212a0cfc615276503c6c55840f0082084410487032842119ca80857b04be04b4106967f1f6d00560e283c71c5e1cbc1e3819f002a) (q (ReplayFast.packedGroup 6 0x4762ad869881e7187c3eb405b8c32130425f83a6804f4ed4a54401588be1242004cac300f62b12002c009000a1f02004c0152756103c004811d0a8e10ec44b802701e6186c33d805b2e02553c217819e81e7005408e840f0a8e10ec44b888100b6548c0e280051c81021637f86fb22ad009e0798005038a016c1318e2f0012100c00a811d081e151c21d8897110214042d585a5295e120c24486ef090245348a8821d270a0cd40b0889f116a1fac44c8005038a0ddc0f081e50c0a0f7c01387711bfe304472180850dfa177c3d887ad0ad20d4c42e41e5ae02067a02dc05b03c903ce00a811d081e151c21d8897110200140e280f3065e079400a811d081e151c21d88971102227c3f580050b9a07141cf83331bf2379c6f985a9265a07842ee86fd094a37ec2ad8221040a0434560433381520792197c1e5023a00140e283d72e0223020f2c015023a103c2a3843b112e22040f280090c4a080400285cd038a10dc1cf8be11a66100c19783331a82186c33d83371a7610bcaa78d2701120ce219bc005038a103c2429701074259146934333802a103c2a3843b112e220400281c52a4602bc693432f8012005408e854703ca07140028d3308060e7c21b85cd07a22f842688625040234bc0ff81e116362c84062832f0cee18646a1856527121bf41ca8acd16450cbe00280150b9a071421b8d410d3e0f5c2ad8d3a84c7001400a81c52b9638ca110cb8d00f62ce210fc0a91bd5047608e80050f910796c579482823b016c00281c51c720054ae5811c833f0014428407f880e1d64393856100fd04ae0b08734823b00140e28e3300b2585c00281c5245638ea079d5231c8101fe2cb858f071e536203cc0a91bcd016e054800510c50026004807e804f10bc29b83f30ce500260048005002a07144838581113e225c3f58881023a01e4121805b004d01e600281c5041638ba02dc907112e220444f88e91132484420785a92a46184c9f480f32582544cb8a865100b61cdc19b877b108a08a2004c005038a01e40048d3f1d2200140e280ab1bee04ac75281c5000a0164b0b88531d3104ae0e28005015637dc02c93e90029002600a8009002a1604483889f0fd6047444b8881048600140e2802782565edc28086ef0b563044013412b800a07146968005038a126a08ec1e50dfe177a004c907113e1fac47488992422225c2c0840f0b525a5430993e925825c5493e86510012085437e86fb0e360cdc3a2877a81e7241c44b8881113e23a420785a90c264fa499686510a12002203cc005038a01e4717407f800a071471f4079800a07141058e3e800b005400280f300f22424098803900a6020420783772c0e151ca1893c9112e040c080914d04c654149f29477270a07743768b3480f303cc0498005007200541cf84370b9a01b41e8805300fe071420780792c0e5b1443b811d0c36031433d8fc1085e0f7caa787f5112e01bc21d8441095214e4807838928ce242cb48411d800a005403f93eb00f2581c80690132a82566203cc0f301260e7c21b80150b9a001403683d10072325403f811d2c0e231c077812b00f2322ca82832f27c901e621780f3097a01e2095d00912163fa208ec39f086e00542e6800500da0f4401c8c9527d601fc8068fd712160472079c07f000a005448480f3026200e464a8fdf0256087c46140f3800a00e400a8c9527d601fc079812b033e0e0476187431fa1067e463807f070104ae002801500fe00e464a960707023f4a079cfd7015e3b4a074c0cb229a2204aa79151270a14041f4821d02c216940a284990255001600a8333033e480444b88810a0216ac2d3914d22a24e1419a88991152151c94d80050486103c1bb822b1082211c41780e90c560214ad78717111903a6199819f2402225c8a69151270a0cd444094af01e603a40b6421f815e595a0cfc07f1f7e005419997b7090260fc0b080e92536001403f80bd07cd03a6b808332800b001403f8fb4800b067c31280e900fe00542078907113e225c45a914d11020ccc94d94772f6e4e142808005043a087c11086ef01e61694b808fc70c36151c8f58fc107be10bc339877102da047c41684030c0a31847ae88170dfa0d4c3d84005841a00120cfc07f1f6a01fc0cf40e986660dcc03f8fb52e02005494d805900fe241ca3b80e9113e08742d288b50b3a4034804861b07be10bc80786730a9a1bf43b8871f848e1ec22cec015120e225c8a6938502c25edc2409701253601fc7e3927b0b390dce03f8fbf081e005403f833325365c044838897229a4e141b997b7090216740b0927a8b3b01fc7e04373a02e404cb13922b1fd90cce03f8ec1015235b203fc01500fe079ca82407f802a082401f807f0b3a0ccc207803f00fe085c10094230a8e10ec44c88012d920dcc0578edb0e3e100c973858f04be31247568d470d2e4f34a1b471f807e103c2a3843b11322004b648ee91d5a0f5c6224703a0722a4c7584333802a00fc03f82090666167694d92012e02226444b8801229a2204b649151270a1404a5780f3066a16ac0e5c22b039605b2199c2091b0a02a476b407f80fe0ccc05e8d8e866701fc08bc209204901fe381801500fe045c199861b0cf63364b8082132f3e40e2199c1170c3619ec66c8213015e3b620d9c4030eb21584ad597bf277a190208bc209007e02041bb89071132) (ReplayFast.packedGroup 6 0x1e24aaa98968faf029482945538aa648023e4c0bd0d8602947dd86fb814a1bbe10490208d87029471a415b8266056a307c43301121bba2b4c89911520712154c61b085e0aa41fc44c5ab2256b224cc13502623ac222cd58d09360d7cc52440b9cd238944c68e8d1c1a11b40219816850319dc3ad9872829748ac22c40f59a4e025c6a540d58f422c0a052c0a5016e15a407a80a50c3619ec66c80d506160014822861b014a19ec66c8d2301a903d60028e37000a55e2074c1331c110296002839f014a0354074814b0502102c07a90a88817001407482811b3e014c0a580a501aa19d437d861b082e12dc53b853b090a53a4443888b02c2029c45988131de6143c97d87711eea03841f493ca850302940a580e901aa0e7c14080f58816186c043842f07f2131433a94510f36056402480a7029a2ea48ef97cf0d861b7cbc986dd0da60f2c00d80e50c0e183cbc680f48503052c07480a7050201640028fbd000a418c6c687510f910a0600287d71d95052e24c856881d302cc05280d5267619d437d8499000a38847328043029611b41c48875000a186c0748280829700147048e2101aa4cec73280430cea186c0548def08da04a41c48e83264621d2052c005204600147de80a50932052c2b4861b080e021c2e580a70faf00146a78f2700a61eea3a8c88b0ffa536a052c14b093200142b480a51dbd052e0029023080e126400287510c0a1f5c83180050296388469b803b03be29dc965944a8faf00143e7c0b31c6d1d4630d8407093215a404385cb000a418c09487508f9329dc6c64751800a3d9a24cc4990ea104a602c81288f833ca437e8f2a88b3011c08681512d0e11e4930849108b11ef609892548e5f1cbc91f47b982e60ae23bdca931ee91dde0c088f28e8322c4283472f8bce4f322d3c1532069141e21981610142141c2894281815202cc6f74129acb64bea06ac00520c2169c002839f0e820164397831b01aa1ee409482810cf61ec43bb803f0f7a00fc02c80050ef6094c7b3477b9b8a1d8c7ce47779aee3d547ff803904a50a066cf85ab2cb23dd2094c39f08062a5c18d80050502419409e867b0c36001407487ff0fea1f04065804d080635dc644803910ca4dbc04780ff025204d4c3280dd062240d2140c39f08062a5c18d841b000a33a46cf85ab26de00e49ac8281293503562d3872f06361d04002839f0eee035433d877b0f62419420d8005016e382469b8e212f523a0a3e0d3491b191ec62018a970b1e013430d842f28a262943c493cd07a2622a3bdc0050f6219ec30d8005016e34dc710934901d21fd206ac39f0e5e1ddc2018a970b4e0c6c3a0841b000a33a406a8d9f0b563f3c043803b29365e0c0b090a902ce3dd49b792aa8eef02f405980d48ec7079cb2c472f8e82024c002839f0ec61dec3dc83cd0eee001482280050e5e40d409a8ca123ea16146bb472f808219ec002814f15e61cbc0988d652eda3d52397c67b029e2bcc30d80cb15260b64074887524860d1c26d84df0af62e3c5d188cd0e5e03823decf9f04a644523dcc0bd0ec51ec605b8e848ef71d8c05b85688eef025c87146ef8806186c969863f0c8619dc3774741800a1d043b1c5a70ea300148114741815e3b7a2d3c7411936169a2edc53b2571169e00290610bb6169c3a0c4990ad1169e00285a71fca056410390348b4f169c02c80050166478c6c646fb800a4182300c2091fc9176e00290648b4f1bec24cc00507bf08247de40d58c361bec2b484270cf21d0406a8d2f1ca2553c3fa93491c3103563a086fb0ad2126406a8d3d0cf2109c30d80592a9e1fd4a6d8fc281ab15a433c861b084e0ffc070954f0ee21fd448b85db0c7618041ef87b501c21dc404980d50a02169433685a71689035620d8887116638e471d84b701a9180639987632e2e350c9a48e2c8bb715a433c84270c36553c46980e101260e7c0ff87510c020f7c2ed85630655176e2cb857b0cf2186c21383ff071e11343bb86f90e1e176c14785a50e491dde567899d0922117c1fc46018cf2109c30d849b0c021a8c3bb460187fe109c30d832b132e18023bbc6790c36109ca2883ff071e0e44226899d01da186cbc18ba907f112663a08569093245b22d3c1c90e4912662bd85a7073e15a41e7839f0cf2109c30d849b314e15ec1ff832b034e15642b193f901da1a8c55684988ec7388c9a48d388ea316740f08d2a8933350c24c8e708e8b033406584ce8e875e441fc4741817e15a2300c60101d91cde04580cb00691cbe3dc93f88e4f1dc40704725ae7619b237dc7250df602e439342d385a61daa393c0051dbd1c9637d8de48e432f042268ba08dff022c9b783f88b4f39ac69e80530b4d1bee05380b10ad11bbe2f3876a8b5716ac6c6462b840e3ef22d5d7652156079c7e745a78a6e1676bb297da8a1314247234569800a38da29bc03d123e0e2a284d8851c39126e14d918323a1126601e92b3249912262b281a889074f3407344419b0e04d46c7440f8262357a1f3c89908790f5e203861b2d9e10ccb9c8618874f02bc07743a1a1d604d4864438185b64f321bdcf0302621c0a1b9c20d207d0d4e106903686730584ae240858bae0dec042433788f64d72199c61b0cee19a2197c6eb0dde5002131c4070cee1c9a03fc67700fd0886236945483cb1e2407041c58a7a59320cfc4b92c19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2478e8eb52dae04c425c87332d751ec6506861b1f124b247c947158c3636c46ce92c91b7d154e08a87e5014a00fc2a992db0b0a21e48fa889b026a04c48d58f831f220a047cc4553822a1f9401f80a50aa6079c38a8ef12cb23dca38ac5cd014a1894100867b0e2a3c243d88f1a8e2b079c38a93588aa702946b185531a991f9605287e5118e36ec78c96c32139231e208803f0a7a1f04465843b012e226c96b8ef08fcb029430d87e51b763c6484e90d913864b2488047e5814a00fc3f288c69197358ca648d4c918f516c44c88012d923e241858f928fcb00fca2d8899113620043fc96c91abe3ad40f3944a822b02943f28115118e2a4c84f48c7814a232c0528097007e4b6c43c889b2356231ca708f1b25423c8a463cdbd2542370a08ac075022a02944638d9d1de242746708814918f029446388cb9b765b0c78c48c7807e1f0404b47e5918e029446687e50c0a36f44e18f1a918f02944638dbb1e3243644e188ca918f029446388cda086232e1859058918f0294a2d889b0ff2362c76e88c380a245da460c1670a7a4ec240ac37500760144041853d28b64ec444c889b02d205ac43b87f929ce0e2ca25846b03c6076c0d8881490cb119c54742fb85f645da1c1c4b902620e0a428c0432bcd21163b0831e8fcb100c82140c78152031a3e4ce850dfa3a2a39bc0450e6d1f06a7992da8edf5ec473145d78dde38d20adcfbb2066081c81040c99f761f9471a40c78166031c422941300be1f240ad8407300a0324aa0876530422144822876f1f7a6084c029413085641942c285d70f823bcc0f0931f2905175e10485852a82017c8178f7521521bf420f85430976059ca41887d10ea1fac458851109020ed42d285d68edf055ca09805f185a37bc6178e211d0a392c7458e091d06010c2c281e10dfa107c2a184bb02ce177c46a88d310ee22c41c6851108ce120427f93a324d2043413d94a484f3084c81a415b8192031c42294130f92056c43280bd11821dbc6438ffd200e11b42a482788edf0824652902f214e1524236876e918338847428e4b1d023a2c2c281e108da1bf498f838690cb0a0405e8e3710ca321c7fe8fff08da14ec13cd81904f23d52432c209194a429c854846d0a761dbec0c82791ee9032606380c882b71f240639044819355e471b40c7908a504c02f87c902b6032443295413042214445e80c71f86082477c40c78ede010446082091daa3b3c2a684111dda031c233857b2f3523067618ef72b7a4b6a45ecdf51bc637ac6f98dfb008622362c2911b2cd121960648865017a21ca432c0c902b62114a0987c91bea378c6f58585290621f43f580bd2d9e379c6fd81e125290326422815b080e504c3e4861b01921d94c108865111a010420a92a926cd21967198e3d082a10f444c88772906385a428c76502ae5504c0282630cee15841b694690fbe1f8c2cf8b290f0a4e8c0c481a881932114215815b017a5b3cc02840728261f2430d86b110a2010420a840726ce5164a10857b0c862264233875f10021c24a0e812d008a043406480df2d0e00a427891b92939214620a88511c7a105421e8899113e225c4108877116a4534a418e191bfa38b41a886fd0a9a1ecc3998151210e389447784bb02ce4bec17b8ac88d4b1b54387415b8f92056c35280bd10ca5f643b7cec704123bba352c15b117a02f499297e484f304fc022810d0ede33aca1b80cb266205d40b882790d4a569caf482a6917b056c3e480bd111b03c47dc4873aec63b141068ec290cb3bd4431c2091d99218620a80410a3f16149b3440baec63f441068fdc82b702f43e488452826056c7198e1710c637d46f38dfb0b0a520c0f0981e82b7056c3e488450502102c719851f1bc6388c7128dfd10bb059cc22451f8086147c6f995a31be1147e021941310c1102e33b88450856017c3e4861b10b9056e05e87c9108a504c215851f02b61ac42058de31c4637f47168e1b082a04cc25c854b08da506a205c8631bce081c6f4415b8c3619dc358815b08161e0c33485a510ca378c7118dfd1c361054438c133097211b4c1448658086218c6fa8de70b0a078446b415b90ca378c7118dfd02b6386a432c4111906336c747451f9526147a431c04310c320b494c8e8e8a3f1ac428f8e971c4a2634ba7451f88220114086876f286e058423388610086147c1c4820710f2561472648619c4661146f1485f840e38ba42ec045286e1cdc5e591790359214672f8cdb1c35211e2308dfa88173e9c20545dd8b4a1772422c845108e029405e8e350cea186c66c80a510975d8c7e6820d1fb5211605280bd1096211c05280bd0f9221148218041014a186c4288fcd1d9210549b3820d0af6243c7ed4851808208248508ef10b0a4e32423c0a5017a211c7f880a51ce6082484d4847814a02f43e4885110ba010442380a50f9202f4428885d014a217c104909c90bf029499282091de121767f1885384124232428cded1cc639d4bd88e1e9097426c7f882091ce5211e76492991fe521166f68e631cf2387c416c41519b51c560988f6480ff098c33b807f0ac21d642cb871531151f9610990328f934cec05e87c907760c1c3f2810d051607f4bb34807a32e1fc6bb381fd0522124a3f2c403263a27741dd805f23ee163c215986f047e116c183804726760434bb381fd05220afc24997bd2712) (ReplayFast.packedGroup 6 0x149e10485050856145c837973d0b7262243c189868a2f19ec01f94ad112e226c109914d0ff2311ca25821d03b2483412d836921a114160498097098f42cc906821d306509be88f973d21d2025c13744619e5e5cf47864117803e003408b4365841242ca137c2092161045e2828116830f08c430c910b0a4e4e4a050c2cd06c9003606380a1018a061c006801f007e045421580c70cf6118426387c10c36514401f86250402516c44c88012d92357c6c4840304dd131e6c88547007e52b444c88012d9206f2230c00d0142031c6a3426f8dfe18fa0deca931abd061e00680a1003e04540638187037a09bc263973d0412366a137c03f253106f61048d48830f0034050801f022a031c04b8d932e7a3622006c0a1018e03140c3801f014200fc08a842b0c4a080430d867b28a2003417d87c128b6014444c88012d923b6c20192e70dfe3ab2006c1871386061c00f80a1022a00342a3842b0c3619eca2881e7007e189410080c7037a100c13782132d921c0c34b92e726da163c37f8eb9279a018a137c4030c3619eca28862504022014400917d113246ac109986525ce1ccc37f95af1d723afc1408eb0837b173478783d3060e233478a86fd16425a945d0400d830e079c00f80a1007e15b42c2930b10fa21e48fa800d1062226c0968135037a46ac137837b2b5a1d6c7754187803e028408a8187082214f428b920d043a16b423093d1226916b629e84b7241a087421585b931121dc401f86750c364744b9e84110a06025c76d8051226a094c4078f631166084c289903102c24aacac095aa8a2f061c00f80a10a2e00fc33d945d112e226c8a687f91dca311ca25821d03b2096c1b495a8830f02840638187018911861048ed6830f151c08a80a1003e191c0c3973d0486025c2d68eda830f10ac30d867b28a2090c01f86250402191c04b85ad1e223cdc20186051d765bac09884b9243e25f497084670e662a3c230858f2f063d0cbd0818711e116b601f841500a252e4a568899112e226c400914d0ff25b2404c915b289603ac19a81db0395061e31282011e22232c79b40a1803e045406380a1030e231c19f44c7841236920c3c0a1096e14f420881151f5a007c01f842b0c4a080430d824f030e1f04104871508765d8c44c889b10021fe4b64808f2d1e04b407f901f1ebe013497e87b90196100c37f80dd06225682127c41100ca10ac2dc9889076a1dc424093fe830f045400f80a1118e145a050c115003e093c0578fad00ca10ac3128201098e061c5fb82330142145c4c585b9311209cc1da851b26be082480f89032ec604b4b1a4517841240a2263c01f015e127e1049026849f007c063824f015e0cfe1048d84863308246d1424f8a8e093a167c1310972207a127c01f022a3eb40448625040202bc12784030412409c19f97832dd604c490f886512f9093e1049027203e16148fa81312ec6540c7af40d3a9124534bac401f9c72034c25b853d0822007c08a849f00ca10aca2d8897116238f42dc83193111034e2a38115093e007c7d68065011210ac31282010c36034cb9e93171d2e131c9c4818717ee05fc119804d23fa2a3c30793cd029e16fc9d182730a2e58249af40d3822a127c00f8741018e00ec2ee80d303be579c72340d3822a127c00f862504021d04063803b0bba3eb403280930856029432388d3241a19d42dc8233046a62241da8e3b02fe09cc3c4851b09164d7c8ef80d316162ce43048b3705920b3c2b38b17158216b419680eb119e20bc0b740d381a6093c0d4812d2daa1422469d5e71cd51776044842b0c3619ec11893f10cde442c74b85270a524c5cc09401f8e82127c06385cd03ce02bc0ff801f0a0614f42ee84031c5e081c71896f11c861594b9988d48cbb10ac199831986320ed231bc4810a1d17763a0801f00761f0424f80af310a391a154c67700ca10ac30d910b29fa17740b081930c6e144c58b879d167d007e2a3849f0112186c08a842b018e1d040f380af0b9a07fc4698e33262e100c7d680650c4a080471d978317ee007c103863f0552190c718865d1c861d841da86fd0e12145c59e401f8806007c312820101123eb4bc180650c3610ac98b85cd009a2a3c307847d279a0a0438493a3205e145c46ac6fd1679234e2a3974e918f12dc29e84110cf608c4885850711665ffa24fc0c7018a045433d8741093e231c6f2803b2531234601d976d1bc923363c1855b06e2503458d48c78c3637ac20a8051138639ac90e821d182d127e3a081150cf6127c463973d0856186ca288625040237d474b80512402225c8a69489043a19b433785bf11971e249e6806326da2a3a463cde503ce00ec20a8a8b2895127e25b853d08220454b9e84030e8200ec215861b0cf65144312820128b6226444b88a9229a22c44638df500a252e4a54915b1c1e087437f866f0c761dc4399850f093e0712463d45b11361fe401d81e70fcb512c6f247b1826623ba3a0c0c71a591bee10490a0822b1b0c08a80af0df517762818433011244e4a7e816102fa064c28980ed162e19cc3d085dc8e2b12dc29e8411046219ec17d804f28b644e43a08896822b031c0528115041237b473a8d350aa71054a1893a7289904560529055018e029471a803f0aa6045404b92991de1045606380a51c6a154c08a87150f623bc45068f728f6300fc30d867b0f62)) (q (ReplayFast.packedGroup 6 0x437a069c34d2b0261942019044814b08c48858187030a100c7c5401f801a38dc00f80c7001a363200fc01f00ff003402dc2092045007e00680af19be538476f400d814a186c3128201001a007c03f8e1f00b6173433a851d01a64c647f140d3812e3364425405b814a007c03f8e1f018e35d4642800d080e18941008fc301a63f8c1398fcd2a5e016c76440d3814a007c063807f1aea3f0c70f8039001a186c1c283cd04e63f340ff97652a5e2c844cb8ec90cee17ec2198ffb1fea1514b34841113e22c6c44c812d09e221dcacf407f803e385c3128201001a01fc28e801f018e0314b9e85cd022e3ee203fc01f018e35b400f800d018e01fc0698233018908d67a694a91d8508ce203862504023eb430c84c1097e08cc3b293111f7108ce31282012f561ac2069c0c7001a007c03f80c50072101c31282010c3602240328fad0c3217ec25f80d30cee08cc3b2890f2b2a15ec44c9367082243c480a42338bf600e421584070c4a080430d989f04661044b34854526ce508444c89f10af6119caca812d25fe16fc1ce93a303ee5a02119cfd3022b083481c40d3811217ec7d6842b080e186c32083d70b7e4bfa03fc42b080e189410080c70c3619ecc10945100fe5b3cc3292e70ebe1d34b4880d30b1e4db408a926908e200a400c827508ca0ea48e8954c80ff02bcc10867b300a10ac203861b070a6194973875f0af6167c1a391f50ade21d4336914d043a311c755812f1d89007e063801f014a01fc6c5422f81125aca08ac42b080e186c99f93010b2e49a2069d8210cf6186c2fd84bd046a093c01480210b2e163caa180d280ff007c3a0801f001a189410080c700fe1474062973d0b9a045c6c4407f818e01fc062800d003e031cc10955a81a708cc3a688da80ff003400f8407018e3eb430c80af098212fc03f862504020824bd58d9a80ff003406380af003e02242fd8319082200fc104851f1b49007e00f86c3003e00343128201018e01fc28e80c50b7210ac3128201311219d430d91d106ca00841da848100561dc4906821d300a08bc71d8411022a014406941158822378425d854127fd01fe06382a9018a0aa412f8115001a007c215861b0cf651442089805007618941008e3d03ce0c2c03f82632cd2226c3fc87e484c737ecbc48e1480ff098c2cb858f24d25afc00c807e861737acbc48e048553097c00f800d080e186425f84c10c4a08040578fad011210ac30d850926da4c4497f84eb0b7e52dc00e839c84bf045400f800d04be60144688e0f287e37d212fc1150822007c00680af19b600ec30d8e51040e5b3c72f8ea3121e1514c274115822a007c00680c7018a1894100867b1c7a079c6f2841500a200eca2587f5229a456c10e824f1c75045600f800d011217ec71d401f801a1894100801f022a1474052861b0b9a19d412f82a90616214a154d82104260c2c862425f812e0aa208ac01f001a101c052825f022a09cc1bf86190df608244e18ef086ff189410082091096338c84687652621045608a8cdf0df5097e00f800d018e0294139825f018909cec1080c8803f0034063801f04e603121b2c61b0cea514420383f90bea51ec13142a999b25d8a139c00d003e09cc20386190c4a08047d682a904125d8c3b29311203d0aa6208803b0c365d8c8fd890e84e7003400f825f811217ec24f401fb04202bc00f825f2e7a5a4212fd8212b52270c12f424f846a17ec0108029097a10ac30d9451080e4e4c33687890b7e08cc3af85970dc20f4c27b851b23ed08d62fd802b004200a4215861b28a2101c31d875f0e9a5d24119c4bd0d7a122c8fb846508e20f4a117c42b0c3619eca28920d0b7208bcc448273076a1e240f996770916477c30486cf0e09007e33d80970ada21e4ad8837e801b031c0068d6d001a3efc0068e17003e00340528fba830725b4b75401f818e0d940628365003e10ac00686250402186c7d683a30a06104429e84b728b6093c44c889f112e226c40088490fd622c43fc92772dd604b409a81830552087411a823308c25d9412680731e960d3c07f8173091111867e58f4d080647f40b987b90aca1bfc0d496310c85060e7e1841100ca022432e81830b4a15d42bd84611f960b147a64461aeca17621d1cfc10a8e110c44c880124ee5bac096908886cb007c2158039001a1894100861b0cf602bc1b2850328b6226444b889b100245343fc92772dd604d41d18c47289608740ec939304b60dc41b498091fb2470c98b43a38c3619eca288ec71d56100c37f92e686cb003400f80af0cf610ac01c83a31f8611841b28547098e480444c889f112e226c40088b5229a1fe493b8c47289604d410e81d92726096c3b8834f06d2617482044c78c363b1c76a84032356164444c96e11d5511fe0988f5086cb02bc40e821d06ca3b02230c00d1f810e8e906973d043a3b1c1b2c47f188d0aa606381ff1f86442c0b985071e9a3d74bb282a8830719dc1d1863d27be060c7a7401f8072579a006c0c7001a007c6c741878cf610ac0c34117a7e2025a00fc01f1386045a137c41117e610ea08ad5bd0ad9007e137801f001a04541b28461041216b42a0851688c3337c10484c686cb007c00681150a0a118429383651316411a293c0af08c1141600f800d19be5f92137c01f001a045408b89c3012609bc10485050a4e16b6859973d2121) (q (ReplayFast.packedGroup 6 0x385c20891eb2fc919de00686770d861bde77e82091bf11b0e021800d0d864a6474946c380860824359d299216d19de71597d9201903c67dc80d501e238ca28fd0991cde12761048fec81ab02dc24e80d51c6d0c0e57a82fd06062dec8d88b6881ab127406a851f1c6638ec00686771bca151402196691132225c43b88b1071250bc23381b48cef15146fc8677017a350233bd3b10cbb05840b387348a3f385c24ec49d0b9a025c00680d505ee5a4224ec0bd001a1e5c06a8407093a0bdc28f903904263f0228fc00d2b321dd41e98ba4893b1ca43c691c92df10bde3cb876519b2055c1b495ad0e524c345e941878e7a147a06ac0bd030e38dc17b97f301a90e86a5488b7285d0bde822818781aa173400682f70742010c04b81871a4e0e8e94c8d38830f38ec2a28e39096e0cbc6f28c11030d0e861ba83a10826025c6f18d2b1c4a388c6068c09010600f4b55942127724d9a1d0c0971c550bde00682f729f20e841d1843f1132227c44b88a9116a22c4b488e591cce39a439e84b70eea0714232c7ad093a143a1d1d0f5219643bc6dc8e6f1fda1cf409a803b2d990e86719800d0f2e0bdca7c8fb9007e27c4096827105ee1e5c82790490eea0c762b28bc481ab1e5c18e80d5069e11943cb800d07460e8437b87971f86110c44c889f1136200443b88b50ff2197445e8e1b1a5638ac7128e23007a512c5fd87750e7a17543d6465da83a0d1c2bd863d0e661ebc32e813520121dd4806465da0721dd47f043a18f2e0e8ca7c83a1087e226445486fb0e0600fc4f840d58f2e0c7406a8465a06a1acc232865d1b19119686f8e6508ca438439e84b70cee147a359cfc304263a1206ac6c30f2e0e8c006831d01aa1e4c977878d23920a6c146918f0d4e1accac698790b8a09f40ce8b4505d25e8a06ac6c30f2e0e8c006831d0d2e067406a83a10e0a1bde021870b2d1a10fc44c887725b61bdc69e470b80865d3404b47059c2e0c8c7db43a18f2e0e8ca7c843f1132226c45487f90df61c0c01f8213074236aca258efe8e0722f473589c31a650e861d0821303ce36aa37dcfd91fd23f9c41b8e1c8d8700343cb860f07461b0c3cb95708d871e5c361465d9f7a174476f431d863a19741b4800d2392186237bcfc3012e22f474b8e8f187630e40c346cf96322f5c5a4465d86d20c74006865c8747374417b85450a963cb480485d1223d0c760ac800d063a57cc8a281a712ea0e8a18ec00d063a0f5c36786b5880600345e98aad018a1e4c394878d05360a3431d86b50e564bb40fe9317086a0eecbb381f728c11b3e006860f12ea1b0a1ebc40306d218f4c0086410b2e2f4c30f870b11da0a341eb431d863a003436795f3034e25cc1d146cf801a2f4c3c6958d0c791b0e2b28432863b23b431e958d0daa1c2cc05828d063a563c19242f3978a2c3c2868bb085df0bbc18182f316c90bbe57782ef15d51a8e34b8a1509e11a5e13986970f561e8c5ea469784e62e143cf8b808cf70bf41798b6e8cef00e40208db28ceb2ddc5d087a1174919768d494f523b118664ba856504e50bde2a5854521d1035658080d515e10ba617482f68c1f1e4c3c6828d0d4e1c2a1f5c3dd07d50d061f497388647084c1a04091aeca0242019c7a700650576191815c85531bcc15445f58426217a11fc6f7047d1776351800c89bb162c36742c581160b1215ec2bd09b9176604592908b5b1074c2445918b1660422bfc40725fd099613287e68adb15fc8cd415d82ba5f9a2b4c625310100961dc80248a4f020c44a42ab8a8e5b52151c3bb055508de151829f046e0df228fc13525c1147635486b30ed5145eae087c5162d142672d8f8302624332283d09b0a8a427a17bcb8315e20bdc5b74505a06640841068e3489fb066c0d384fc898f0a3c392433d8a82424a176c33d05d91316215805f06320c1c089807c87472f041d18bc2893f2df41258b3a88cb437c29f90e088c3555c3ed4433978a2f0c3ce8b7c87af0da426243cd9afa19a21d1c79917890bc61748b6f16ce0bc45c14067860e019a1bfcaf115be0924572436594ae2a0c255893286932bf45838aff16090c6637b931a8617083471b42edb11a08dc33742e9ada22db41748b7281d303a481a42cf869a0d243374263a0820b3c1318e94859f04d40978fae85531b748d340e99f3603a4740412598ce049213cc7830ab61f8213ac6dd2b4d09ce5e28bc10f422df2131c1331c29019eac1806723ed097e4a2942c849f081c6c34233807a579a118c467045f15a4a2d4187918220520c0c1810f1614c2006ccc90019061601d950b1dc9045e3d482ed2081034e0c28b1680ff0a8424995e8803f10ac2df839d03561c92006c01f001a3ef200fc00d003e1f5a02dd3952526536a00fc00d1c6e007c006807f00b5031e3cb856480ff5cf42e681172089007e069807f018e061cc1080c5001a01fc0c3801f197a3eb41174187801a09e203fc07f01a5061659f879d16810296201872f0c7501fe052807e803f003400f9044814b0294069c00d1c6d029600680c71b1a003400f906503ce00fc215861b0cf65144121831b042640d405280d3208a100c97386972f064e249b680290042122c8fb838f08c9034e30d867b28a2090c18d904508064b9c37f8f6720c23b7c831805104a5029633d842b0462442c9c9816101a6061c0528403059e) (ReplayFast.packedGroup 6 0x9943b98775055a1de4375851d038601b40548cd52ae22f0434b8193034246148bf8b0f15a617145ad80eb05762efcc4a88190209070e3cb957117821a5c0c981a1230a461c5878ad30b8a2cec07582bb177e174c0e185b31a422152156c7970ec21c240f8c2e717821a5c18b8315061a064c0d08af916d62dc45878ad3055a1b140f840c78156031c2c9863c818f00342a280c70eea099405584030f2e003417483cb0ac90ba6201879730020bda120d307071e5f72063c00d0156151412082e90602031a174c00d015615140508457048200142018797018e0c7417b879325de1ca4af9828d0c762ab49c8815f033a0ba435a842d219d115e22b80ab0a8a18941008797001a090418e82f70de657cc55696b288af15143cb800d0aca0902139d0a51cfa08247fc42418f2e2f0c13282730f3245145e04207800a5cd485240a18a8a02ac3cb800d01421dd41038241178a10ce98c80c6840f02843ba8545040d0c7605584030f2e003456691812f42484c384987529660fac1ca8291051e1aac00b83d109265ae41da42658f2e2f14af991c904c9081e3cb800d040e0c748e481a315b2031c1ebc75f09da1c245d784ab17a90c7600682070156100c3cb831d07960bdc3c6872b033a11e427f43cb959a5e840ce8f60863b0034063820685ef069c5e942738f2e10cc132c60f30f1028600680a1016e1b42120c72923925b5a050c5450482003417b80ab08061e5cc0085650b26028431e42418156003417b84030f2e60042a283d70aca02861b4879704e602bc8ae82410141081e3cb856b178a0d3c8e4956b30f2562c12d415f8e521e3439583f88237227c44b88e9116216b2078c00d1c81035621680650eea10442a2889702be53fc458821d0b4a442c28a83b4815703c4831811b01aa237407880d5040e03c406a800d04ca40e4106903920f60c746c880ab204d0c76ad288991ed22004097927684cb046c078800d02ae412483d841300821d9433b9420823703c483180d501e2046c103c0a71c75046e078906d0236104c07891eb2091046e078800d20f503c607880d5040e03c41ef811a840f029c71b411b81aa03c4057902281e303543cb800d01e21e4caf991c92ad602a40be910b28320f2c5d08ba30f4e2dda078c0f10a8a1dd406a8bc5040e02a408d42078a8a019421694fd043a110c0afc42d00ca151420e8775113e225ca7f88e91162169494283b507b218da08dc3cb174903c608480f101aa003408d8373014e390209cc1350f6d046e07884110a8a035400680a70236082473780430df6104410480430bfd046e06a80a708221514006904f023638ac3b29869087d046e00680d50822413c053811b1d2657840548d40823747ac83940f181aa0034057902c81ab03c483180f101aa081c08d81390eea17ac3cb800d02b240d41a882652ad6057c5c2426596c257cc5a8420781e204e40d8cfbd041238da09cc0d501e2408a08dc0f10213003483440f181aa003407881090166056481c8139204e046c1038ece827343d485e90131e76375402189a682374fbc44b914d255e3642084c0f10212046c0ac81390362097e76c82071d8106c60ac80b302aa10442a28223036210fc44b914d26fe4ccc0b08265040e097c6ae42658166361a0d8d3d1255d04e606a8ed701aa03c408481b1016610442a2843f112e22c4a178fb5027236120d8c0d5203d05ae0ca942c82370424078811b02d605643ba84110a8a10fc44f88b51db254c4770416b8eea10442a2815902d610fc44f8897116a45349579169000206c410395a3016636b20d8c1b12a6202cc6bc41b1816635c20b5c77502d6081c863945b112e02cc8a692af1b5505ae2a28fe71fb2516cb5695308237035476b80d501e204247da84110a8a003408d843f112e22c4a1781390166361209cc411087e226443b889b00860dd404180512762539c9b3950b02d605a40f181db03621fa4653845704c9046e208909128b6225c8a680b31b36014426b410981e2035400681091dd20034059811b082215147e3843f11361fe4a268d968237151477e8da9276205840b394ab1efd0426078800d02363ccc789800d08220424769411b8822046c8278043284641ca08dc0831fda40341ba945b2d56226445481591fc21cf49d040f181e238ec06a80f1204e08247e040f181e2035400686c30c7e046c09c831c8ad72f14af98b7c82731514208820909a2088c0029885105a081c21f889f112e23a48a688b1305e4a149579169266615ac69680570b62232441381390dee397c72d83bf0b591bde0ab823b15c9046e00680d501e21b0c203811b1bce1dd420885450f2e10fc44b88b1285e380437b81952b891bde5e291c923e1046e31f80d501e210442a28ed7007e27c4bb1812d30be119c08d901e8c7f003406a80f10d861bdc76084110a8a10fc44b914d113e23a4203822322d24a14000861119b218fc8fd86b08def1b0c3ba84110a8a101c3cb8ec3087e225cc0088b1178a50bc0ca94ab1e991b0e7e386f70d86082472046fb880e1d940ab8ced26ce119c2bd8f848d87426472a97630eca055c08d867799b2119c7b040f181aa03c47e09027041238ea18ec2091bc903c636180f100860c7410495a31c710c7636180f1008603543cb86770eea15140068e2f082227c4096976304e20c72361c0d501e2)))) (q (q (ReplayFast.packedGroup 6 0x10f40138f628387070c0398409037e009426181c509ea41420e2c025037e41440e181c500e50d36bb28b20858708247dc42bb816601ce0df80728313055c2b093750eba0db405a86d70fbe4bbc18f80d9058606a41a6818927c61c3c26084f507ba209415d8e6284ff009482281bfac2206fc77381bf2102070c259801f0b3606fc13f8561082216c46bf84d7008659749ba45b1882200f43d2843d2842077c44b8467229a0524a548f5889af19946bf44b3adf609fe00f81c30b3606fc059827f20323a9a13fc4b30ac2135c059827e896702cc20884b31f86082474f44b399b638a402094212cc6197a13fc0051fee39ea0dfd6110faa06fc1058fc8837f007c0e1859b037e102420881550ac2523c9ba875d06da119c8f887df22860c7c06c82f9035106fe2cd801f038606fc48296fb2c2216c4036815705ce1044268856126ea0db405a84670df208442a0843915f22df444d813b1146209c13f84b28b6308446fd44d7877e135a28ec00125f506fe2cd801f038606fc482851d02ae15843ae836d0fbe450c19041bf8822241428e81bf26e90be60b082f88b3757e483344af882e5a6a0e2c15508121584261933c80d70a6414b806b0be5070e01281c3038a4132238d6dd255d0f5e1118104838b070c0e29070879700048b441c5803e07140e183cb28b6226443b93951b290f2e05981c32c22007c0e28411079647ac6fb43cb99064c94714427788da4b7491741c5a0ce070e01281c50386411a124c0052085070e0e2802503861fbc1e581c5004a070c0598fb90aa636220e2c1c52c220f2c00f8411038602cc1eb8ee1000a10446c7803d30b20144628950b0af64ff483981d9049241542a09075043a16e430482770cd61efc5be43d79b1e00f41eb94eb1e5d0f5e8d0906e838b07141e5c025208a0f2c83040c786ea031c95743cbac223b7c1e58fbd1b1a014402d43cb8166070a15dc2091fc50716001801e83870aec00f80730422000c71c4073afd60096012859b079600ce002905a804b173c05985cf0b36344c1e5801f006601cc1dc913d0b1a012c2028bf508e20f5c0aa81c3180600946ee41c384e60ee42a08b8f0886158444b914d0c7101ce2e780330b360f2c00f85411b2a110c44d87f9113e1fac23c81ff0b62183c03985610bd644c2019c5cf0b360f2c00f81c307722fd413980a70c7e1504a2d8899112e226c454914d1146365423381c504e60ee42e68639148229145c796ab032a069c38b8b0d16ee176c0198ba1095e1efcb02463f9b9a3cc48059853225118e67a392af2265183e0ff85b11675070e1e5859b003e173c2a081ff0b62070a2f5cbe9165a15ec25585de8ba7501c50c45cf8b36588471f45b38fc24bcc1a681a88b635d94a298dd88b37166c05985688b3715a41e5801f0b36104400285411b1610fc44d87f9000a029c76e944d1f7516b60028fbb0aa63b722cdc5ad2452166a2d6c5690796007c2cd83b917ea119c57085a7af0228da2cdc5690796007c0ff859b0a82070e0e18b3a8b375d946c981e11ad915ae7b2923d206507de1dd805f008e07da157c893055d14761088e428a2b082c70f44f1841638aa276c0051c69135e2a08b8e88af0f744ee43cb8796419a0fbc6af07ba0ebc50c8791023207dc22d845729ed07de0fb87f088f71bd4378847b1a2102d62b0875d016911ee5dd85cf1771115e355859a88674fb499c43cb87960aea012c561004a1d2494443d7877254921e5c20f0b4e14d21e2c4851fe10b3e33682cf23490c7602f83c5232a17c4be094e4862f501c0869766861b082476542f3892e0a4484142bb841608447104231882a589a00fd02720f215a48318231003e41dc0538d911f82270c7714231816608c200fc01f204d0a3623d84730cc1007e15d828d20c60014179912f1a26346488390f30ac2584479c830d010e055405984091ba600f49818c5129ce0e2c89684670af610aca0784fb26e212fc3aa801f0cc10c3620a8e9900825084bdd84672c710bce1058fc085d30434c2042bba0c60a3491481f0851b418c118828d2242029c79c90110166154c6e9428d851a08c483180b320da3644aeb889910ee4e5482442ad80025d02146c23120c607c41dc828d04164022146c54703862e3a139c3b90b7210ac9ad989c80c3124c148829d02f24de4030423184623a6410490108463082c1088e24840f225c8a691690002579a0f8c00520ad041611d8b5a818f204c29340a18eea150c1324091815602842198090814300343cb80c7239202ac04880a12632041209cc0252d4610b4b7b4105800a15145e287750b261ccc00681052e962fa41189104820b00342a28bc50eea081c00287730e660414b9a8e7d219e04e488241058f2e07c4abe915d16fa0a3c14682cd1676092411c8b5a812302ac08280910387067429a4091820a00343cb80c7239202443ba81a315b20f5c2b2409183860414002800d0f2e031c8e480a10156069c04880a904e61d7c276870929665dfc31990a5219e10d41a886a284e71e5c2b28104812304140ca81a7000a00343cb80c72392028406280890aca1d7c274870903fe09cc367910b085a024427886392182198c5a241c3820a1e5c06387650ac9041600685450f2e031c8e480ab020a1d7c3848697032646c417987912919041600685450142031c3cb91c9000a) (ReplayFast.packedGroup 6 0x5432219c209078b3ff40988f5484fb4444098827c86ff0bfc004837f0c4e41aa1bfd06b0012554c17f875b0ab60db43ef87870f021f8c00680a9021a2a4c0a781a902c214a4295837f078a4cec1e3d5570d8d0dfe02f83af076a01eca9b837e878b0ecc3ff914d074a4dfc0a98f25266a3c5a1d9d41d0c010e9688890ff266a439a165c48f091616dc2de836305960b5a18ec1310ef50bfe0ba902285e7156c0bb810d2c6505d60ba8e3681d32a4c07442ad825e0a865498fa484fb2a4c7d141f5863a26c20ebc4672c5d03e625e81772de647c407c965e82a7439c0a990d683230ea433441758422419a0b8c0a91dbd01e620d83a4801302cc001800d0012052c03c84ed00f238da0a5c10d02e901e60018009001a04340ba8079029605c40c4c5d71f9905c60028078829700340868175016b08240028fba80f3000c004807924c2043423c93692d9605442cb814b00360a4c3788d17016a09f203cc0810006002403c90a9214e12dc29d90a9001a42bc20e933b215604340ba86cb21360bcc1bb84852672220c44388591166143c3268bb90af22d6203cc00300124cec006810d02ea01e488c90fb222a45ac0548f2680f302a400180090212003408681752676437403c910d1e4a45ac87c4079801a04340ba807902e105d6201933b0776277498e976700be11d42c785c907664e5c150880682e34cec17990530a7612145d881710262067457b41719d6e45ac7cf4079821a100c023933b001a33acaab8079263a5d9c0eb819080f30bcc99d943708ea11f458e813d080601e41c78171090a3424994417195ee2edc09a847b206a4cacb694079971608241e240098006062400481f5205e32947258c1900f20bfc72640799c9e01e425b85411c8e05c442e8e0082e304340228c19194a5c0c0b0817502e24b540fc98411c9107d600481890006003431282ad040207d41e38e7118460bfa1e3c62504020f1c312820102a210cca2e8899112e21dc8a6840b015237ec9bf816102ce5c0c70a4433987e61c475441f58312000c00682ad001210cc7378e671cd202a40868045184637ac00282231cc661fcc208e0503ea12ca219c18900060034156968d0866263474d8e8d28460004b6f80a91be510ce0c48003055a0034b4680a90a8210ec44c889710ee453426b84e5086637c4705822302ce5192272d43708ce0e2402184331c45135e6fc83e59d264a640218e2a855b062471b40098312000c00680091c96391c7288e551c9e1504a78889910ee520c70c4009831238cc05481890012000c006968d07ca0ab426b8e971be620b471244d78a8210ec44c887708171d642b081512c5e56ec9df42ad83120024001800d2d1a102c74d8e8d055a37ca205c00303120f94004800d08150f961f28ea288175a34205945d112e45342198df1044613949998e0a88671504a1180012dbe3792156c2ad2845102e6fc8e93308a13940b38e12801306240018e8b01523a140068e83001215840068e89185e3a0c616804502a24cbc9df946907d20fd4934857b1c4215bc0f084331ce6017c1da87912f3900267448def021a3a0429d8e6508da3a1471084b7010610741ba858503c2520c021885b11ae002443e88750c921fac45885df067b1294287426f800a57b20c4c0a9000613042058407031240bc2b0875923e2020400682a5067a3bbca7c909321325c447b8843b013a12ec44c8a7f10b2193413741898816130426b90490982000c205818909af000c26b84f5041240520c4c00d28ba082444b8fef000a101c2b0875923e206247a88ec7298a3f6229ac41519a513d62b082a489af000c208854108762264aca87650eb2627a205c4c10006003427a902f09ae166c20590911dde3374002908d008a0434c2081f51f9600fc25994c91ee112ce08680450a69102e2a080410822508c21d889910ee102c259834689af13d42608003001a135c2cdd0bd2126565c85844d789ea40bc2608003001a166c8488eef2132573c44b9361008a043426b8f708b371044006827f0082508c85995751fa113d62608003001a13d482480410b36104ca11906c8b37448c94c8f3a89eb13d41614535ae0633ac0ba81712ed113d62608411000613d40209421041211b480744f5808210442a094230876226443b83470af618f43ad835289cb043402284d7ae0604f46759557032606542d944c187be408a259c57b30c10fb61048ffc87cb3a2c6fd882d1c5906967478df5034a383a15dd43327dd09fe02086b31df9095612a90c7025e3e3212ac1351f0108d610690d282a7423c5538f0a804b3bcc0b38f7480070094001902a803f42b400290a2800709540128003003e0c04812401f803e009412a8003204608d439f901d02a614d211ad45b113222a429e84b72f021392001c01f004a40bc12a902304fe000c11a9091067a029c6cd84111dde10ec44b914d295224dc4af8f70846b408c0018d852046584420894971132225c43b914d22f6539c2338fd1046a15840a440038006407a13fc0b304ab009471780252c4907de002902083af04340a7836d0b66065402f8737028a15d41f48a18838b085c7e641c38772075a013c1f707ca009a0dfc1612c6501ce1ee83e909e9009e98e83bb008e07dc12a83ed0ade2862012c025037e413403980a7038609fc01282bb037e007c6c48edb0822)) (q (ReplayFast.packedGroup 6 0x95670d8e251bfa1ec46f1421f844639020fcce2b0446378a0d2ce97034a3a820e3d221207a084472d41b1816606c20a9c4292a1d045e02282e882131a84006869e8013045c0848165001a002405580a902a602cc20384bd0aaa408c0e38e2f03f240b20e3c23b038d07e6b24966a82a702cc0848e2f0212407c0848153035f5f6481241538212392c0b2800901560424853831d1206423a084c109022f054c0b28403263a0034086814b2ece10a42e9410982a6017c0b2800d001202ac0548429063204240d780b30aaa08ec08b81c7917615345ad4117897a1554aa08407022e071cad28899100221dc4508de4838f0dcc6fc4117885212f42aa9541080e18941008797038e088c4e38b5b01e60fe430e852109161684995814103361d7c1718b5116be045c5a541c78a9a52b444c96491c8106be059800902ca00340558153021206bc20980a903f2071c156821e838f38cc21481c71c4601140868043105a15346768e8f077e6104a878ac50be25a220fcc0a903f2223cbec886283f3140c0fc825504123f9a12ac20929a6226444b811f100245341e596c883f35f64bf141af8152147c0d78df92fb23cca0d7c3e500824a64104900c8213059400480ab021255043159034821302cc0548edf02a600240b280ab03f210a41df882520c204240a981650012017c0549045044600342a4846d04762d5c5ad82752e4e06ba0fcc79703f239947428e211d021f242c281e1008611b4c3e41f987da2a4c3008209078a240a084c10902c9054e0a99021000a07e2103cef1082a09ba0fcd02302a7054c0598171800a02d471a415382e205940a981092676414c8b5906482a7059400480ab02a607e405980052a8214120fcc00902ca02ac0a99541206a02cc18541538166054a0e3c20729a5054e0a980050152071c6f682091d91071e0a9800902ca02ac0028a931c6a00141048ff31fc6010420a80050a9608244f881311ea5054e0598165001202ac054800d038e2a4c0a98254838f0c346f7415382a639947108e811ce6010c0e38aa682a707e41f687ff100a45348be8153154e3e3c09884b908da152427142559d1209f41d241f988660eca0fac7753061017602e8bc283d3001482a41af8f2e159417b84290a360eba0c7c415082237ca0bac04703e9059605997de81f30014b9240cf823610fa03dc54d0dfa5abc878405d834e2e0a02bc2171f9d01560598174801302cc004402f86da4072004c02f001202a4bef800d00aa40bc00280572676100c02e8dfb1cfe3aa421483bb14324c74111913f16a901766ad933b08060014312820100ba088c82f805f0852286498e8319271244fc15189c7262d0176104901a80af02a4817800d00ae39c4bfe8dfb1d525d04000929928423a5423384bd0aaa48ca02bc00d00ae5504c4f40578152015c78a8f492b2e3cd202bc415205e082482891eb201d015601780092fbe003402b805d00aa07da02bc055005e5f7c3128201001a00240548057019e01ec72a8e471ca201f6aba8e1880f701ecbc3901e80f701dc209807b1dde01040d7407ba8b2226443b807b212242cca418fd080f747ac80f407784fe426202bc0051de23924846841500825e1c137405580125f7c006805500ae0176201807680af002401797df001a015400284032676156c054805700f6151c73a9541097a1d6472d80f909fa017203dce7d07ae37b202bc0b5005d0156004802f2fbe1894100800d00fa033c0fc855b0152043454982551cde39ac6f58e050c4e307c610806d1cce4fbcba08547112e015c02a8b8f15a6453403d937f167605940f4818f05110956bfe825527de226443b840b04ae0ab619380431bc5095e9f7889910ee102cba08001253238e212acdf91d4220b471540cf80be10a418c855b019d07e603e8009005e5f7c006810d085202a40fc825508264fbc44c88011db6140c020978726ce50742bd820d299a0dea12acf1300825e1caf38f3283f32a4c2ad81f904464fbcba0809d113200040b08801011e04b412b81a906da09545fd857b27be552431e41f995261274bc38041082a51649b388990af6200431e808f0eb63e1a03ec02f000a5f7c00680a900fa5ff46f68e7d1cc64fbcba08899000221dca11840b1ce901f601780050012156cbef862504020034054810d152601f4165841503f2088c9f79741013a2264000816110020834b0a808f025a61c415681a883f3001486d804128465e1c882407d80122a4c0868045005e156c00680a907920b2ca2c8899112e20048a681f922d2088c0278b5500fa47849eb834b28190b2e0028f091e423ad4bc393ef1e3250ec44c42ad86da14220fcc00521b63e5c27a941f2209044e2de81f902265d9a150c46d07dd05de1b38361054d03a61058de281a3151c5c7402f816600bc81140cf877e2094165950e805f00bc71b40778852286418b931c80bb1f7c3f191412aae0bc2017c2ff00120dfc096802f2a8212f481a932f055900be1bf82ff001200bc8898131054100be074812d0ab61d6c1b687df0fc61e043c3802f26760bcc1e3402f81d21d6c2ad836d0fbe1e1c3f1812d2fea5efc0178429008a04340d4817b2732555c00d86d72c3d00be3ad855b06da1f7c3c387e3025a5fd4bdf800d015210cc91884c902ee033c01780d12c6608ec24a811300ee0174a1583eb0bc6) (q (ReplayFast.packedGroup 6 0x15ea1a8898806338ccb488d89015e00c406780550d1600e41b48edb2b9e225c44d914d0ff2326462340559f723b6c4e1904a806310dc01897e0808f10dc0184045826a486493b4031801a413a013c13513e9007e3cb867d0005002600f8009013a019a00fc0270062002404e8045267602cc085801e804f002404e8027000a011499d972480630114004933b00ae009e022800926760152004c073029e0434004810906da0114013855b0352011c02f83bb08525d9c1d781750a521f743ad80310d35009e0228047004e00340894047808e019e08b80a8808f011400480470d36044c03380a9000a1bbc7e640678012011c34d8045022602d40544047808a01cc0048109001a00c40238221015100c602f842b063200c2023c0f9015100c62158a190b7e196c1dd805f23ee0db402380bb004e5bb42ad848b07c25f1c3a5877700ce00c416684c4815302cc2608e3680e702a40888073013b011499d9413013901ce0228111001201cc34d811388064c742c7810d2ece05940a5407380e640740228111001a00242158a190cb6062c0844111816601cc0889022821700140e28e4880e7011403983bb00be071c0d7809d808a0eec023800901761a6c34e809d2ece042c0eb86f50bc2044c98e839907ba0f8441294c3232d075e1dd805f14325184c018456838f00340598e6083170eec02f810d0eae05d418394132a6610ac50c85bf004e5bb499b81fd0ab65f1c01882bf03160b8457341afa676100c98e810d0296163c3ab81658852172450c409d8bda17dc50c83dd263901ce04e8073008a001499d80b3038d02763e78073008a4ceca36407380e602cc0029033041a13b2046c7590ac201f623c962e80e73b7c039955301663a14739916b1d1101ce006807300fa02cc0028e5b041e39ea03ec0730f9d01de409967880e70034a3640458152075c059807d013a00240228073001a1a1c817816500ee55040468de72ffa3954727854d0872225c13a88b1285e3802046c04500e601dc3b2809d00fa05940048687205e1534c34844280ef02740398165001a01dc72697fd043d01de04e807d00e6059400486872fe200340208077011a104c4f8812d03f10236002820680e701f404e808d00e6394c0028e49282638645ec8e5480e706bc046804500fa02740048221282601cc34e4221800a071485141af811a02740d78de71c9a105410fc21f284506be046809d035e085c11041afafb242d2046c09d1c96015e02b90ac808b01f404e8009011a0034343902f02ca06bc20382311bce3954ad28899112e21dc44081511c3201140218e49071252bc233937b288508c60d7816500fa00240028045109506be0b2809d011a00340d7823084435f647e8408d813a0234a378e531c32379c20a9456811b02747259485215901f604e901f016608840b2808d013a3944006807d1ca908c6bfe8e4d1bce407413a88711c0108860b2808d013a02cc6f38e511ca61054a75821f80863862046c08d03af027480f41b188263bf2046c009021202740b281b103ae40749ba84670082023481494212fbe105400686d883af084c7da41b1813a0594020808d036240a436c9459082a5f9444c942126ce20042338585283e1afa0d8c09d02ca00340d881d71d86085c2d741d78082105411895eb284106c685f81ad842e3f0a0b2c09d2045046e0eb9420822f02cc27640e9882214d204ec0b3013a38cc04e82c2819f413410b8fb8813b045c07480a9013a033c0598e16819f002405980a91c6e059408d83bf01665ff46f28e41043e082c71f86871c86033c71d954100890596a09811b9c2e38f44168de4813b0f7c08b80e9001206b404e81650d0e08241df8ec11f8e3f24111820d1f6e55047e0854502365172039c561077e055c039937506da1d74412950f08b6524c19285e90b6e1b948d187dc813b06b41ef80e90012042434d85610eb2101c8f882091d823f1c7a582232f0e02740b38fc0835b02cc0a9c00d2fbd045e08b80b309da1f3c08bc0b507bd03e600680f8822300142824045877e045c02285ed02a501161df805f008a04340a88111022e4c9c2f6879128c1069601a86b7035903a605980a901d238cc07482c2819f151406740e981d209540a781b1001200140d28e7503f237c420a8e8f19b6388a0d2c1b101d209540a78009034a095c0fcc10d008a017c0fc41a581d209540a781b1001204241b6970d001a06947998f2f2aea3b320d2c10d082a0824806822304ea02747ab816102ce06a42ad900881d309540a7810d008a06c4004826f01d20034bfe82ad04fe017c0d281f9822e0efc2f68220834b06c4137800904aa03a400697fd055a053c08494fb087a4ed4bfe810d04ea61140b081a90ab6069466d8dfd03f24ccc71240e984de09540a7810d008a06c400480e9051209f402f8117077e588c110d50f28c210a424687913006037a074ce27044210540748df68443088421e427d800a09f2144c005282609f628a8e7a84ab095471c825506a5095e00282091fe50956bef800d0362002413e826f2ffa0ab434397fd04ea09fc08b83bf0bda543c2148257112e214412a427f800a1dbc70f427dafbe00340d8826f2ffa09f4a1b827508ce62446f1427d84fa336c70d88711bf909f672f88711c1d09d6a1b970308ce0be2137d7d90361095e9f0945b1d39) (ReplayFast.packedGroup 6 0x16a49d7932d0ca2002c2408771036d00c60028d8a800300c401380af0001018e0268c05051e0a44201806700c5000605b800101ca040e0858d2c81cb10dc0068d96800302dc69680011526151c2098117007e35b2000c0e500025cd408540018206351c2a38413022e10fc0008897229a02646c881671abd045e21f889910025b246af4103829e0da432380cb05b60b643ca8103021759846ca41039b26134421b840302025ccc2b285471b2254446cc41018eb61a3c230832481cb556c69640a9809a2a3c160939101c9009e01880a9015e009a033c04d0f2206942494063876a1714b5c874280af100c079981504a24f32027c475092500ce46f862e804f02dc02780330636009c02b82190c4a4f1202bcde5022e0ee40288057183a306c70d803b24024ff4a858add1132040490887132b3641049ce869516ed015e1dc80510826085460785472402226444b88a9229a067c04c8dfd02c2132a022c47500c5009e019802700ce5cd471f4027809e00cc2098057008a009c76c4045808a042c0288039082632bc655903b0a8e48049a988972a16086c081914d03ba20ec89a97ef0131042e4e195a881a301341dc8399072e018c3b497c680af5cd4938404f809e03440339651007218941b484130c8e10dc028805728b24b8c10b950715ba226444b821d03b203fc400914d04b649dc04c8699025a05840d4855b1f81015e02880390102184c31283690826191c29e82532d56516c4f8889f112e085c09688e9229a590c89a8099043a05840b4810b0f2e3f0ca838add03b2015c07f836b03521f441b48c6d1e960134568939d071e286c2ea8a0e80af140c3098647123a015c52287c30f9a2944526864f0a1a18b426f8a3d145a28e451385a307260eaa085c50309a210dc34c8565035d0346027803301a2379401983b906d2042c0288e43182a304470b869500764ff4a858add16ee08940f181012325042ea6988992422385c01d87132a1503461dc96510b9a085c08581651f921a542ad80d082cb184c20994d3113e225c44d88e9229a1fe4b218c6d1231042e3098fc10102134421b96ab00ae291434a8564809f042c0278067822e3792027c413063605947738ee5087a226444d88010ff25bac93b812d009a100c7608c491d5a019c8bb80cb15260b6c07f804f01be3b8c1628467279a06ac9b28577271e08ba0b2c03906d20b9c20984d1086e0c6c0288165087a270ca858add1132225c10d81d903ba07b407f8801229a20ecb759277226a0264415812d043a089c0b080eb02da096c0d485470a0612dc2b2832f0d1e324cbf7416580a200e4209907d2402226444b8801229a5bac93b8099025a05846668f6b009a49fc15c8add26de568418880ff19d5045e08b8e3c821700ccb9a8e3f2e6a104c773816502165cd4549907882cb014401c836909a210dc281853d28b627c444b812d229a44d404c821d02c2541c56e81d901fe59cc244410b941a3db2019c0af021600cc312816483070404081956d044a089c8a940338066042e00280b71c6900ce18d803302ca573c44c880124ee04d4002843707a25bac0858403009a2a5cc45858f08ce11d40c18a932072342c1c041838b2e100c0028647086e140c21a818318a64cac51b86ff0262042a0c1c4370c8e140c21a85970806001401c805104a6042c0c1932b0dfd060e64289c31a1900ce01985930d16100c002831b009a5f4c23a847d19724ca2088c18327dd042e7c98f5313863ad2054c0af006202dc054810b19aa04447158111187a014420a803b05e905d610c903e8223044402884150a8e48049a9889711360404081914d0ff244d404c8a23066a05d464e891882eb076c115884319ae205a0a5c00520b9024621b9041012240e2085c051082a10dc18d800d0216052c0b2811302ea071434292011132225c44d8801229a1fe493b9135144604d410e81d906d640f20e2c051082a134421b854724024d4c44c8897113603fc400914d0ff25bac93b809922ee04b409a81610b1240f42b28369035105d621b800d20f9059600294908297042c21b800d000a0c6c0889491035a044e0b28112822300e4028841528b2270c9718111112e542c29e84b7229a07740f6832f013205a419a822b108631b440b41118072014420a945925c6226444b8add2a1620048a681dd2dd6026419a80eb0395042e21b800d000a014405b831b02ea042c73d8e991c520bec0898e9e82170c6c088831b0216052c089c42b077261bc0894111886e00340028051082a270c971843d1c3e303c712821d1132225c21585471152453404c94a9009a05846fe82b92556032c09e83e107e613340e286850cde19b43c285c10b7e47f408841c5809a38942e684d10aca38b4b9987390dfa4d145e38467162a1db20d7c53d14fe5aaa02bc53d28b628cc02b418b9d3a52a470a4175816e0c6c08b810b02960596340842f077262742dc986f091e122c449866923a21e240f992890c15052e0028c2518520b7c70f410b987230ec08541179386385a07cc29f05c902a605b80f901523ba2089c6810772287c1574111a79a037a086c7330e72211a085c2df1f8503e6b288de4819f08646f240a9886e0034773409d9e42003478f4073877244f42c68bf5080a021cc4e82730f3608fa018c0b70061019e9f793a72d1d017e21b800d2099))))) (q (q (q (ReplayFast.packedGroup 6 0x8e064802300a9032618d80010046413c8238e3301921a2c21b8151019e02ac828868b0ac261c41b88d54819f5504b4840c99db638cc2e680c9209a104c30993ef113e225c44d88e9229a1fe4b218c7d1231032610b904c804702bc011409988021d940ab8358808b150474b4033882627c2011c001004600cc91581e88067008c0008033008a02647708ee72a8255a204cc001004648ac022809920de270c7df4099ae6a41c2022c033008a3b8477484bd0c264fbc44c8801242249dc0968118808b48ac0198045042e4032022c4150c4a10dc04c804506d2547c08e8110813317340288039042e542c9fe8add191a322c0c14033a45638e2011c0010046001476e81f10a8203a421f8897229a52a40f4803305ce00142b54033800a0322011c0010636008c04c8109019e3b8c77493ef1132484410b90050c2615040ab83690c4a10dc0268479245200cc08c937509d21a64138987517a63b5208cc40108f24984a6e84fe819f026408480e9019e41ec10c903906d2184c312843727de085c088951f113e225c44d856111d245343fc86992c8617346488918819f03a4067811902e9033e0678119a4520da4312843702321a6408841198ac2547a067d229019e189421b869900a2541c9fe821903b20874584904126961dd40b440cf8ac20dc4a8f4099821202640678df31bf2184c31280e9023248a4a2e8897086e1a646fd8df50dfa100491e97331bc22aa465d40cf821203a471d9229087a225c8a6893702c252a471e89c30e61026604c80cf1bd104662a086130ac200ce930807d0af61ccc01940998232026481c8e9b1d3a1cec309854d0ce200ca04cc05101d2054ca2e8897229a0264a54812a82d31a6413241538c2603a421e8897229a52a42a092612eae15ec7018e150e7600ca08cc0e90ac20dc408c9039042a389208cc051087a225c8a6809902c2020ca548151035203fc56e80070e6a56dc25a918c8223014401c950b27fa5264a8f41099c7203e610b8fbe808b085c10c8fdc8047008c022907101f25d5c08440f9aeae0462022c0450eca0da4a4981570eca5d5c072c403121611e493096b12fba090433380f8808b5cd471c80e9087a226444b8801229a49dc096843706d2024408089750089024697782710eb60c82022c36902020442011c02320e203a421e8897229a3b9c83c893729525a12011c153008a03a4bab80910a7211e40a89261231a02a494585970b1e49a40118318812300e44f880e5025a100c23c92610152165c2c7802302d2466431a80910cf646c4177404582a603a4b9a843d11322004022927682a738e40a984790806054493080a90b2e163c01180cd011a05a43a691990c6a4db4048829327220bba0b4c4ff2d620c6493441539c7211e4201934c8213054c9148369021214e40ab80e9086e10f444b914d08f249849ba918104e21a6434b8fb31e8e52a4897410982ae0da4074843708f249849ba918104e21a640848f451e723d1c9478f3e821310fc44b914d00720144a4481092932542a0a9cf31224250fc7d541199c2237dc74c94a9229a225c0338442822303a421b856502123b347998f2d1e5e3cd40f386fd0eea2f245ca8ad516810426028986726a5039634781b2808b0c8c02240678a823a62022cf031fba270c86840018002361400081f7008a000480f40458002011403340338066110a022c0a700890346216806522164bc40bc818d03550116022805d886e054a02bce5501aa393a022c0452e6a017405383b918f616f42db85a5297a10b40328fad0126022421b831b009a039417381190a0658740bf848f09160874084817701a240bcbf895d71132227c08888a911d205a40b7805709c20ac423383990bc619d20b7d02f0e72395c0988f7c82d30f541ec84b90ca63dfa08cc04d03850396b9a805d014e0ee463d85a500ca5f2c072961d043a0444aeb40d18ab60d8c06882d7279a0aa4be385e68223226444f880111d249dc72a961b1ca5042602685b707721a742f0855b01a209ac9e687812f8d0396ba897cb203a200445492771c9e3804729853d033d01761dc8fad063605cc2654045814e011202bcbc300ba2c440d1832d15ae03ac159816f10de0d52022c56901ca011472990c302223df2022c109023201942168089080603ccb0e8fad09a210dc18d8045302a015c9ab846707e612d4ab281690e661d6cbf881d5088505a60a7863b0d3e53ec2ad831f01b261ea08cd7cb021210b404484031f5a134418d8045302a015c9ab846707e612d4321873309ce22bc8be921f113a49dc9f78e54821306942688437085a01940448169063601340a7842d00ca3eb4044910b0f9653f40bc818d02fa018c47081ab076a046406681af262e1d14353874f0e561c3c3ee81090c3240ba0d7c61f26560b9413d8844835701343c8980f09250696be584d106364074201842d00ca3eb4044804d0332442c97887cb29fa0b7403188e1034a4c5c18483b502321d1435385e70e561c3c3ee8349205d0696201861f0c3a2b9c9e69391247d06662168065011205a69bc8169262e5e4441a968b076905a6026861d0cc60ed43c88165a70e00d2072c42d00ca039498441178cc644fc1ab40e58f720b140e6834280cf000464d884e804f10540d84001804e0004018400b86ee12e4040861307b6208c0cc88e31106) (ReplayFast.packedGroup 6 0x393c6f394a906724812067c43d11361fe444b914d11322004c2c857b007a5084233840700ea5074bcd901d2ec604bc06793dd295614e40b093b110e5033e7578c691231015e0a88437001a008c07c4033801e017400280450002015c7248437001a00148528023007a054446e8f7301f240bc28380cf006503e601e85610eb2597427d4057801e017421b800d00ae42f472a8023008a000401e815111ba01ec7bf902f0a8a27c4067d42130b204bc233857b2cfe407202bc00f086e003402e8023008a000401e838502a2237403d902f01565694a10985901aa226402b84670af63de4400941d0c6204bc462407b8ac21d6408d405d80ba00040078045097a10dc00681552eaa029c9978467004e40bca73887904590176022800f00ba0002033c4bd080e10c404483f90c3a03cc0068bf709160d2c995878f247608e4a6581d30dae08fcbfc86870c110176aa0901d097a101c21b800d237205445498467265e539c81788791136569472a8f7f025e23fa022c00f008a4092017c02f253d015620a841103a1011611980008047104c20890bc801f02bc05b800e802710240aa90872eaa155425e8087085e3dbc32280130375003e007800101f2008c21b80ef001a03a404b8045087a616444c858510025654a0e8ecf01de1d9439980970b9a10dc006805d070a0f4c02a8f491e0e0bf403d4055825a10dc077800d00ba47243b28ed51d8a1dd41814045812e0114a1f843701de00340749529240a058462385d10b9a0e141e9805529563d6a02ec68f09e901562e68437001a00f41ba8bfb27de015444c88970f4a1584aca85d5239255c45d3850b0c9a5992022c097008a03ba02ac407007a2fec9f7857b1132592402a93de808b173421b800d070a0f4c83d85cd007a2fec9f7857b11321e94b5388012b2a07642ea941d0eca55c481c944505fa09645bc40239bca03e40078001004601440c7803d087a508444b8467229a38ec97d81b48047000400780f900ba063c01e806729d601144af802280bb03e40c7800f000203ec067800f00020c6c084810b0b721a04215803d00ba008c10e8161157a0df490e866b07ee0fcc31187710e1a049c0a89251021a13fc29c8733295a52e444c889f112e21dc45a914d0712062c25587ac821b054492884f882171a042b083711aaa499c215805d043a2af490e88f707ee0fcc0a8925106b9042674d865d004503ee07580679d32019c9d8816102ce571a07cc00f000203e407780fb2f0e101c21b800d097a1554b248899199d03ee20a80ef080e12f42aa964907cd03e66f2800f0002155407c4023882a4ec4a608023240903e60a88415007a0c14a1080ff08ce12a400d962f068a4ec2075c61308264fbc44f88e92c86225c8a6803d29d62f6402887a5060a1fb49fe920501d60adc113822523990396891800d22410326838800d20e5027e37980fa809301240a1400f816e000421b800f001a0e9c0578001013e38e40c79190813f38e40078001086e003401e809f253237da04fc03d0a8e11b494c9395021a422a007c0af0002003c04f90732d8e00f48c880e915260e0c75e409f801e000401e97fd0bfd003e209800f000200f41ba809f010203bc04b807527de55d45fd857d0b06226444f9421100223a4a0e80c9283e04d423584db09aa216430b821b107a20ec433882b107e1bac3768283050a0a1c197816d0cae4ec411440c9812e55d47df409f800238e4209919080bb01448ad93d100a200f4a43915b004712a4ae9880a801f02bc00086292ffa00f42ff80010c525ff401e94230c264fbc44f88e92c8600f49b38c310ada37c2000c00f00023612009c409010e172c310842b02aa5d542aa908704c2191424583288023122c1304001801e407c0118001001e0172000c0010022003c009800503110266bbd890a802748ac91481ff1f5a10b42b4808906360134485926100260544983408580ca10b45fb8089097a504433183b509163eb49dd93572656532c3af869f0c79017e10b8fd280230044011c3010001004e21b869b217e3f5400186fd03ce1e5cc3a8b468023003c427400180024094007c00f00463622007c023006202dc011800f1a5a10dc006810a801f0c6c01180011b1e00440079261121605440098d47011210b47d69306802702bc6ab4011801e34b405782171a89003e007975702a200446ca955b06d21d940729492802348ac0a8926108f22f8469f80990b2e163c05492690f22495a007d2610af648a4bab922b2cc210540418bdf17b634f46948d411a7615040b384bb0c2651749d68899113e225c009800f00220de490888210fd64534458809f02424b042898511044e089438c864f090e0212011c0b7015e008c064969300bd03260118001019203e40028437001a524207cc437001a03e40848ee7245610dc006975720f250fc7b6410981f248ac08496510072191c20a92e328b22b74a858899112e086415b81dd1002453493b9205066a03ac11588431082209c0888cc3198a205a088d4a9026d042618d8113042e3b9420a8cc7199631e4a2e907681f310dc00680f920e103260008e33015e0322067c0051cee1504a568897229a4814a5481612956381a064ce392456063c21e8897229a38ec06494a91bc90326bab8dfe808b37d40228e0f2f723a5a011c0af0045015620982592a3d)) (q (ReplayFast.packedGroup 6 0x11c02a405d886e00347d6808900060004121813901090156be48e38808f573c44f8849086e000c0008bf7085a022420180f3008e01540a7973500ba540cab2405d843a100c0068065085a3eb404482432eca045c12683b5069e122c19093570eb61d8434f932880ab38c41048fb6808f090c10685f51c2d01160018045209a000c0238001086e003400740478006011c00187c700010116053802780060004c428fb880273d1480b85532251003e7638c511fd9000e007801300065752008c5b908564aeca248492801f0044001c003008a009c001800f04161c42007c003001e10dc12196fa804f003c00182430e4500761058d2a80233654007c0050022003c6c54011886e00340078d97003a056400e805d00aa0044013800f0372351c6af82232ac25172008c01d00ba10dc0068625040200440078d9080bb003c6c7800f10a235b202ac0a7003900c62d29296803b00740078d2c803b004c40d800f8062000c007801d09da10dc006800500aa3fe40ef86250f4a015e053809c80ab0014121803d08266164a10857b08ce61440ad4049814e00146288edc806333240184011880e021c21484bd07f2187407981550aaa4cbc2908f6f002100c60078031003a003c001803d08263144c2c94210af6119c024805530a2379202ac0490006314412f4049814e00f4209942108ce4fbc00e8407001e46e403d8e3b01aa390a018c43701e1008e122801e803b00c400e80230005007600e800f007a10dc00680a72bce3a4a00ec00f082600f40539612801f003c05a8002801f000c21b800d003a003c02493ef18a2226410695950eca3b62007c00300aa3eb400e82430c4a080421b800d070a003c83d8411087a2264aca876506e501567d6801d0006090c3128201086e0e149f78899041a56543b28759313e03540079038803b000c00e8023006101267748045882a51643d28897048a27ea011c41318a200f4a118ee0803b00740018209007a10dc00695e72019007600193ef11361fe444f87eb0826616401e82092842008c00e8437070a01141e98c7b0b4a3f0c0f595db24bd011644f88e90d9a15ec1048899082601942168075010218941ba84370b9a61842b2897508d2007c10e82470f96145c5be860316e9008e0118031886e189411980c8804710dc0018bf7043a00f41c2841327de6164a108899113e226c10488e90fd61fe401185cd03d6497cbfc85a52bb5008e3668075010218941ba8469003f007c30a88590caa194c38d85671121007e37586ed0cad007600f8003003a000c01e8437001a18940118411284608d2011d03929c6039200fc003152610dc006801d1f0e23fc2369072803b4fbc44c8877272a0d4a009c013016e009c00980030002007400f8023015e0154c4d4023815e10dc022876505aa550401180e90062226443b9595290634aa022cd2d015e04fc5498369012203a404b85cd020200c444c88772486520c9a3401d886e00040018013004e0074024800d015e0112024c0af008a055c3b2954104ba03a46af80311132225c43b9595229a567c693851d1a7500c69f7843b1baa15146ef401d8026000c000801d003f02bc018401d8006000400e8d5f1a5a01246c0401d8026000c00080af0086007c00e405581de35040778bd91a7d012615d81311af1007eaba8385003d00760218d411b9e35ac098801c8067130c0a385c6806334b421b800d01dd009e00980030002009c0188055016e00cc46e80448067237421b84c302824cbc011800d01d2015c0248d2b0082101c0194049808622342c28bfb1bbd008e1c280970092008a019c0cb2cba00ca02bcd3b1aa635ec430809680ab004c05b80031b0e004c00180011a5a015c21b80af01de003402a4057825e357a024c68b009100c600980b70002004c01880030c5234b2018c013016e009c009800300020c6c0188d9480ab0aec6cb4031880e155425e80af02a248cc9a890870e9a35b421b803108e6101c25e838508523dbc19b86bd00aa0fe42c5856f0042564a02ac4291ede0fe435e802b02c65dc42c28022804f004c05b8026808b03bc6964027800634b40138003000210340094027802602dc0008003004e2a4c0228d2c809302ac6a14045886e0034220941d057620046e7959d1ba9009e00980030002357c21b800d004e01146a080410039011605782bb1a720a8469340279ace04c40998d308047025c69e401f812e0e8c07a401d8556373a009c0031b09003e90d80671305000e000800f0046004c02a8003205e584401e805d003e53acc2c843d0b0e225c8a68ed700a203ac00e401f8b5e42ec0288545295a4ec444c889b02ce21dc3fc80491ef900763d28305240a4ff40e082b7066a07bc29288328027011418d855500261cb402e4013808a003c21b80010046584401e80272842119cbaa96fa80071e5c00784370002008cb088045007a0c6c2b0805d02aa004c02a8003284210f4c2c8467112e15ec0a4940f26e213ec8a68755019e49a400e801f0d9258f47ea401d886e015c34d85b7073a0074a6b40cf989633bca548c6a80271024b08803d06365d5422a84670026009ca10405d801e10dc01196fa80af584400290a31de203ac8524023808a4a9c011403382d64f72011c00f00ba01140008033086e0034011838500ae40bc055869f087a173444b914d019e) (q (ReplayFast.packedGroup 6 0x4da0b6c0bf001105ae1ff800c82d3109c006416581fa124a0b1c42307625ca400b94d4828f290c09dc15f1749021e7e18e1f22d63862039c449088e2ec202bc02500ae02e40094069b0a636d202bce39004b021c01280b9016e012c072805581f6614c04c403b816e03ea012cde500aa003c0a8855f010e34b4061803b004a1a2402b822300d261ac3238e771856309cc388e7f0eea150cbae406982b601ca02bc0691c9d0096061855f00e601a4012815b00ad00962af80c302a201cc03483fd2452614c01280711c5101a61fe864700b2392421183bd0d26058c817405994ee04a444595c510265de201dc055001e05442af83fd0c8e12f421291b9210e11cc02c932f27ee0ef401d8495053a05ec11e952a807700ec2974059801e0ff40a890872456021c69680c30abe38bc034805902c901a6007805502a2021c69680c307fa46e42398e2f0446157c21284bd1ede421c28180510c8e0ef4bb98693017608ec4de8b5315c60a3402386450bce15cc30882e70a4251249cb9517027601a4413817711722d343d1814682cb39ec0388e6280b34abc40688850ff2088c21284bd0842191c02c94251cda1204943852f0a5a128c252823b18821ed45ae41638eea150c518815f1729056eb2d8aa680b3184c1118059154e545c4068771110a52c429640739c9e614c712402580e6391a000c0010049056600085aa82af00041ef4155800255da0a9c00128bd05360008d148297000481a414980023a1a0a3c0010a9d050e000911c828300046e3413f8002400a09cc00121f904de00090668267000488b412b800242b2093c00119cd04860008ce4823b0004887411b8002439208cc00121c5045e00090a88223000465f410d80023e2a085c0011ecd04260008fa0820300047aa40fb8002408a07cc00120a503d6000904481e3000483140eb80024192074c00120d503960008ede81ab000483440d180023fc2066c001213503260008d9e818f00047f240b580023ffa055c0011f9d02960009006813b00046bb409980023ef2048c001190d02260008c88810f02fc032c0bd0011015602a80b91c72015405c8064810b3764c298f3e80cb01540328e3c80e300f4957880b10ee4afc0634065818602fc03280711bca021402481eb007a2022042d72f017e01ee6998073b0a63872038c0c3017e0194b9783fd1bce391c2108d2f007a0144bed8e19293601c42c281610fee571443b8167071a58ac72740678a860e82032ce2f00ca349c6f6915f1bc501968b58d3500af614c70f405580024184953800e809700046c64049817e34b2023c429097a0fe2022c1e10b0a61f201dcc410a5900d67148de3039e34aa009c00120c1003e71b8001801e10dc0048000801f02f400040058dfa3afa001c131037900060028013000657540004005800a000c000800f0025001601a8c9b000a270c0254035814e004c00187d500010016053800500060004bb281851f85009e12181ff06990016001800100260014007c2430ad1001601d800f00060004002801304163eea007d22907722fd40078273001e029c1dc8027008a00d42a080030002004c238820b1d9900d65fa84670b4d009e07480030002004c21e8897113645343fc8027255e082c76740279e765134809400f886e003c00180010486031401a800f004e0ee40238bf7131631ec10e85a500060004009966d09e100ee00180010026082c025400f814e00d400780490096000c00081df0076542c0018eda8097000c7dc40498b72000c0008243009601cc1dc826d04ce0a2c14b86ad017607ec0a680dd0c1a06349569216801f029c64d80030002004c1058003001e0002022d073000600047e385531dd100d602380030002001401a8049008a37b46288e7c808b01141808049006a052c0018001000a015478c98531fe501560018001000a3b742a38470806b011c0028e35009201540018249010e12f4217804b00d615547b7803480ab07a402480030b5a0002024c0a7000a38d4023c013000608440004013800a011c0098d8a808f0014009905b000600140098437001a015402380490602436a02ac003000200140098437001a012488280471ff210dc002855300ad01260238013000601240004047800600040098170808b000c1244013808e004c02a804500960c3c0018001049e35b202ac0130006000440d8d2c808f004c6ca404580063622009c045008e0c040094035810e1b9a009c055006a004c773907d13863f12009c045008e015401a800300023b9c100807318a2004a031c3a90a5901566648047886e000c0008243018a00d605380030002090cbef80a7008a080401a80030002011c02a4061861206a2023cfad085a022404c403580c2011c02282010006000412181ff2eca10dc268800d00ca10b401a847500c6168c1da986d01a1018e23e8475001a0134adc838f00ca0b140314035809a01942168fad01122a3c2c78035076a1e440b280d0806b2a3c0268403011215d489f803525e253f4066936d0bce1362031c403011210b47d6932b07f20034032806300ce133cbc8870f076a179c39580a5282e1a7ca7e87cb0fb9019e0cc80d080c3011c02282012d460ee4a5e845b086e000c0008243001a3eb42168060808f029c1008045008e000c0008437001a390402ec2091f8d011e02e80030002) (ReplayFast.packedGroup 6 0xe5c52d8707233e3f52012c013013a001c00b8025017e00c61048030809f03f40274031819e35b2012c00100260274003801707f6191c81280bf03fe009421183b72a2a00b4813853b0062361481481e71636114459040319ade014401c8253009a3d341cb808b08b60592012c031012212dc29d8025204214ec2108485010a548c53b8da4810b12dc44388b30426143c80e87710eea40bc2b1868d0eb658da012c4211f8635bc7e68025010a548c32690f68123368c84f8fd322be42e2018d44f006212dc06880910842020c91780a31116184c3fe90bf1186369a068cfc31faa1c747e640319b463f4c08690b8802f005c01880bf01a2609cc2980f081a300c4c1380571c9e14ec25b8031017e34bc1e084210106394c309969d1c92108c01a902f1cae1dd40b185a50ca2238c47288a9116622fc2329344806b158c9224031802e015c05f81ff0062614c0ff80310c8e5f6c72784b70a7600d42b1902f2d421dd472483b7005a23ac59340359ca22c6c1db915f1c9100c63238d3b1a5e34f425b853b044607841058d3f006a158c6a18775010a34d41db802d02c6120401840359a76191c59d8b130d1a55ac6a187751681005e02b84211c32389425b853b017e34ac957880d101e22144598a771c3e108c1db80d1006a296c9fb80170ac60ebcae18636806b0edc70c80350b4a058a068c1ff2eca2c6c063c451004d001e009809d000e15642128a6b2fbd002e1fd845314622e4c2f391d70ece1b74c234007802602fc04e81ff01d6001c00580d1018e614c2ac810b2052079c07c902081a302fc0688d6c8017002c06998530016034c2819029021b00fc21081e7042e5e14a4d812d026205841f8410ba2be40a2069c209017e021e10b8da6801702fc2ac842101063f0c0b8803902ea3f54549861304323d3480e84b90262002cb64814f1f9a1ffc1db894f10ad001e05f81ff0ab2001c04380d330a602fc0ff80070ab2021c06997db1ca2457c72480f9876e4f0c07acb1b0a9240ba069c425017e15641fd8d2f1a7a088c0f080f51a6a0edc9e184531a86152437e8b3d13462c4cab8914501e65c2406940f5a2d634f2043c1ff1c3234acbb28087076e4f0c58d85491c59001e05f800701ea614c05f800701ea01440ff85590842020cbed8e511ca64f9c30985811c920edc58d899922ee1fdc90884d281eb02fc69780f1841634fa003ce191a5638a4957881302ea001c037852681d7000402b80e901d6614c81240eb84123682074cfd11af2033e01c817480e3047c6b980711fc502d62cb847d151d01c601c8070813b030c00940858842548c242969e80df12e425b87f31c49004e04c800f0026082407d40138132003c00980b502f2538407a4013801e004c121831b013201bc042809b2e6a03aa04dc155026d021601f842101d205bc0bc81e71186526c9ac87f702c204c4454811102162a4c0a280f1096a4dbcad0853b10d501be121831b00de03a407c80bd010a0444b5a80ea810b00fc041804b00e2042c09b8a930c265a74078407186ee108404184b902625b2496787ff229a215c325913480df05e48af80f88027000400940258842020c1bb93832a45007e3de806e8003000404288690b9a1344012855f0186027400f868930d6026c03898532042614c21092d92c3248140b094ab019e0574bb1409b8072157c210811700ea026c11192af10123724405881110ee565445a92430e661d943ac824b021a627a04dc3fd18ea3f3404d96192c92130c04441179f963f8c0ad8fe92a8208347ec401f89a20094061809d0abe054443485cd003e614c32c4071b0a6407a00fc3fd0842020c0bb83751f6a088c957807110162044649887711d20d1c921846908de007a080c0bf1b09021600084d1004a030c042809d007203440ba902929c2407a068c03902ea3ed204ec09d018f02fc19f409d817e35b2042c55f02a2013423c890b24c2488cb97975724564634aa3928b1752021401c8175011202948af809d19c64c1a052d0b9214204a47bd409da2be024610b90a281133f347a681291fa50216911972f0abe11e4044808517de5d8a042d2232e5e0224915975702e60844042916b1b8102267e18d6f22d635d2000c09d00021344012815101a20404044985301f502260808039084202ac0448091018e088c95782111b92202c408813f101221dcaca88b530e2490c39980a50496043625584a90f650406004804a81a3027400084d1004a173405ac09701e9027600084d1004a027403680c5084202640688101016a00e40f394e1293605840a994ab02190406aa080e98426052a068c0ef02350276268802502f2027205ac0970231019e4768acd003500062688025016a019c200847909a2009421080d100da00e40ac8175293646e4bab8001022d034603384d1004a027600480c904120272033c4d1004a019c05ad3192452100423c91b92eae02d410b8133021204a409c40b5816a040409480d080cf134401281790072100423c842123725d5c0b3821702fa02340bf80e900ce042a0bfc479080246e4078417d828604ccbd3810882cf5d5c23c84012372054402680b50202059c69280ff01be006c3c8955711ce14e42b083a1014905e605e804a82ef3f2c1088fea82eb5d9440441739b3a368c0948d6082e335bc1088d7e8237085c08d416f842e)))) (q (q (ReplayFast.packedGroup 6 0x44007842701de19fc1e0804b1c7103be71d8011001e00c405f80ef031238e4008800f07f6109c018855f031e242c930847902a24634be693710cce46fc0a9418f801e157c008842700621a0c0ff926108f201340a8807d26ea4dc409d98a531321674567418987f60edcb9794410312062e56691812879062674a8e8f022f5c6c02dc45100b5040e0f597da81df109c69c8be117ba157c02b8d2901de04a469a40ef8abe34bc69e8427076e591c0258d430a861bf469581ff0b02078459e8aed166d00c606181550061026e53b888b0ffa204cc1140578802022c9ee81750c42015a037c6113085016e2a192728067221c30888b30e4e143a008c0330022026c82680c32e0d016659d8b33178100ce71980118022024c07797de8023040c028809b00220164019806f1c5239eca6d805b0fea4b0c748406f8ab200f421391a104163f0c70f867f2eee21d49ca83891c46119c0c7403382060164008809b084e38fc1058c0f1816387c71295fb0252388c6fe855f07fa00cc16d811680b3026c02c80c31ca5016604d80590ab200440818427031239240378e4d08da4e5443a887b110245f4a5784812856380425c819f205e1a0cbd2406f9c92156401e842707fa12f448d88752c95016600881030136030c7248e4f2bf6016472640119c7e040c01e806d0136109c0c582432342082c7e1867f077a0694025857b0352388c1c5801108da01bc43d85592ee645f44ff819f1c59062e081805100da026c21381ab0ab2062c33f80c3077a0694b95804b13fe39348db902f1cae15245c9418b807a389c1c5887f0ffa062a0d5c10300da026c0d580c3077a06940d480108357040c01e809b1c4e0e2c43f87fd00a2062e0618e1922ee3942017c7330e7e00ba081c18b020506a635592bc834b0ef418385b90cfe4d048ac8606833f1ce491a4199972206462278bc0831f0544189418b817e026a0c4c0c3013506160a794268137026c0074183a79a5cb20bfc68300ef109c03b417d8f361d9a088c8812a9e52bc1f9811082f319fc21385b9077a0eb4334944925e905962b8816482ef03fc23384a906c905d604584c307f105ce291819080c7018c3344171801a02741db9827016a186c213807b28a20ffc93084790b1e49a427b875902b105be226800c82d70084014894c82d30034213807b0c3611620b3c28f288e1c920b1c6db0ade167a0b0c5190a46239a0aec4c7242d056e00684270c3601ec33483ff0c761f7c3ec85e505921a920acd8a509364fe20a9d8a506be03e414d918282970d6c44541458af6028a019c3fd084e00ca09dc49101ee5a1a099d88d23d102ce24280b280ef1e0c2ab8076825b0f8c3118621279a0e6a08fcbc12ae22f0a03bc2c72f4a0fcc44580770a65046e02683fb0782606cbad83968233188c0f241178986022c92893dc8223188491c8481090503561fd804d084e0edcb96986f04d611f423a8599256a03f2059c331110e229425840a18002035201dc5430dfa00ec02ac44f1721012e2af83fd08a500ee32380a08003000405c803b04860154059804a807700ec000c093000102ce04980b3000104361be82ce82170ddc2574067965e019a07ec3b702c503e61f9834081e305acb7840eb82d20cca074c1693111034e0b593fa81a305ac99f40cf82d64b92062d82b0019028e8b6800c813b0cac006409182d61812043d175001901ee33c800c80e361bc2ec405788ee618a022c59122c9010e20186fe8063030c00740259efa5b2485a401780120312009d6c90211001e549810880072e8c52185e70ece528c2ca83948003004c000809d000e000c01280170062010c05f82090586577c6b640438412088c32390090422402c344815b1fe60ef4c35856303ea403a018c057006202fc04395df1a5900c670e95df017e34aa00bc001002602740038003004a173421086471c5e409405f8031203e11b400b8423077a409c29d865907fe1a249fb8563303240bc3ba8f5f011604ea00bc017203d00c67e58d6f18ea31cc8f29394802f00fc00b9026804b010c05f80310049010e05f8043203e3ed481494e11b09010e0ff80571c9e5f6c7288e191c8e34bc236853b0b0a4e5443e87eb0086158c94a902e80872cdcb418b2a802f09dc8104003800e027400980010a0615640018017017e010c02297c92bbe206a034d1df22c90116022820902ee61ac038404580d23f9a021c05700f611b4aef8d2b0086082c69f986b28f20e249019168802f000c0098007013a000405f8017203e409454994d11ebd005e2ac84210106015c7238d2f06ea01449ca8875229a22045498e010972215c3098e5330d63924280864b22b5000e003809d0026000400b80bf004a082407480cf1ae6000c481402583fe015c01280870086614c236820b1a7a34fc0f080450b0a1bf46a1868d165a5a0c5a140259c3a11b40124087b0a634ca012ce1d1f862eac6954017800e02740098001017e005c012808715260244a688d6129c23dea048cd9b212a1d8c7b84087a12242cca708da0804b3f447e58903026220e200bce511c32391c2e88d2e800f02740098007002e009404398272e41021e0098025000202740038017063602fc0429027204a021cb9a8658810f609c043902101065a74309902a810b0f041fd8fd11fa635bc63b80510072094c7a6804d3036) (q (ReplayFast.packedGroup 6 0xc2ac8013001600241fd80c31d3e394c73d81eb02fe3a9cabd922b1d22152402c973300a9005e00880070006156400980bf001600241fd8dc11bb205fc6ee86fd245637342a4973303310026008800700061564009800b15260fec06180bf076e5bbc0c58017003e00e40048fb12262007489381310972152494e96c880130044001800707f602fc06185590026002c1db96ef0316005c00f803900a22a4c01781eb14461fdc4008009006200ce89596c91f6500261fd96ef00124202017c3fb2dde030c2ac902f0dfa00245c885492169007e0088003000e0fec05f80c30ab2004c00583b72dde062c00b8a931b4e37646ee86fd24563734207854915f6066c5bf814f06a240f200bcd3f1d3e394c0188ea680270fecb98400b8006001c54980c3003a004c00b80350072007c0058211006640ba005c003000e0044549801d0026005c01a801f018615642178211205e1bf481287390a92002c227811e803f0144061868300ee084401c8f73213a00bcb648803100a1fe48be801e806b001c001801d017e004c2ac80c31526005c01a8211085e020c8178da51ac236746d086fd2f5a12e41bb841b0e72152445688a710ae22d48a688810c221eb4a5785010ee212042d2853117fe19ca01ac0bf02fe362a00bce3d007e0044001842f000e1564061801d002e00d471781eb0dfa38e439c8549001646fc02c403f9c8600d60018007002605fc71a40178092001a009c01d0022000c0038a9307f6030c2ac83b72dde062c0098017006a084401c803f00673dec01990b2807f085c37e8b910a923f4201ac0130006001c00883fb076e5bbc06198b2802f004c00180070ab200441fd83b72dde062c00e8a93018602fc108902f1b4a35846d086fd02621ce42a48afb178e053c3b640138006001c2ac801107f60edcb77801d018602fc009801707f60edcb77818b018602fc7218e3d00631bf40f581ff1645005e0818e4c80270fec1db96ef031634f469c8d430dfa5ebc39c8549175a2f1c54186dd02f900262a880bb085e156425e8f6f0dfa00245248b91095249045c440098aa202ec2178559097a3dbc37e8ac71492065c9208312800f024c00b8031003a04740038d13029a0524001842f00221a0405e8113028204e401c8119006a2a4c3ff8012800f00c40a48003028600fc004812b028207ac028803914461fdc400801d023a5b24003403f8062050c0a48003003a047401f80bd028100fe549810902625e1409f4035809a0444aa78595025900ce09887390a9262a2018c155001d0076001922b0021000e0019079002200c41fd8427003a01440018033016619fc1e091af0096030c29c8035083e0144041803f090a29dc443888b11661ff44099315043a016c25b850f00de5a7202dd0b529b6402a01fd725214500d673d8e290f76394a019c41f006200740018033006a030c01f91091a3e346c85f973714ed00fe82d8a7711161ff492d88c31fa900d60018e3e8067004401883fb003a014400183b72882062c01980392e5e00d468e912704a603547d84035ae5e00e41fd83b72882062c0288035007e094c08b8fb2807f334406a4035822e44aa019ce9f022e3a9a018c003026d0076001801d017e365200ec00300ca0502001c0310006016c00e8033000600c40088035042201b42e6831b007e109c33f83c10096085c042403f883e03340908127013500d600e800300620044108831b00be109c1fd867f078200d48d7804b205e02fc29c8da117e2021425b82130e7200fc80e811b25c20b6c207405f8012032200ec0030062016c00182110039015e6c581291abd007601980030062004400e807100ae06b410c901d0072014412983fb042e017c8179733022e1134044405f8a7612dc2b1836d00be3f34b3a94e901fe06fa02fcf732cea53a40a7951c80af0c6c02b8cf12166017c052405787f6085c360855f00ae40bcb9980898dfa150c0c8811680af1a0c2b184270636024c11b8057011101c6080801c80bf109c2af80568067000c0188011006602cc1088217015500ce01880030066016e108805e8067000c108805b0a7612dc00880c70066062c21583b730de0fec0018031063640bc07780510072094c0c3901d022e3dec04582db009a5cb423a847d030609ac0b2807081df00c40b68003042e35ba02dc0110066031c01880030422062c1db842b205e03bc02d972f216503be025971b2165031e008803307f60edca204033806200760b687d280070044007842707f603bc00e867f078200d4229803300063a72019c00f0022007405f80b30782109c1fd867f08a603bc01a97d7006212dc0199479000639fc6a18e2d0ea248ba001c4d10e72000a059c5b901f9007671d8e3d002200c40778189031e042c059853b09a2003c1fd842703fe00740f5814b0e721bf40639733089e2d1a0a5ce7f1c5a052c91740b3a8f214ec20f8e51205e392437e922f09e602cc4418e01009a03fc454813d01961c0406f410b9c7a03bc25b800f0ac606240c78031084e14ec34180331a5a07ac59d8203092e2ec42428e348067107c0418d2f1c92510c0858033245d063e05f800e831303bc29d84d10022003c1fd842700620edca2080bf1a5a040c0c48739018f031c005418987f65104721415388a22c6a081ce51205e395c37e81ff02062c94ab88b2281df) (ReplayFast.packedGroup 6 0x5bc0014011b14a126c07640078006001c004c0b90019001e001800d084e01ec30d8093000e0024014801900361b4c00880c3013a002c2f7801302b9006e00480190052001c001800d07fe01ec30d863b0daa004404e85f92fa22ca4c4b80e302a25a0a008c00d0ac6489c986819d01b900260038003001a109c1ff861b01260fe402886d30bce0024061809d003a17ec019845d0022004c0a7930d23de006a00ec003001a001c1ff861b084e0fe404980510bce002404e80c3004a002e00585dc80131b4c2af85590ac6489cb38845d00b2006a003c00300f6186c006842728a20ffc0498007003a030c2ac977330d6007c014801900560fd400484dd0eee0154017803512261b7457495a7259a14bc0c9818d02f6473c0c2902f054e04340e4803780ca26b201ac07b00f206848e780a3205e17f4032899c805f0fd40a891b900ee11cc1338299092a531cc4b401f8006003400e83ff084e17ec079801f005e00d40a791c1014500d6001800d07fe186c21383f9003a17ec017803f003e03cc01a81a100360c548da4035800600341ff861b084e0fe400e85fb005e00fc00f84ef01e6001c2ac986b00f6514402f8107021e52ec0c080350ed6470435682a70b7619b40e48608806b000c006861b003a0ffc277842701e6001c03d945128fe01a2017c003003a003430d83ff09de109c079855900f65dcc00380c328a2024c31d85e5005e477a00fc5fb001a0ffc30d842707f2156403d977305021e0c13c815b06de066c0d0803f2bfd0076001800d000e01ec30d842728a2024c00f80210056556426e803701860274023805500e2473c0378077008a244c9668035003901161fa808b003200a403c819701ee01244a9804504c501de0a8875f0e9a4994be6406f852a343c9fc80e0808f000c01b800d000e109c061801f00f600ac26e80212ab20fd430d9451008e1d6c3ac87470ea601dc233806e80ef0fd400c802900ee065c03cc36500f2298c256892c80f305dc253893e80ef4b1c02486bc80e30cec176406f801a109c03d861b0a0a028caa7857b10ea0e1c358406392ca12844ab40619cea382c0948e8c8093037c07b80e6808f003421383ff00f6186c31d87e309fa012201bc003001a001c00f80212ab20064014844d033a068c06f86e91251007e001800d07fe001c213807b0c360fe401b809d003e03e401ac5e50145007e0018037001a0ffc30d842707f2001c0bc801500aa011c01f88e70342043c08381970bce1d14061807b28a2024c00f875b0ea61e1401a84cf0d7647f42dd866d013e072406b82b5203a40e4bf2853b093d00d60c6819700f6186c006842728a200d400b917909b9011e001800d07fe186c21383f902f2005403d94510eb213ac07c88e70b6a06842bf829527f21a5c0708d0e806f000c006842707fe01542f387330c360fe40038179096a02fc03d94510a72157c2b1803f0e8a03e42da8059018611340d1801b01be099c36f803718ce011cbf288ab310a2bcc23f8e1c80b304f40a782d2808f024c02388ab211a366c849971129d1011e84e90b109e63dda003c00300f6186c006842728a20ffc00385592ee602fc1e78047005200641fa80630f121e0c028805900de0544030406f8dba1ddc57495a7259a14bcaf4818d02f606141534061801a109c2ac807b07fe5dcc30d83f500c60084061847300c2625c13382bd0552557c29493a280c3550400684270ab201ec1ff97730c360fd403191c70f06068406c91cf15ce410202cc051001a156403d83ff2ee602fc1e784270c360fd403187830f12006401480c3246601640cb947501c5016600c8029001a02fc03d80df034207fc8e7899d00ca40ba023c00d0ab201ec1ff9773017e0f3c061861b084e51441fc804700a200fc03081732bd246240c0805880c305841e64059abd22b3c02c91fc800f000c00380a280bf01844734035831a47f435c8016800f01540018035013a003405f83cf0186024c36d800680b7407402d97cb00bd01961258a1480bf04bc7bb405baf96393202ccbe506350156001805180f6034a024c7e306da0dbc0cd81a12722625c00d83f90dc2117201ac19d0006024c01a80a2807f1b7422e4035806a00342b1855f084e01ec30d844d03461164b41830700361c9437185bf0b3d00d6061800c806701ec00683ff2ee617743c1800b02b500c63c182ed04f100be14b8724804b003421383ff00f6186c2f785f901d24744c06863a803f0bb43f040118efa004200ec00d084e01ec30d866923a2560200bcc6704d2048a009c7b5002317bc074400b8ea60034213807b0c361ed438780c5311a5c8a003c00d084e01ec30d80a302c6167c39286b700fd000e00180b9026e001c05c8002801310bc33e878311ea04cc62e4007800602dc07d820b0131000e0088003000e156454980130016002400b801f0072007401291091f62449c20d817f026212e4b6491310ffe200c0178804804b009400e8017003e00e40288011000e000c2ac801300160024549842f03d6288c3fb87fb0fea200445a914d006205fc48d915100660fcc37e80790ee241c42a4871e80633e54b649102804b007400b801f0072004400380030ab2004c00580091526030c8518f7d216a009420d817f026212e43ff8803100a40bc017c8810ff245f42a491e709c5007e00b8011000e))) (q (ReplayFast.packedGroup 6 0x157c001804301c60254032803b0d1a023a01dc5cd005e019c02d85cd007502e6b97806a808700bc05c8043015b030c017408b896a12dc25c83f9011602b2021c0dd008500d606a80350d7902ee56781eb00d201745d9902e80530ff42ae868d0052114a05bc0bf005d02860018060811f001c053407180c62ed402a402d80360066009801901c6084404a40198026038c04a80f9042e0282009c05901c602540448043017602f400780f9003201c403783ff014e107425b80130c2207ac20e84b7007214ec9ca88ab10fa21d443f87330fd622c43fe864324be15ec46b85df0c920cf200cc0f900b202240718095017a01bc06d800f0086023c34680f900b2022405d80bd00de140c1db802d11d607fc00c80490a76079c0a940198eea006405081e7164d023e07c80590112038c04a8043017602f4007806f0a06037c21183b730de00b404797050f2206742b1819503fe23ac0c5944515e6165c2c78131024a02dc00c80cc81bf01bc06dc06b2fee01c200cc1eb003102f60078043304e016404480e3012a010c05d868907fe107425b80390a76029c00988ab0c221ccc32040bb80060192059c003006d024606f8720811f108c1db93f4804b01ec003c55d0549000e00180f1014e03c4071809501ee2a4c48180e3012a04c405e4003801e03c405c800f017e03c40748025011e000c00397f70111001e00780f3000e20a40474003801e03cc0478007105203c4035800f084a156407983b727ea02ec07c802530de02fc074808f03d6000a047c00f017e03cc07480f901e2001c2ac80f70156023c02e83b7014207fc9e181e701e9023e07880f9001e03cc00380ab004a024c05f80e922be0282012c00f01e6156404e83b700f6186c04880bf01d200e4078800701ee00943c1828105d6056c07580db151e1ccc2d2808f08ce1ffc402888122fa139c1ea84b929be02ca012c00f01f203cc00383fb0c3601ecbd080bf0ab2027421294512db2028c012978281e703cc07c976081f702fc02cc0f100b103e6061800e81ef03c407b801a817302e404a40f781e2000600080950172003a000c00f018603c406e800101e703c40214001aa8203c4000403d807a4b7a078c0b1001d03be426926e81d302c402c40e780f617745e040e183d6051407040e581e205a4051401f882e007a071c0b9005d038602985368097109c02540df889e11445c840dd842201c2000c0012ad10016000800481b7000424c40d9800221ca06bc001189d03560008c54819b000475f40c980023bd2063c001189903160008eb2817b000475640b780023aba059c0011d6902be0008eba815b000475c40ab80023be2054c00118b5029e0008eda814b000478c40a180023b0a04fc0011d8d026e0008f2e8133000479a409580023792049c0011df902260008ee8810b0004799408380023bfa03fc0011e2901e60008f1280ef0004777407180023b5a037c0011dc901ae0008edc80d3000477b406580023b8a031c0011e6d01860008f0e80bf0004796405d80023bc202dc0011dd501660008d4680af00047a0405580023d0a028c0011e21013e0008ed28093000476a404780023b22022c0011d99010e0008ee6807f0004786403780023b3a01ac00118ad00ce0008c5e8063000462c402f80020392015c49701ee124437482910d56485c5c340298eb2025200fc4852d3e0b4200ec01b001e02b46c7400f8002003a00dc0011dc100663ba853f169211445a040078d120ffc1e0800680230134008977c801b00342af8170802f12d4b24400f81ca02bc007401381020dd4a9f9394801f004c053800e8027055c07d401188ea498a005c61b28a2010a004c0172555001e2ac97728007609c02683ff076e108cb96826b08ea07fc9b6899701e60022000c0070006000402e80010006002c8164007800e000c00080b91c81002e0618006801301341db84232e5a00b4a8a804e800f0284001c0030012000c009800d084e001c049801114d6030c005861b001a109c535809d076e01ec1ff863b0b2e059c3874011801a0ffc03d861b0ac65e8452d96d700320042009c00700060034213807b0126004c061809d14d602fc00e801b003e028c012c38f03fe01e44ce81a100ca473c817401f801a027405f80a3001a0edc03d861b084e51441c8806b2f05006e001800d084e001c0098a6b013a0edc00e807b0c36006c02a401d8006003421380c300f6186c049803100aa000c3a38759001a001c009809d076e109c30d801d032e007c98b8079071e028a00fc01511ce04f4935401d80aa000c3ac875b001a001c009809d076e02fc2138a6b018601ec30d801d0116007c37480251f4e3ea402d8a7d00ae14ec0f5806101b64152012c06312b5007e01480a8803b0154001800d000e004c05f80930146003404e83b70c36109c98b87470eb601eca288391071e01ac9b684630151004e02a80070006003421383ff00f6186c2ac8563002200a4010801914b6004c135988b018602fc0d3819d0346163c0ac81ff006e0ebc18d92e9047e0a443a79326802300342b185590abe109c1ff861b262e179c00e81a7033a007c987800d084e0ffc03d861b0b26004200fc07b01f2186c006842728a20ffc2df930f0b2e4704a3f8c6726da49ac22f981c803b186c03d800d084e15642b183b70782006e0ac80a28027) (q (ReplayFast.packedGroup 5 0x220c6328070800300bc021800900020034930890b0b1e4d8c225807c801b00bc02180010d2201ec00280e3012a014403c80772fee002e05b80588003002400080a7005e242c226807d008649842c7802f24460224001805917d602d4002874d0eb218cc005800d096a12fc93480352d4200ca006c90b008600bc1ff844507f1002e1fa918c80030024005800100862fac006400b808600bc002839f001614e404e8011817e0f3a005c051005e109c02183ff0012186c0ba80c501c6025400587590eca177403f80830dfa04bc2af815115f5002e002802f084e010c1ff80090c3605d4062839f0c76629c3b880a1000a00bc25d801f00a603ea004c00b001202b400180430c3600bc2138005073e038c04a80d901a6028c3ad81588013002401780bf000a016400c808922be0112005c009008601ec0058079016e00b2005c043005e1a4403d800501c6025400583c300b2006404480392c5a0322005c02f00861a341ff9733009a01ec002839f04d6543401780430d2201ec07180950016024c104804e8017001401780430d1a1a4407180950b522e7c37e80268013010c0718095005e0024348882901550026021809b00a21894004801301c602540178fc30182082405540098086026c002839f005e0ffc213861b00120f0c02c80530006022c031853b14ee007c44187711152629443640098086186c0178427009a026c01880a9000a0e7c071809507fe027413580110016629c24d80af0efe1e2439580ed0262021c0ce816a800b0024002806e801301ac02180090c3600bc0bc955900420342004c06b00120014017804307fe108c00180bf0032022404d805f0d1261ac1de856301321dd40a34025b04e029a004c00500d6010c017855f30d601ba002c009014e00bc05c80048013010c036807b0c3600bc00280030abe030c66c802f0086038c04a80250012038c04a989f0a8604540344009805e010c0718095004a0024013d02f04120122004c5cd00861bf4073400580b6022400280a70036010c07180950082186c017842707fe000c04580090e6622ac29d80c3006e08240344009808601ec30d802f07fe1902002c02f00da001405283b7015a02dc064804300f617340138058800b01b40178005076e0024061805c8013038c04a8209008d00160178427008601ec30d9451016a01342e680e3012a0ffc135809d2882163c29c819d032a5ccc5798131000a032c0044005805e0014048406d80b60222033c06d005b191c016405b815a016c323816d0059016e01780c302a200bc2af80030b9a010c01d804d016a0234b97922308f204ec38481ff0176016201dc151005e) (ReplayFast.packedGroup 4 0x3c05880b70002173402180e3012a000c04b8025005d000e02c800700120034002800b110629dc0018068801b001407180950412002c4418a770165002e000804301c6025443b83470af6033a004c043005e038c04a8001304e01dc104809e800f0164017804300021a24c1380190006022400380d7018e00fc030855f02a261c403f88bb0a860412003c01b005e001402180e3012a0004344800700a60ffc0048069205e0b44b50855f002e220a004c0650086038c04a8005041201d420c8053000217341bb80810c4a1214168803d01de220c444846f08d221dc4748023068d0006001800500020e141cf804301c602540049335026a02dc02c80192bf6039481c40098012002c04280670039002e0048005000201bc021802f01860324070800a801300bc0008009000a0e7c1c2801080130024002839f008600bc014800d002602242d48b9d040a170ca8686a90e125112009c02f0012012a006c02f0012012c0028043005e00242a88063090a00a402a8543073e0ffc02b8775028e00ac0394009805e114405b802f00861a3403d8001070a00141cf83ff0006022400483e907ea00540af803b00e10026021802f00f6000c071809501120544002839f0002016434683ff2466594cb2486e92392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37479 : (runProg 6 (evenMask 217) (s37479,get4 s37479 0) p37479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 50] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h56 h72 h74 h80 h82 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z7542 u82 82),(R u1 Z3 1)⟩,⟨(R Z1039 u82 82),Z4508,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1936 101),Z6018,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2691,Z6920,Z2691,Z2691⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R (R Z7631 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1372 27),(R Z4660 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,(R Z6364 u82 82),Z2170,Z2170⟩,⟨Z2892,Z7010,Z2892,Z2892⟩⟩,⟨⟨(R u44 Z574 44),Z3864,Z7783,(R u44 Z574 44)⟩,⟨Z1516,(R Z5187 u56 56),Z1516,Z1516⟩,⟨Z2381,Z6552,Z2381,Z2381⟩,⟨Z3074,Z7119,Z3074,Z3074⟩⟩,⟨⟨(R u80 Z760 80),Z4230,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5747 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2554,(R Z6804 u82 82),Z2554,Z2554⟩,⟨Z3240,Z7343,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,(R (R Z7569 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z1156,Z4548,Z1156,Z1156⟩,⟨(R u37 Z1974 37),Z6063,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2738 101),(R Z6951 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3696,Z7656,(R u72 Z334 72)⟩,⟨(R u91 Z1390 91),Z4700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2229 44),(R Z6400 u82 82),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2911,Z7032,Z2911,Z2911⟩⟩,⟨⟨Z644,Z4052,Z7834,Z644⟩,⟨(R Z1550 u86 86),(R (R Z5378 u36 36) u56 56),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2418,Z6693,Z2418,Z2418⟩,⟨(R u121 Z3132 121),Z7143,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4284,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1786 u36 36),(R (R Z5783 u36 36) u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2592 u82 82),Z6823,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3271,Z7374,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R (R Z7587 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R Z1200 u85 85),(R (R Z4573 u36 36) u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6098,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2803 u86 86),(R (R Z6969 u21 21) u85 85),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u72 Z398 72),Z3775,Z7683,(R u72 Z398 72)⟩,⟨(R u91 Z1423 91),Z4945,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),(R (R Z6425 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z7082 u21 21) u82 82) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4112,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1586 91),Z5402,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2440 44),Z6729,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3179,Z7168,Z3179,Z3179⟩⟩,⟨⟨(R u27 Z941 27),Z4396,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1856,(R Z5847 u56 56),Z1856,Z1856⟩,⟨Z2639,Z6853,Z2639,Z2639⟩,⟨Z3297,(R (R (R Z7496 u21 21) u82 82) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R (R Z7606 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4608 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R Z6237 u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2841,Z6989,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z508 74),Z3816,Z7743,(R u74 Z508 74)⟩,⟨Z1496,Z5086,Z1496,Z1496⟩,⟨(R Z2350 u38 38),Z6459,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,Z4168,Z724,Z724⟩,⟨(R u80 Z1635 80),(R Z5583 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2477 80),Z6767,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3202,(R (R Z7321 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z1002,Z4452,Z1002,Z1002⟩,⟨(R u101 Z1891 101),Z5956,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2674,Z6885,Z2674,Z2674⟩,⟨Z3315,(R Z7520 u82 82),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R Z7552 u82 82),(R u1 Z8 1)⟩,⟨(R u22 Z1107 22),Z4524,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1940 101),(R Z6045 u82 82),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2695,Z6924,Z2695,Z2695⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3649,Z7638,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1377 27),Z4672,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2179 44),(R Z6372 u82 82),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2897,Z7014,Z2897,Z2897⟩⟩,⟨⟨(R u74 Z593 74),Z3875,Z7791,(R u74 Z593 74)⟩,⟨(R u22 Z1520 22),Z5192,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2394,Z6572,Z2394,Z2394⟩,⟨(R Z3099 u108 108),Z7128,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z776,Z4244,Z776,Z776⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5758 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2563,(R (R Z6808 u21 21) u85 85),Z2563,Z2563⟩,⟨Z3251,Z7353,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R (R Z7574 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R Z1169 u21 21),(R Z4556 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1995 101),Z6067,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u22 Z2760 22),(R Z6956 u82 82),(R u22 Z2760 22),(R u22 Z2760 22)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3743,Z7662,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1395 27),(R Z4711 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2236 44),(R (R Z6404 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2932 121),Z7036,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,(R Z4082 u36 36),Z7840,Z669⟩,⟨(R u27 Z1554 27),Z5382,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,Z6715,Z2427,Z2427⟩,⟨(R u121 Z3142 121),Z7148,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4292,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1799,Z5789,Z1799,Z1799⟩,⟨Z2600,Z6827,Z2600,Z2600⟩,⟨Z3280,Z7384,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3550,(R (R Z7592 u21 21) u85 85),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1206,(R Z4578 u36 36),Z1206,Z1206⟩,⟨(R u72 Z2047 72),(R (R Z6120 u21 21) u85 85),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2817,Z6973,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3786,Z7693,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1427 91),Z5021,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),(R (R Z6434 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2952 57),(R Z7086 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,Z4140,Z706,Z706⟩,⟨(R u91 Z1596 91),(R Z5414 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2447 44),Z6736,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3187,Z7172,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z967 91),(R Z4408 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1865 u108 108),Z5851,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2645,Z6862,Z2645,Z2645⟩,⟨Z3302,(R (R (R Z7500 u21 21) u82 82) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R Z7610 u21 21) u85 85),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4624,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2119 44),Z6247,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2853,Z6996,Z2853,Z2853⟩⟩,⟨⟨Z512,Z3824,Z7754,Z512⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨Z2358,Z6464,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7105 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z742,Z4182,Z742,Z742⟩,⟨(R u80 Z1646 80),(R Z5616 u36 36),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2493 57),Z6774,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3206,(R (R Z7327 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z1007,Z4468,Z1007,Z1007⟩,⟨(R u101 Z1895 101),(R (R Z5977 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2678,Z6890,Z2678,Z2678⟩,⟨Z3321,(R Z7526 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R Z7558 u82 82),(R u1 Z16 1)⟩,⟨(R u22 Z1111 22),Z4532,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u37 Z1960 37),(R (R Z6049 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z6929,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u86 86),Z3665,Z7646,(R Z298 u86 86)⟩,⟨(R u91 Z1381 91),(R Z4680 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2217 u108 108),(R Z6381 u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2901,Z7024,Z2901,Z2901⟩⟩,⟨⟨(R u74 Z605 74),Z3882,Z7806,(R u74 Z605 74)⟩,⟨Z1533,(R Z5308 u56 56),Z1533,Z1533⟩,⟨Z2404,Z6616,Z2404,Z2404⟩,⟨(R Z3103 u108 108),Z7133,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z810 80),Z4264,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1754,(R Z5771 u36 36),Z1754,Z1754⟩,⟨Z2578,(R (R Z6813 u21 21) u85 85),Z2578,Z2578⟩,⟨Z3260,Z7365,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7578 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z1184,(R Z4562 u36 36),Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z6077,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2781,(R (R Z6960 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3750,Z7673,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1399 27),(R Z4718 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6408 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2937 121),Z7057,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z680,Z4092,Z7850,Z680⟩,⟨(R u27 Z1564 27),Z5388,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,Z6720,Z2431,Z2431⟩,⟨Z3155,Z7160,Z3155,Z3155⟩⟩,⟨⟨Z887,Z4302,Z887,Z887⟩,⟨Z1814,(R Z5819 u56 56),Z1814,Z1814⟩,⟨Z2618,Z6839,Z2618,Z2618⟩,⟨(R Z3289 u56 56),Z7392,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R (R Z7596 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R u72 Z1233 72),(R Z4587 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2057 72),Z6134,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R Z2827 u56 56),Z6978,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3792,Z7719,(R u65 Z450 65)⟩,⟨Z1447,Z5033,Z1447,Z1447⟩,⟨Z2329,(R (R Z6438 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u57 Z2956 57),(R Z7092 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z4152 u36 36),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1621,(R Z5538 u56 56),Z1621,Z1621⟩,⟨Z2463,Z6742,Z2463,Z2463⟩,⟨Z3194,(R Z7310 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z979 91),Z4424,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1869 u108 108),(R Z5863 u56 56),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2651,Z6873,Z2651,Z2651⟩,⟨Z3307,(R Z7506 u82 82),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3619,(R (R Z7620 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1328 u10 10),(R Z4636 u56 56),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2148,(R (R (R Z6351 u21 21) u82 82) u85 85),Z2148,Z2148⟩,⟨Z2857,Z7000,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z528 27),Z3837,Z7758,(R u27 Z528 27)⟩,⟨Z1507,(R Z5144 u56 56),Z1507,Z1507⟩,⟨Z2369,Z6480,Z2369,Z2369⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7109,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4192,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1652 80),(R Z5689 u56 56),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2523 121),(R Z6795 u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,Z7333,Z3211,Z3211⟩⟩,⟨⟨Z1013,Z4486,Z1013,Z1013⟩,⟨(R u101 Z1899 101),Z5984,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2682,Z6895,Z2682,Z2682⟩,⟨Z3339,(R Z7531 u82 82),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7565 u82 82),(R u65 Z20 65)⟩,⟨(R u22 Z1115 22),Z4542,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u37 Z1970 37),Z6056,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2722 u21 21),(R Z6947 u82 82),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z322 u8 8),Z3690,Z7650,(R Z322 u8 8)⟩,⟨(R u91 Z1385 91),Z4688,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,(R Z6392 u82 82),Z2222,Z2222⟩,⟨Z2906,Z7028,Z2906,Z2906⟩⟩,⟨⟨Z621,Z3890,Z7810,Z621⟩,⟨Z1545,(R Z5369 u56 56),Z1545,Z1545⟩,⟨Z2411,Z6680,Z2411,Z2411⟩,⟨(R u57 Z3112 57),Z7139,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z815 80),(R Z4275 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1761,(R (R Z5775 u36 36) u56 56),Z1761,Z1761⟩,⟨Z2588,(R (R Z6817 u21 21) u85 85),Z2588,Z2588⟩,⟨Z3265,Z7369,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R (R Z7583 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R Z1196 u85 85),(R Z4567 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6085,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2796,(R (R Z6965 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3759,Z7678,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2285 37),(R (R Z6416 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),Z7063,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4100,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1572 27),Z5398,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,⟨Z3172,Z7164,Z3172,Z3172⟩⟩,⟨⟨Z898,Z4372,Z898,Z898⟩,⟨Z1847,(R Z5828 u56 56),Z1847,Z1847⟩,⟨Z2626,Z6846,Z2626,Z2626⟩,⟨Z3293,(R (R (R Z7491 u21 21) u82 82) u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R (R Z7601 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u72 Z1247 72),Z4596,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u57 Z2080 57),Z6154,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2834,Z6982,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z501 74),Z3803,Z7735,(R u74 Z501 74)⟩,⟨Z1476,(R Z5053 u56 56),Z1476,Z1476⟩,⟨Z2341,(R (R Z6445 u21 21) u85 85),Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4160,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1629 u16 16),(R Z5562 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u80 Z2470 80),Z6746,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3198,(R Z7317 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z989,Z4440,Z989,Z989⟩,⟨(R u37 Z1885 37),Z5874,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6878,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3311,(R Z7512 u82 82),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3635,(R (R Z7624 u21 21) u85 85),(R u72 Z185 72)⟩,⟨(R u74 Z1345 74),Z4652,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2161 74),(R Z6357 u82 82),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2888,Z7005,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z554 91),Z3858,Z7770,(R u91 Z554 91)⟩,⟨(R u22 Z1511 22),(R Z5174 u56 56),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2377,Z6534,Z2377,Z2377⟩,⟨Z3052,Z7114,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z755 80),(R Z4216 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5714 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2537,(R Z6800 u82 82),Z2537,Z2537⟩,⟨Z3221,Z7338,Z3221,Z3221⟩⟩,⟨⟨Z1035,(R Z4500 u56 56),Z1035,Z1035⟩,⟨(R u101 Z1904 101),Z6005,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2687,Z6899,Z2687,Z2687⟩,⟨Z3353,(R Z7537 u82 82),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z7543 u82 82),(R u1 Z4 1)⟩,⟨Z1040,Z4512,Z1040,Z1040⟩,⟨(R u101 Z1937 101),Z6020,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2692,Z6921,Z2692,Z2692⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,Z7633,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1373 27),Z4662,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u44 Z2172 44),(R Z6366 u82 82),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2893,Z7011,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z585 44),Z3866,Z7784,(R u44 Z585 44)⟩,⟨(R u22 Z1517 22),(R Z5189 u56 56),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2382,Z6554,Z2382,Z2382⟩,⟨Z3089,Z7122,Z3089,Z3089⟩⟩,⟨⟨Z764,(R Z4238 u56 56),Z764,Z764⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5748 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2555,(R Z6805 u82 82),Z2555,Z2555⟩,⟨Z3245,Z7344,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R (R Z7570 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1158,Z4550,Z1158,Z1158⟩,⟨(R u101 Z1985 101),Z6064,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2740 101),(R Z6953 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z352,Z3727,Z7657,Z352⟩,⟨(R u91 Z1391 91),Z4704,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2230 44),(R (R Z6401 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2929 57),Z7033,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,Z4060,Z7835,Z665⟩,⟨(R Z1551 u86 86),(R Z5379 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2420,Z6694,Z2420,Z2420⟩,⟨(R u121 Z3136 121),Z7144,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4286,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1787 u36 36),(R (R Z5784 u36 36) u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2593 u82 82),Z6824,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3274,Z7375,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,(R (R Z7588 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1201,(R (R Z4574 u36 36) u56 56),Z1201,Z1201⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6100,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2804 u86 86),(R (R Z6970 u21 21) u85 85),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3776,Z7685,(R u80 (R u72 Z399 72) 80)⟩,⟨(R u91 Z1424 91),(R Z4948 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),(R (R Z6429 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2948 57),(R Z7083 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4116,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1590 91),(R Z5404 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2441 44),Z6730,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3180,Z7169,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z945 27),Z4398,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1857,(R Z5848 u56 56),Z1857,Z1857⟩,⟨Z2641,Z6855,Z2641,Z2641⟩,⟨Z3298,(R (R (R Z7497 u21 21) u82 82) u85 85),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R Z7607 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4610,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2109 121),(R Z6239 u82 82),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,Z6992,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z509 74),Z3820,Z7744,(R u74 Z509 74)⟩,⟨(R Z1498 u85 85),(R Z5105 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u38 38),Z6460,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z735,(R Z4176 u56 56),Z735,Z735⟩,⟨(R u80 Z1642 80),Z5587,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2481 80),Z6770,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3203,(R (R Z7322 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z1003,(R Z4456 u56 56),Z1003,Z1003⟩,⟨(R u101 Z1892 101),Z5965,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2675,(R Z6887 u82 82),Z2675,Z2675⟩,⟨Z3316,(R Z7522 u82 82),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R Z7554 u82 82),(R u1 Z9 1)⟩,⟨(R u22 Z1108 22),Z4528,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1941 101),(R Z6046 u82 82),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2696,Z6926,Z2696,Z2696⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3651,Z7640,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1378 91),Z4674,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,(R Z6377 u82 82),Z2207,Z2207⟩,⟨Z2898,Z7015,Z2898,Z2898⟩⟩,⟨⟨(R u80 Z596 80),Z3879,Z7803,(R u80 Z596 80)⟩,⟨Z1527,Z5201,Z1527,Z1527⟩,⟨Z2398,Z6584,Z2398,Z2398⟩,⟨Z3100,Z7129,Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4246,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5764 u36 36) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2568,(R (R Z6809 u21 21) u85 85),Z2568,Z2568⟩,⟨Z3257,Z7354,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7575 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R Z1170 u21 21),(R Z4558 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),Z6068,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u22 Z2762 22),(R Z6957 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u72 Z385 72),Z3746,Z7663,(R u72 Z385 72)⟩,⟨(R u27 Z1396 27),(R Z4712 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2239 44),(R (R Z6405 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2933 121),(R Z7054 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,(R Z4084 u36 36),Z7841,Z670⟩,⟨(R u27 Z1558 27),Z5383,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2428,(R Z6717 u82 82),Z2428,Z2428⟩,⟨(R u121 Z3143 121),Z7151,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4296,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1811,Z5793,Z1811,Z1811⟩,⟨Z2604,Z6829,Z2604,Z2604⟩,⟨Z3283,Z7385,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R (R Z7593 u21 21) u85 85),(R u65 Z68 65)⟩,⟨(R u22 Z1212 22),(R Z4580 u36 36),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2054,Z6124,Z2054,Z2054⟩,⟨Z2819,Z6974,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3787,Z7695,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1428 91),Z5022,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),(R (R Z6435 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2953 57),(R Z7087 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4148,Z707,Z707⟩,⟨(R u91 Z1597 91),(R Z5528 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2449,Z6738,Z2449,Z2449⟩,⟨Z3188,(R (R (R Z7307 u21 21) u82 82) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z971 91),Z4412,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1866 u108 108),(R Z5853 u56 56),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2646,Z6869,Z2646,Z2646⟩,⟨Z3303,(R Z7502 u82 82),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R Z7611 u21 21) u85 85),Z139⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4626,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2122,Z6248,Z2122,Z2122⟩,⟨Z2854,Z6997,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z518 27),Z3830,Z7755,(R u27 Z518 27)⟩,⟨(R u22 Z1502 22),(R Z5123 u56 56),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2361,Z6469,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7106 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z744,Z4184,Z744,Z744⟩,⟨Z1647,(R Z5634 u56 56),Z1647,Z1647⟩,⟨(R u57 Z2499 57),Z6777,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3207,(R (R Z7328 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z1008,Z4470,Z1008,Z1008⟩,⟨(R u101 Z1896 101),(R (R Z5978 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2679,Z6891,Z2679,Z2679⟩,⟨Z3326,(R Z7528 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R Z7559 u82 82),(R u1 Z17 1)⟩,⟨(R u22 Z1112 22),Z4536,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u37 Z1961 37),(R (R Z6050 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z6930,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3666,Z7647,Z300⟩,⟨(R u91 Z1382 91),Z4682,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2219 u108 108),(R Z6389 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2902,Z7025,Z2902,Z2902⟩⟩,⟨⟨(R u80 Z608 80),Z3884,Z7807,(R u80 Z608 80)⟩,⟨Z1538,Z5333,Z1538,Z1538⟩,⟨Z2406,Z6618,Z2406,Z2406⟩,⟨Z3105,Z7135,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4268,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1758,(R Z5772 u36 36),Z1758,Z1758⟩,⟨Z2579,(R (R Z6814 u21 21) u85 85),Z2579,Z2579⟩,⟨Z3262,Z7366,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3508,(R (R Z7579 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z1193,(R Z4563 u36 36),Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z6078,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2784,(R (R Z6961 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3754,Z7674,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1400 27),(R Z4720 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6410 u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2939 121),Z7058,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,Z4094,Z7852,Z681⟩,⟨(R u27 Z1565 27),Z5390,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z6721,Z2432,Z2432⟩,⟨Z3158,Z7161,Z3158,Z3158⟩⟩,⟨⟨(R u22 Z890 22),Z4304,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1815,Z5820,Z1815,Z1815⟩,⟨Z2619,Z6840,Z2619,Z2619⟩,⟨(R Z3290 u56 56),Z7396,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R (R Z7597 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z1234,(R Z4588 u36 36),Z1234,Z1234⟩,⟨Z2058,Z6136,Z2058,Z2058⟩,⟨(R Z2829 u56 56),Z6979,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z497 74),Z3793,Z7721,(R u74 Z497 74)⟩,⟨(R Z1468 u21 21),(R Z5038 u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2332,(R (R Z6439 u21 21) u85 85),Z2332,Z2332⟩,⟨(R u121 Z2973 121),(R Z7093 u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4154,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1624,(R Z5544 u36 36),Z1624,Z1624⟩,⟨Z2464,Z6743,Z2464,Z2464⟩,⟨Z3195,(R Z7311 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z980 91),Z4428,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1870 u108 108),(R Z5869 u56 56),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2656,Z6875,Z2656,Z2656⟩,⟨Z3308,(R Z7507 u82 82),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3620,(R (R Z7621 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1329,Z4640,Z1329,Z1329⟩,⟨(R u74 Z2150 74),(R Z6353 u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2858,Z7001,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z531 27),Z3839,Z7760,(R u27 Z531 27)⟩,⟨(R u22 Z1508 22),(R (R Z5153 u36 36) u56 56),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2371,Z6488,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7110,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4206,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1654,(R Z5703 u56 56),Z1654,Z1654⟩,⟨(R u121 Z2525 121),(R Z6796 u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3214,Z7334,Z3214,Z3214⟩⟩,⟨⟨Z1022,Z4488,Z1022,Z1022⟩,⟨(R u101 Z1901 101),Z5985,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2684,Z6896,Z2684,Z2684⟩,⟨Z3341,(R Z7533 u82 82),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R Z7566 u82 82),(R u65 Z21 65)⟩,⟨(R u22 (R Z1117 u21 21) 22),Z4543,(R u22 (R Z1117 u21 21) 22),(R u22 (R Z1117 u21 21) 22)⟩,⟨(R u37 Z1971 37),Z6057,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2729 101),(R Z6948 u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3691,Z7652,(R Z323 u8 8)⟩,⟨(R u91 Z1387 91),Z4690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2224 44),(R Z6394 u82 82),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2908,Z7029,Z2908,Z2908⟩⟩,⟨⟨Z639,Z3891,Z7811,Z639⟩,⟨(R Z1547 u86 86),(R Z5375 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2414,Z6689,Z2414,Z2414⟩,⟨(R u57 Z3117 57),Z7140,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4276 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1762,(R Z5776 u36 36),Z1762,Z1762⟩,⟨(R Z2589 u82 82),Z6819,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3267,Z7371,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R (R Z7584 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R Z1197 u85 85),(R Z4568 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6087,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2800,(R (R Z6966 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨(R u72 Z395 72),Z3763,Z7679,(R u72 Z395 72)⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),(R (R Z6417 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),Z7064,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4104,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u91 Z1580 91),(R Z5399 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2436 44),Z6726,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3173,Z7165,Z3173,Z3173⟩⟩,⟨⟨(R u22 Z901 22),Z4380,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1848,(R Z5832 u56 56),Z1848,Z1848⟩,⟨Z2627,Z6850,Z2627,Z2627⟩,⟨Z3294,(R (R (R Z7492 u21 21) u82 82) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7602 u21 21) u85 85),(R u1 Z104 1)⟩,⟨(R Z1249 u86 86),Z4598,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u121 Z2093 121),Z6156,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2837,Z6983,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z504 74),Z3805,Z7739,(R u74 Z504 74)⟩,⟨Z1483,Z5079,Z1483,Z1483⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,⟨(R u121 Z2977 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4162,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1630 u16 16),(R Z5568 u56 56),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u80 Z2471 80),Z6747,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3199,(R Z7318 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z992,Z4444,Z992,Z992⟩,⟨(R (R u37 Z1888 37) u38 38),Z5953,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2671 u36 36),Z6879,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3312,(R Z7513 u82 82),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3637,(R (R Z7625 u21 21) u85 85),(R u72 Z186 72)⟩,⟨(R u74 Z1352 74),Z4656,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2162 74),(R Z6359 u82 82),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2889,Z7006,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),Z3859,Z7771,(R u91 Z557 91)⟩,⟨Z1513,Z5175,Z1513,Z1513⟩,⟨Z2378,Z6536,Z2378,Z2378⟩,⟨(R u44 Z3066 44),Z7115,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z757 80),Z4224,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5716 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2541,(R Z6801 u82 82),Z2541,Z2541⟩,⟨Z3233,Z7339,Z3233,Z3233⟩⟩,⟨⟨(R Z1036 u82 82),Z4502,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1932 101),Z6013,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2688,Z6900,Z2688,Z2688⟩,⟨Z3357,(R Z7538 u82 82),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R Z7544 u82 82),(R u1 Z5 1)⟩,⟨(R Z1041 u82 82),(R Z4516 u36 36),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1938 101),Z6022,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2693,Z6922,Z2693,Z2693⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,Z7634,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1375 27),Z4664,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u44 Z2175 44),(R Z6368 u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2894,Z7012,Z2894,Z2894⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z3868,Z7785,(R (R Z586 u10 10) u16 16)⟩,⟨(R u22 Z1518 22),Z5190,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2388,Z6556,Z2388,Z2388⟩,⟨Z3093,Z7124,Z3093,Z3093⟩⟩,⟨⟨Z765,(R Z4240 u56 56),Z765,Z765⟩,⟨Z1712,(R Z5749 u56 56),Z1712,Z1712⟩,⟨Z2557,(R (R Z6806 u21 21) u85 85),Z2557,Z2557⟩,⟨Z3246,Z7350,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3451,(R (R Z7572 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1167,Z4552,Z1167,Z1167⟩,⟨(R u101 Z1986 101),Z6065,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2753,(R Z6954 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z380 72),Z3729,Z7658,(R u72 Z380 72)⟩,⟨(R u91 Z1392 91),Z4708,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2233 44),(R (R Z6402 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2930 121),Z7034,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z666,Z4072,Z7836,Z666⟩,⟨(R Z1552 u86 86),(R Z5380 u36 36),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2421,Z6695,Z2421,Z2421⟩,⟨(R u121 Z3137 121),Z7146,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4288,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1788 u36 36),(R (R Z5785 u36 36) u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,Z6825,Z2594,Z2594⟩,⟨Z3276,Z7376,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3540,(R (R Z7589 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u22 Z1202 22),(R (R Z4575 u36 36) u56 56),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u72 Z2044 72),(R (R Z6117 u21 21) u85 85),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R Z2805 u86 86),Z6971,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u72 Z402 72),Z3780,Z7688,(R u72 Z402 72)⟩,⟨(R u91 Z1425 91),(R (R Z5017 u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),(R (R Z6431 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2950 57),(R Z7084 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4122,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1591 91),(R Z5408 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,(R Z6734 u82 82),Z2443,Z2443⟩,⟨Z3181,Z7170,Z3181,Z3181⟩⟩,⟨⟨(R u27 Z954 27),Z4400,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1860,(R Z5849 u56 56),Z1860,Z1860⟩,⟨Z2642,Z6858,Z2642,Z2642⟩,⟨Z3299,(R (R (R Z7498 u21 21) u82 82) u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R Z7608 u21 21) u85 85),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4612,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,(R (R Z6241 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2849,Z6993,Z2849,Z2849⟩⟩,⟨⟨(R u74 Z510 74),Z3822,Z7745,(R u74 Z510 74)⟩,⟨(R Z1499 u85 85),(R Z5111 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u38 38),Z6461,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z738,Z4178,Z738,Z738⟩,⟨Z1643,(R Z5594 u56 56),Z1643,Z1643⟩,⟨(R Z2482 u108 108),Z6771,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3204,(R (R Z7323 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z1004,Z4460,Z1004,Z1004⟩,⟨(R u101 Z1893 101),(R Z5974 u82 82),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2676,(R (R Z6888 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3317,(R Z7523 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R Z7555 u82 82),(R u1 Z10 1)⟩,⟨(R u22 Z1109 22),Z4530,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1958,(R Z6047 u82 82),Z1958,Z1958⟩,⟨Z2698,Z6927,Z2698,Z2698⟩⟩,⟨⟨Z247,Z3661,Z7643,Z247⟩,⟨(R u91 Z1379 91),Z4676,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2211,(R Z6379 u82 82),Z2211,Z2211⟩,⟨Z2899,Z7022,Z2899,Z2899⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z3880,Z7804,(R u80 (R u74 Z602 74) 80)⟩,⟨Z1530,(R (R Z5273 u36 36) u56 56),Z1530,Z1530⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨(R Z3101 u108 108),Z7131,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4250,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1737 u38 38),(R Z5769 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2570,(R (R Z6810 u21 21) u85 85),Z2570,Z2570⟩,⟨Z3258,Z7356,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R (R Z7576 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z1181,(R Z4559 u36 36),Z1181,Z1181⟩,⟨(R u101 Z1997 101),Z6070,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u22 Z2771 22),(R Z6958 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u72 Z386 72),Z3747,Z7664,(R u72 Z386 72)⟩,⟨(R u27 Z1397 27),(R Z4714 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2242 44),(R (R Z6406 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2934 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z4086,Z7846,Z671⟩,⟨(R u27 Z1559 27),(R Z5386 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,(R (R Z6718 u21 21) u85 85),Z2429,Z2429⟩,⟨(R u121 Z3144 121),Z7158,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4298 u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1812,Z5799,Z1812,Z1812⟩,⟨Z2615,Z6833,Z2615,Z2615⟩,⟨(R Z3285 u56 56),Z7386,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3564,(R (R Z7594 u21 21) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4583 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u72 Z2055 72),Z6130,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2821,Z6976,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3789,Z7699,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1429 91),Z5026,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R (R Z6436 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2954 57),(R Z7089 u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4150 u36 36),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u91 Z1598 91),(R Z5532 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2452 44),Z6739,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3192,(R Z7308 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z973 91),Z4416,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1867,(R Z5857 u56 56),Z1867,Z1867⟩,⟨Z2647,Z6871,Z2647,Z2647⟩,⟨Z3304,(R Z7503 u82 82),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7618 u21 21) u85 85),Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4628,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2128 44),(R (R (R Z6349 u21 21) u82 82) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2855,Z6998,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z522 27),Z3833,Z7756,(R u27 Z522 27)⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨Z2367,Z6473,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7107,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4186,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1648 80),(R Z5648 u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2511,(R (R (R Z6793 u21 21) u82 82) u85 85),Z2511,Z2511⟩,⟨Z3208,(R (R Z7329 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z1009,Z4472,Z1009,Z1009⟩,⟨(R u101 Z1897 101),(R (R Z5980 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2680,Z6892,Z2680,Z2680⟩,⟨Z3327,(R Z7529 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3401,(R Z7560 u82 82),(R u1 Z18 1)⟩,⟨(R u22 Z1113 22),(R Z4538 u56 56),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1962 37),(R (R Z6051 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2712 37),Z6931,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z318,Z3670,Z7648,Z318⟩,⟨(R u91 Z1383 91),Z4684,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2220 u108 108),(R Z6390 u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2903,Z7026,Z2903,Z2903⟩⟩,⟨⟨Z618,Z3886,Z7808,Z618⟩,⟨Z1539,Z5345,Z1539,Z1539⟩,⟨Z2407,Z6620,Z2407,Z2407⟩,⟨(R u57 Z3106 57),Z7136,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4272,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1759,(R Z5773 u36 36),Z1759,Z1759⟩,⟨Z2581,(R (R Z6815 u21 21) u85 85),Z2581,Z2581⟩,⟨Z3263,Z7367,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R (R Z7580 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z1194,(R Z4564 u36 36),Z1194,Z1194⟩,⟨Z2009,Z6082,Z2009,Z2009⟩,⟨Z2790,(R (R Z6962 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z392 72),Z3756,Z7675,(R u72 Z392 72)⟩,⟨(R u27 Z1401 27),Z4722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,(R (R Z6412 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u121 Z2940 121),Z7059,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z691,Z4096,Z691,Z691⟩,⟨(R u27 Z1570 27),Z5394,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,Z6722,Z2433,Z2433⟩,⟨Z3160,Z7162,Z3160,Z3160⟩⟩,⟨⟨(R u22 Z894 22),Z4308,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1817,Z5822,Z1817,Z1817⟩,⟨Z2621,Z6842,Z2621,Z2621⟩,⟨Z3291,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R (R Z7599 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R u72 Z1237 72),Z4592,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u57 Z2067 57),Z6150,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2830 u56 56),Z6980,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z498 74),Z3794,Z7724,(R u74 Z498 74)⟩,⟨(R Z1469 u21 21),Z5039,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2336,(R (R Z6441 u21 21) u85 85),Z2336,Z2336⟩,⟨(R u121 Z2974 121),(R Z7094 u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4156,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1627 u16 16),(R (R Z5547 u36 36) u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2465 80),Z6744,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3196,(R Z7312 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z982 91),(R Z4432 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R Z5870 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2662,Z6876,Z2662,Z2662⟩,⟨Z3309,(R Z7509 u82 82),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3632,(R (R Z7622 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z4644,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2152 74),(R Z6355 u82 82),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2886,Z7003,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z541 91),Z3841,Z7761,(R u91 Z541 91)⟩,⟨(R u22 Z1509 22),(R Z5156 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2374,Z6494,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7112,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4210,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5710 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2529 121),(R Z6797 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,Z7335,Z3219,Z3219⟩⟩,⟨⟨Z1025,Z4490,Z1025,Z1025⟩,⟨(R u101 Z1902 101),Z5993,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2685,Z6897,Z2685,Z2685⟩,⟨Z3351,(R Z7534 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R (R Z7567 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1148,Z4544,Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z6059,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2732 101),(R Z6949 u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3692,Z7654,(R Z324 u8 8)⟩,⟨(R u91 Z1388 91),Z4692,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2226 44),(R Z6395 u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2909,Z7030,Z2909,Z2909⟩⟩,⟨⟨Z640,(R Z3935 u36 36),Z7812,Z640⟩,⟨(R Z1548 u86 86),(R Z5376 u36 36),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2415,Z6690,Z2415,Z2415⟩,⟨(R u57 Z3118 57),Z7141,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4278,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1763,(R (R Z5779 u36 36) u56 56),Z1763,Z1763⟩,⟨(R Z2590 u82 82),Z6820,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3268,Z7372,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R (R Z7585 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R Z1198 u85 85),(R Z4571 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6095,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2801 u86 86),(R (R Z6967 u21 21) u85 85),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3764,Z7680,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),(R (R Z6418 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2945 121),Z7066,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z4108 u56 56),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u91 Z1584 91),Z5400,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z6727,Z2437,Z2437⟩,⟨Z3174,Z7166,Z3174,Z3174⟩⟩,⟨⟨Z907,(R Z4382 u36 36),Z907,Z907⟩,⟨Z1850,Z5840,Z1850,Z1850⟩,⟨Z2630,Z6851,Z2630,Z2630⟩,⟨Z3295,(R (R (R Z7493 u21 21) u82 82) u85 85),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R (R Z7603 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1254,Z4600,Z1254,Z1254⟩,⟨(R u121 Z2096 121),Z6162,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2839,Z6986,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z506 74),Z3809,Z7740,(R u74 Z506 74)⟩,⟨(R Z1494 u85 85),Z5081,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2345,Z6456,Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4164,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1631 u16 16),Z5569,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2475,(R Z6765 u82 82),Z2475,Z2475⟩,⟨Z3200,(R Z7319 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z999,Z4446,Z999,Z999⟩,⟨(R u101 Z1889 101),Z5954,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6882,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3313,(R Z7516 u82 82),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z191,Z3639,(R (R Z7627 u21 21) u85 85),Z191⟩,⟨(R Z1355 u82 82),(R Z4658 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u74 Z2163 74),(R Z6361 u82 82),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2890,Z7007,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z558 91),Z3860,Z7773,(R u91 Z558 91)⟩,⟨(R u22 Z1514 22),Z5176,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2379,Z6538,Z2379,Z2379⟩,⟨(R u44 Z3069 44),Z7116,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 Z758 80),Z4226,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5734 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2544,(R Z6802 u82 82),Z2544,Z2544⟩,⟨Z3234,Z7340,Z3234,Z3234⟩⟩,⟨⟨(R Z1037 u82 82),Z4504,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1933 101),Z6014,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2689,(R Z6918 u82 82),Z2689,Z2689⟩,⟨Z3359,(R Z7540 u82 82),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R Z7545 u82 82),(R u1 Z7 1)⟩,⟨(R u22 Z1106 22),Z4520,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1939 101),Z6030,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2694,Z6923,Z2694,Z2694⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3647,Z7637,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1376 27),Z4668,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u44 Z2177 44),(R Z6370 u82 82),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2896,Z7013,Z2896,Z2896⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z3874,Z7788,(R u80 (R u74 Z592 74) 80)⟩,⟨Z1519,Z5191,Z1519,Z1519⟩,⟨Z2392,Z6564,Z2392,Z2392⟩,⟨Z3096,Z7126,Z3096,Z3096⟩⟩,⟨⟨Z770,Z4242,Z770,Z770⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5757 u36 36) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2560,(R (R Z6807 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3247,Z7351,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,(R (R Z7573 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z1168,(R Z4555 u36 36),Z1168,Z1168⟩,⟨(R u101 Z1987 101),Z6066,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2758,(R Z6955 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3742,Z7661,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1393 91),(R Z4710 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2235 44),(R (R Z6403 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2931 121),Z7035,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4080,Z7837,Z668⟩,⟨Z1553,(R Z5381 u36 36),Z1553,Z1553⟩,⟨Z2424,Z6713,Z2424,Z2424⟩,⟨(R u121 Z3138 121),Z7147,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4290,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1791,(R Z5787 u36 36),Z1791,Z1791⟩,⟨Z2597,Z6826,Z2597,Z2597⟩,⟨Z3277,Z7383,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R (R Z7591 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R u22 Z1203 22),(R (R Z4576 u36 36) u56 56),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u72 Z2046 72),(R (R Z6118 u21 21) u85 85),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2806,Z6972,Z2806,Z2806⟩⟩,⟨⟨(R Z429 u10 10),Z3784,Z7691,(R Z429 u10 10)⟩,⟨(R u91 Z1426 91),(R Z5018 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),(R (R Z6433 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2951 57),(R Z7085 u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4128,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1592 91),(R Z5412 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2446 44),(R (R Z6735 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3186,Z7171,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z964 91),(R Z4406 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1863,Z5850,Z1863,Z1863⟩,⟨Z2644,Z6860,Z2644,Z2644⟩,⟨Z3301,(R (R (R Z7499 u21 21) u82 82) u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R Z7609 u21 21) u85 85),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4616,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,Z6245,Z2117,Z2117⟩,⟨Z2850,Z6995,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z511 74),Z3823,Z7746,(R u74 Z511 74)⟩,⟨Z1500,Z5115,Z1500,Z1500⟩,⟨(R Z2354 u38 38),Z6463,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2998,(R (R Z7104 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z739,Z4180,Z739,Z739⟩,⟨(R u80 Z1644 80),(R Z5604 u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2490 57),Z6773,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3205,(R (R Z7324 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z1005,Z4464,Z1005,Z1005⟩,⟨(R u101 Z1894 101),(R Z5975 u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2677,Z6889,Z2677,Z2677⟩,⟨Z3319,(R Z7525 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3386,(R Z7556 u82 82),(R u1 Z11 1)⟩,⟨(R u22 Z1110 22),Z4531,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1959 37),(R Z6048 u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2699,Z6928,Z2699,Z2699⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3663,Z7644,(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R Z4678 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2214,(R Z6380 u82 82),Z2214,Z2214⟩,⟨Z2900,Z7023,Z2900,Z2900⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z3881,Z7805,(R u80 (R u74 Z603 74) 80)⟩,⟨Z1532,(R Z5294 u56 56),Z1532,Z1532⟩,⟨Z2403,Z6598,Z2403,Z2403⟩,⟨(R Z3102 u108 108),Z7132,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z809 80),Z4260,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1752,(R (R Z5770 u36 36) u56 56),Z1752,Z1752⟩,⟨Z2573,(R (R Z6812 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3259,Z7362,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z7577 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1183,(R Z4560 u36 36),Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z6072,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6959 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3749,Z7665,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u27 Z1398 27),(R Z4716 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6407 u21 21) u85 85),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2936 121),Z7056,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z679,Z4088,Z7847,Z679⟩,⟨(R u27 Z1560 27),Z5387,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨(R u121 Z3149 121),Z7159,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u22 Z884 22),(R Z4300 u56 56),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1813,(R Z5813 u56 56),Z1813,Z1813⟩,⟨Z2616,Z6836,Z2616,Z2616⟩,⟨(R Z3288 u56 56),Z7387,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R (R Z7595 u21 21) u85 85),Z88⟩,⟨Z1232,(R Z4584 u36 36),Z1232,Z1232⟩,⟨(R u72 Z2056 72),Z6132,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2824,Z6977,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3791,Z7703,(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),Z5029,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,(R (R Z6437 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u57 Z2955 57),(R Z7090 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4151 u36 36),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨(R Z2459 u16 16),Z6740,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3193,(R Z7309 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z977 91),Z4420,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1868 u108 108),Z5861,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2649,Z6872,Z2649,Z2649⟩,⟨Z3306,(R Z7504 u82 82),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3618,(R (R Z7619 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨Z1307,Z4632,Z1307,Z1307⟩,⟨(R u44 Z2131 44),(R (R (R Z6350 u21 21) u82 82) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2856,Z6999,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z524 27),Z3835,Z7757,(R u27 Z524 27)⟩,⟨(R u22 Z1505 22),(R Z5134 u56 56),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2368,Z6476,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7108,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4188,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1651 80),(R Z5659 u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2516 121),(R Z6794 u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3210,Z7332,Z3210,Z3210⟩⟩,⟨⟨Z1011,(R Z4476 u36 36),Z1011,Z1011⟩,⟨(R u101 Z1898 101),Z5982,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2681,Z6893,Z2681,Z2681⟩,⟨Z3337,(R Z7530 u82 82),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3403,(R Z7564 u82 82),(R u65 Z19 65)⟩,⟨(R u22 Z1114 22),(R Z4540 u56 56),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u37 Z1969 37),(R (R Z6052 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R (R (R Z6946 u21 21) u82 82) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3689,Z7649,(R Z321 u8 8)⟩,⟨(R u91 Z1384 91),Z4686,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2221 u108 108),(R Z6391 u82 82),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2905,Z7027,Z2905,Z2905⟩⟩,⟨⟨Z619,Z3887,Z7809,Z619⟩,⟨Z1542,Z5366,Z1542,Z1542⟩,⟨Z2409,Z6628,Z2409,Z2409⟩,⟨(R u57 Z3110 57),Z7137,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4274 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1760,(R Z5774 u36 36),Z1760,Z1760⟩,⟨Z2584,(R (R Z6816 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3264,Z7368,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3512,(R (R Z7582 u21 21) u85 85),Z35⟩,⟨(R Z1195 u85 85),(R Z4566 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2011,Z6084,Z2011,Z2011⟩,⟨Z2793,(R (R Z6963 u21 21) u85 85),Z2793,Z2793⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3757,Z7676,(R u80 (R u72 Z393 72) 80)⟩,⟨(R u27 Z1402 27),Z4724,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2278 37),(R (R Z6413 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),Z7060,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4098,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u27 Z1571 27),Z5397,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,Z6723,Z2434,Z2434⟩,⟨Z3166,Z7163,Z3166,Z3166⟩⟩,⟨⟨(R u22 Z896 22),Z4312,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1845,(R Z5824 u56 56),Z1845,Z1845⟩,⟨Z2623,Z6845,Z2623,Z2623⟩,⟨Z3292,(R (R (R Z7490 u21 21) u82 82) u85 85),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R (R Z7600 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u72 Z1246 72),Z4594,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u57 Z2074 57),Z6152,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2831 u56 56),Z6981,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 Z499 74),Z3799,Z7733,(R u74 Z499 74)⟩,⟨Z1470,(R Z5052 u56 56),Z1470,Z1470⟩,⟨Z2339,(R (R Z6443 u21 21) u85 85),Z2339,Z2339⟩,⟨(R u121 Z2975 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4158,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1628,(R Z5555 u56 56),Z1628,Z1628⟩,⟨Z2469,Z6745,Z2469,Z2469⟩,⟨Z3197,(R Z7314 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z985,Z4436,Z985,Z985⟩,⟨(R u37 Z1880 37),(R Z5871 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6877,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3310,(R Z7510 u82 82),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3633,(R (R Z7623 u21 21) u85 85),(R u72 Z184 72)⟩,⟨(R Z1331 u10 10),Z4650,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2160,(R Z6356 u82 82),Z2160,Z2160⟩,⟨Z2887,Z7004,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z548 91),Z3854,Z7762,(R u91 Z548 91)⟩,⟨Z1510,(R Z5168 u56 56),Z1510,Z1510⟩,⟨Z2376,Z6496,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7113,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4212,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5713 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2532 121),(R Z6798 u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3220,Z7337,Z3220,Z3220⟩⟩,⟨⟨Z1033,Z4496,Z1033,Z1033⟩,⟨(R u101 Z1903 101),Z5994,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2686,Z6898,Z2686,Z2686⟩,⟨Z3352,(R Z7536 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R (R Z7568 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z1154,Z4546,Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z6061,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2734 101),(R Z6950 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z326,Z3694,Z7655,Z326⟩,⟨(R u91 Z1389 91),(R Z4696 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2227 44),(R Z6398 u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2910,Z7031,Z2910,Z2910⟩⟩,⟨⟨Z643,Z4050,Z7833,Z643⟩,⟨Z1549,(R Z5377 u36 36),Z1549,Z1549⟩,⟨Z2416,Z6691,Z2416,Z2416⟩,⟨(R u57 Z3123 57),Z7142,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z819 80),Z4280,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1765,(R Z5780 u36 36),Z1765,Z1765⟩,⟨(R Z2591 u82 82),Z6821,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3270,Z7373,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R (R Z7586 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z1199,(R Z4572 u36 36),Z1199,Z1199⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6096,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2802 u86 86),(R (R Z6968 u21 21) u85 85),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3767,Z7682,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1422 91),Z4732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),(R (R Z6420 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2946,Z7067,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z700 80),Z4110,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1585 91),Z5401,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z6728,Z2438,Z2438⟩,⟨Z3178,Z7167,Z3178,Z3178⟩⟩,⟨⟨Z936,(R Z4384 u36 36),Z936,Z936⟩,⟨Z1854,(R Z5843 u56 56),Z1854,Z1854⟩,⟨Z2632,Z6852,Z2632,Z2632⟩,⟨Z3296,(R (R (R Z7495 u21 21) u82 82) u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R (R Z7604 u21 21) u85 85),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4604,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),Z6168,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2840,Z6988,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z507 74),Z3811,Z7742,(R u74 Z507 74)⟩,⟨(R Z1495 u85 85),(R Z5084 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2348,Z6458,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z717,Z4166,Z717,Z717⟩,⟨(R Z1632 u16 16),(R Z5582 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u80 Z2476 80),(R (R Z6766 u21 21) u85 85),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3201,(R (R Z7320 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z1001,Z4448,Z1001,Z1001⟩,⟨(R u101 Z1890 101),Z5955,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6883,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3314,(R Z7519 u82 82),Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z194,Z3641,(R (R Z7628 u21 21) u85 85),Z194⟩,⟨(R u27 Z1365 27),(R Z4659 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2164 u108 108),(R Z6362 u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2891,Z7008,Z2891,Z2891⟩⟩,⟨⟨Z565,Z3861,Z7774,Z565⟩,⟨(R u22 Z1515 22),Z5177,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2380,Z6550,Z2380,Z2380⟩,⟨(R u44 Z3072 44),Z7118,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z759 80),Z4228,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5735,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2553,(R Z6803 u82 82),Z2553,Z2553⟩,⟨Z3239,Z7341,Z3239,Z3239⟩⟩,⟨⟨(R Z1038 u82 82),Z4506,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1934 101),Z6016,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2690,(R (R Z6919 u21 21) u85 85),Z2690,Z2690⟩,⟨Z3372,(R Z7541 u82 82),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37479 ok37479)
