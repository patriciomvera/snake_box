import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s40892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887647) (lf 9445804931310846591046) (lf 57349)) (node (lf 7010483411371519295630) (lf 123158390063162) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751532957909018) (lf 1080987068354396218) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307766132901) (lf 8707556834106585333772) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 221195) (lf 3211535) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 6641539518842936737816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119008) (lf 9395658764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255299691) (lf 140747018862606) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 59926672416781) (lf 7896017197248293535772) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972559) (lf 16577511494) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 127553684439066) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 1144021517937393688) (lf 1286173) (lf 1286173)) (node (lf 16174686381) (lf 8486529186987256873000) (lf 16174686381) (lf 16174686381)) (node (lf 1567320846287667228) (lf 666607517010395144) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16712114405) (lf 1071946878650286116) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204359) (lf 70927023743041) (lf 8707908159957497610334) (lf 1204359)) (node (lf 106113677910173) (lf 1026937276360065108) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362510365) (lf 9372081002112122585152) (lf 4362510365) (lf 4362510365)) (node (lf 128108608413863) (lf 122055186694156) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593105864873598986) (lf 3490079) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1384489) (lf 1008908581313396760) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 16577052686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792429613) (lf 9445777878926756741134) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3457381) (lf 10671562903) (lf 10671562903)) (node (lf 1433647) (lf 1026943870812586012) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 15839158380) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 9445723842328297963546) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6241394717) (lf 1026927928028200990) (lf 6241394717) (lf 6241394717)) (node (lf 7852171301) (lf 8855274919476792344620) (lf 7852171301) (lf 7852171301)) (node (lf 69825364451359) (lf 792708306576998408) (lf 69825364451359) (lf 69825364451359)) (node (lf 2023639) (lf 1044931877553176624) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11074084997) (lf 141304358904001) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 131956428636227) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 9372026978707803340900) (lf 4228341807) (lf 4228341807)) (node (lf 66527500754985) (lf 1152998479011381260) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 792721504878035080) (lf 3178801) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 128104447402121) (lf 6862900449926877265948) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 1071955127537877012) (lf 876635) (lf 876635)) (node (lf 9298240007368016167116) (lf 120956211920916) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226767) (lf 8855211861385427648542) (lf 12819226767) (lf 12819226767)) (node (lf 9076798001593970114710) (lf 120958292295760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347121) (lf 891800692518862880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 990879889489084564) (lf 1144021519011135528) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1466535) (lf 9298239971626505338924) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194654) (lf 8781541966586139164680) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598971) (lf 15972810832) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130211) (lf 1144046259834699888) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592305) (lf 891811141637423112) (lf 4362592305) (lf 4362592305)) (node (lf 132506789404841) (lf 720654011073822734) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3277117) (lf 1220629) (lf 1220629)) (node (lf 11745468579) (lf 9297915703657241051164) (lf 11745468579) (lf 11745468579)) (node (lf 129757137707148) (lf 16577232932) (lf 129757137707148) (lf 129757137707148)) (node (lf 110620845065368920025317422) (lf 1153002877057892372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590831888008332066826) (lf 3277185) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11215908654132681343016) (lf 7084324435803647606824) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087579) (lf 135805658841168) (lf 6376087579) (lf 6376087579)) (node (lf 2023635) (lf 8191147092427720228900) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550765582) (lf 1035935128356700206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3825541145) (lf 7822284277342989189172) (lf 3825541145) (lf 3825541145)) (node (lf 15772459235) (lf 8781289767206029213708) (lf 15772459235) (lf 15772459235)) (node (lf 141304224719069) (lf 140753461313646) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 90119) (lf 140203773386943) (lf 1071977664975962192) (lf 90119)) (node (lf 8191210140627843072142) (lf 954870336271843392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372998078618) (lf 1008923977160769600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1062977070778040484) (lf 720652911562194956) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1206988891270258698) (lf 3326223) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6912548903) (lf 6346436649659320827928) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 891811141905858572) (lf 1597507) (lf 1597507)) (node (lf 1941739) (lf 8560181040999756775438) (lf 1941739) (lf 1941739))) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234829) (lf 8855247889082935050268) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 2023504) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 891797393983979546) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129505521691) (lf 878304192388087836) (lf 51129505521691) (lf 51129505521691)) (node (lf 16174817457) (lf 9150620980841263448104) (lf 16174817457) (lf 16174817457)) (node (lf 139103322218709) (lf 693629114774667272) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549845) (lf 108863462883376) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 70926621089857) (lf 1597587) (lf 1597587)) (node (lf 15100813471) (lf 1135023667417153620) (lf 15100813471) (lf 15100813471)) (node (lf 8389140509) (lf 1080987070233444438) (lf 8389140509) (lf 8389140509)) (node (lf 9076870068535266394278) (lf 140746884644876) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13892968591) (lf 3277089) (lf 13892968591) (lf 13892968591)) (node (lf 26940786647049) (lf 1008911879848329240) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047094343) (lf 135799216144398) (lf 7047094343) (lf 7047094343)) (node (lf 13429788191944845590572) (lf 8117261028144852451348) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 3457383) (lf 14429642899) (lf 14429642899)) (node (lf 11142112670088899641358) (lf 1144037461124431900) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134154714497172) (lf 16577839214) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084153393) (lf 90170691190816) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6241361933) (lf 878300894658461736) (lf 6241361933) (lf 6241361933)) (node (lf 134702322458773) (lf 9150449846254446313516) (lf 134702322458773) (lf 134702322458773)) (node (lf 12913288357382577569822) (lf 9127460872) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141303956185273) (lf 8781650074967428808752) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 738671712145571973) (lf 141304224686305) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1859747) (lf 139653010710654) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 9372081028500401651824) (lf 12953575611) (lf 12953575611)) (node (lf 62129454227497) (lf 8781650055176219508748) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 96767761825928) (lf 3326257) (lf 96767761825928) (lf 96767761825928)) (node (lf 101716168319113) (lf 9150296715071022415900) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794253) (lf 891811142845382682) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 130851816718356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715631349909) (lf 3252619) (lf 101715631349909) (lf 101715631349909)) (node (lf 131404458745999) (lf 9297969747952281223198) (lf 131404458745999) (lf 131404458745999)) (node (lf 991319) (lf 122057803939920) (lf 991319) (lf 991319)) (node (lf 1153054011731804336) (lf 8781541979780278698016) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 9372080991117006307372) (lf 2023615) (lf 2023615)) (node (lf 141302345490653) (lf 1044909887320621064) (lf 141302345490653) (lf 141302345490653)) (node (lf 16846119099) (lf 129757136912476) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 5829873772398985314328) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575985) (lf 990890333439754248) (lf 8657575985) (lf 8657575985)) (node (lf 136904835899561) (lf 7305703364793423233038) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801187861) (lf 3375425) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550791331) (lf 7084324429206577840156) (lf 12550791331) (lf 12550791331)) (node (lf 7449747535) (lf 1071955128611618852) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 720660608143589402) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87421711769747) (lf 878297595049787416) (lf 87421711769747) (lf 87421711769747)) (node (lf 11216124835161333661736) (lf 7084360464600666636328) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832853147) (lf 1071977669606621276) (lf 14832853147) (lf 14832853147)) (node (lf 2056371) (lf 120957285662756) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326811) (lf 878304193998700596) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622761) (lf 9298023803242437673012) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975724) (lf 1071965570347958342) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 286739) (lf 9445881518900173848766) (lf 1071978764487606352) (lf 286739)) (node (lf 35736342749213) (lf 1035935129564659776) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389140539) (lf 1135030264285593664) (lf 8389140539) (lf 8389140539)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 3277077) (lf 11611119757) (lf 11611119757)) (node (lf 11342766215) (lf 7822194189957278826520) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 990890333708189708) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 990869989521752078) (lf 1925347) (lf 1925347))) (node (node (lf 7822230218758660702340) (lf 3211615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11611185293) (lf 8855274910680699322396) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 14898937907) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 8781541976481743814682) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946378253) (lf 123158389817372) (lf 1946378253) (lf 1946378253)) (node (lf 483379) (lf 1008901985585709100) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 7305631303900850290696) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443416757) (lf 127555160834096) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 872488965) (lf 141304359002361) (lf 872488965) (lf 872488965)) (node (lf 123705863938201) (lf 1035945575126450262) (lf 123705863938201) (lf 123705863938201)) (node (lf 8388976669) (lf 1135039062526099568) (lf 8388976669) (lf 8388976669)) (node (lf 62129454243941) (lf 8707754992490189996044) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879440525) (lf 3227941) (lf 11879440525) (lf 11879440525)) (node (lf 89464347826477860678582308) (lf 1080987066072694808) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047012361) (lf 12013699092) (lf 7047012361) (lf 7047012361)) (node (lf 132507057823949) (lf 90169885884436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7895918115861830975622) (lf 3260781) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819243183) (lf 9150666010240467468316) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 108863664291910) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107241) (lf 108862389141536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86322065875085) (lf 963877533915988008) (lf 86322065875085) (lf 86322065875085)) (node (lf 1098977826827436180) (lf 1008923975818592300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162911) (lf 129751499767816) (lf 123710025162911) (lf 123710025162911)) (node (lf 1121531563521933496) (lf 127556637229126) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543626759) (lf 141303956119745) (lf 1543626759) (lf 1543626759)) (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 806225706286743560) (lf 12819325103) (lf 12819325103)) (node (lf 8121098345) (lf 666610815545278478) (lf 8121098345) (lf 8121098345))) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 128105521225897) (lf 6641584557038233780252) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925327) (lf 1062947928685772826) (lf 1925327) (lf 1925327)) (node (lf 62129856929839) (lf 8707754996888236507156) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 720660063086346376) (lf 3187075) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737416622125) (lf 1035951070201561118) (lf 35737416622125) (lf 35737416622125)) (node (lf 696345) (lf 135805256138832) (lf 696345) (lf 696345)) (node (lf 111830139851395718072385586) (lf 1062937480238071840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165847) (lf 1080971124496269356) (lf 52229017165847) (lf 52229017165847)) (node (lf 9076653869361316282518) (lf 1035951071275302958) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140752589668572) (lf 8560289124092278980616) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889492573) (lf 129757271130206) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10268778631) (lf 3293449) (lf 10268778631) (lf 10268778631)) (node (lf 99517413499013) (lf 7084252369413516525592) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 1062947927477813256) (lf 141300197744817) (lf 141300197744817)) (node (lf 1080992019110461608) (lf 8781442890692871716878) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 83418980840616371454885892) (lf 3162443) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 128655344107682) (lf 8412490002516081475612) (lf 128655344107682) (lf 128655344107682)) (node (lf 5302181903) (lf 16577331248) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 96767358402586) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073885339) (lf 963877532842246168) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030849705) (lf 9297996775047603634216) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569883) (lf 76974940848136) (lf 14698569883) (lf 14698569883)) (node (lf 9224480056518695862450) (lf 130852890460196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365609119) (lf 1026927929504596020) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526425) (lf 9298185932829023305780) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418583777378) (lf 8559955859918876213260) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1153060609204256988) (lf 8781641079862801956934) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 1071986461069115472) (lf 1106053)) (node (lf 1297071879269629980) (lf 1135014321366990912) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 3959791645) (lf 9298239982621621616704) (lf 3959791645) (lf 3959791645)) (node (lf 131407277777123) (lf 8707655913298387664908) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1171471) (lf 3244315) (lf 1171471) (lf 1171471)) (node (lf 11745419399) (lf 1008905282778464280) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 806225706689396750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478821) (lf 1071934784022380558) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080579607) (lf 3514795) (lf 2080579607) (lf 2080579607)) (node (lf 130304007577765) (lf 8855301932278463594524) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995624981) (lf 15570722920) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129856716849) (lf 1044919782925271066) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830101) (lf 1135014318951071772) (lf 2214830101) (lf 2214830101)) (node (lf 1466531) (lf 1008905284120641580) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811278492) (lf 738665111048454152) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974951) (lf 8707755012281399296048) (lf 974951) (lf 974951)))) (node (node (node (lf 2483134469) (lf 141304358969585) (lf 2483134469) (lf 2483134469)) (node (lf 15100813465) (lf 1144031966183538774) (lf 15100813465) (lf 15100813465)) (node (lf 11658900732827557789724) (lf 8855473108646722584676) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 66528037642343) (lf 999876089399083020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805682313) (lf 3457321) (lf 10805682313) (lf 10805682313)) (node (lf 92919941079177) (lf 8855464059666025971736) (lf 92919941079177) (lf 92919941079177)) (node (lf 860169) (lf 990890334245060628) (lf 860169) (lf 860169)) (node (lf 132507057627309) (lf 8560081965106489327636) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2214797333) (lf 3211631) (lf 2214797333) (lf 2214797333)) (node (lf 131404458762415) (lf 6346436652957855711262) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951430) (lf 1112519963132674118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192074417) (lf 127554087092256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506840682645) (lf 1080956277062393896) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515687) (lf 1135030262943416364) (lf 1515687) (lf 1515687)) (node (lf 140202699612319) (lf 8117459179931387346952) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523833435) (lf 14764703824) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 10134560903) (lf 9482770506747171569856) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 1135033563021803622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9127223304) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 8559982882616152113166) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3522871) (lf 14161191059) (lf 14161191059)) (node (lf 8560118009301034123428) (lf 1008898685977034780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398220994) (lf 98417028759584) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826438324271) (lf 999880487445594132) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 828750302635262088) (lf 3383707) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35737416605737) (lf 9298239963929923944478) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 135805524607056) (lf 6376104027) (lf 6376104027)) (node (lf 2007251) (lf 8560289137286418513952) (lf 2007251) (lf 2007251))) (node (node (lf 52228882915343) (lf 878300895061114926) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 1008908583192444980) (lf 8120639541) (lf 8120639541)) (node (lf 140752589652128) (lf 7305550241306580729868) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224768237) (lf 130857453863016) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11342651529) (lf 3260685) (lf 11342651529) (lf 11342651529)) (node (lf 6641602578041397330052) (lf 8855139800492854706200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 666609718650896396) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 122055320911886) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 3178833) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941055082509) (lf 7084333436405832597532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1044933531652653104) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 108861986488346) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981871590655615122) (lf 1035935126880305176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751766697) (lf 1035951070872649768) (lf 106114751766697) (lf 106114751766697)) (node (lf 1567320846287716436) (lf 639585919246123016) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8389566565) (lf 8707755005684329529380) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 1135014320561684532) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622809) (lf 1008911882130030650) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132963) (lf 7305604284502109274124) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634747966) (lf 8781650087062056714310) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 999920069864292432) (lf 155653)) (node (lf 8191075032088930599054) (lf 1116999922454822970) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 1117015865373425722) (lf 12819325083) (lf 12819325083)) (node (lf 134705812644005) (lf 9445426597056309575692) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1155085) (lf 3244303) (lf 1155085) (lf 1155085)) (node (lf 8412526040113757855876) (lf 6862900447727854010392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231053472) (lf 12013633548) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040960235) (lf 891790796914212878) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3178845) (lf 99516071190661) (lf 99516071190661)) (node (lf 3020201997) (lf 1008905283046899740) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 655411) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 129752707727386) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236565) (lf 774704902311346204) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953460905) (lf 8855464068462118993960) (lf 12953460905) (lf 12953460905)) (node (lf 139103053766869) (lf 6051225685288554807304) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114389) (lf 1153011673150914596) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335431) (lf 70926889590897) (lf 9445777922907221852254) (lf 1335431)) (node (lf 10805829785) (lf 1035944475614822484) (lf 10805829785) (lf 10805829785)) (node (lf 8389140533) (lf 1008923978502946900) (lf 8389140533) (lf 8389140533)) (node (lf 131407143526599) (lf 127552744914956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11745222791) (lf 3178785) (lf 11745222791) (lf 11745222791)) (node (lf 26940786663461) (lf 8412553050711841521688) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 891811142040076302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 84672327663636) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893319) (lf 3539301) (lf 10268893319) (lf 10268893319)) (node (lf 61026184060967) (lf 1035951070067343388) (lf 61026184060967) (lf 61026184060967)) (node (lf 134155184283858) (lf 15838666860) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186161) (lf 8560289133987883630618) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946329101) (lf 1080950779504255006) (lf 1946329101) (lf 1946329101)) (node (lf 93091568007182266614972436) (lf 9297996777246626889772) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825364418591) (lf 8191147077034557440008) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034793) (lf 1062946276331094064) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 10000375941) (lf 141304358772929) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 131956429316208) (lf 1351843) (lf 1351843)) (node (lf 4228341791) (lf 9150666050922397696102) (lf 4228341791) (lf 4228341791)) (node (lf 7047274537) (lf 9445723834631716569100) (lf 7047274537) (lf 7047274537))) (node (node (lf 87970460827784) (lf 3211569) (lf 87970460827784) (lf 87970460827784)) (node (lf 101716705222821) (lf 7822131141761518780444) (lf 101716705222821) (lf 101716705222821)) (node (lf 12175328519692063621130) (lf 806234503587856410) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368016167084) (lf 122055723565076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040583343) (lf 1008905283181117470) (lf 16040583343) (lf 16040583343)) (node (lf 712789) (lf 120954265763920) (lf 712789) (lf 712789)) (node (lf 141303419314353) (lf 8117459193125526880288) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 990879889489084556) (lf 878297596391964716) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1466519) (lf 9372026947921477763116) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 9445624753240890982408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816747) (lf 17180917840) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499043) (lf 1135043458626453624) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362543153) (lf 98415418146824) (lf 4362543153) (lf 4362543153)) (node (lf 136904835915945) (lf 90169483231246) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3309885) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550791341) (lf 6420241642551826022428) (lf 12550791341) (lf 12550791341)) (node (lf 1695823) (lf 891811143516471332) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 8707908119275567382548) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590957989897477251082) (lf 3309953) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 91882494649641645491191848) (lf 1008900885805629480) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967087323) (lf 140746078945331) (lf 14967087323) (lf 14967087323)) (node (lf 2023603) (lf 8707655926492527198244) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615255) (lf 1080971124630487086) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 1008911881727377460) (lf 8120639529) (lf 8120639529)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 141304224653533) (lf 990900775847329862) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155655) (lf 9445881521099734106334) (lf 1153042459476590672) (lf 155655)) (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362559541) (lf 9298122889031309770816) (lf 4362559541) (lf 4362559541)) (node (lf 1099005867797004452) (lf 90169349013516) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9887652997285959254020) (lf 3178773) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6912598055) (lf 1008898685708599320) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 1112497969007476748) (lf 581699) (lf 581699)) (node (lf 16040943843) (lf 8707754993589701623822) (lf 16040943843) (lf 16040943843))) (node (node (lf 6641530511650192507012) (lf 3293533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 9297969746852769595420) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 14764703795) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946257) (lf 8191246166121964421146) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944730714125) (lf 878307490923020316) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855301943827497320616) (lf 9150666016837537234984) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123709890928797) (lf 8191047997842755108872) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549813) (lf 11811815472) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597603) (lf 14167680482238421467248) (lf 1597603) (lf 1597603)) (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 3557138461) (lf 1117015867252473942) (lf 3557138461) (lf 3557138461)) (node (lf 9076843046387410583718) (lf 891789697402585100) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 927837191354310790) (lf 3293473) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 57727649128485) (lf 1008922874964770840) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436399625) (lf 1044933529370951694) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314358828) (lf 87970862596116) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671546503) (lf 3539303) (lf 10671546503) (lf 10671546503)) (node (lf 11142328850567662002214) (lf 8855464061865049227292) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134155184283796) (lf 17180917811) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129454063665) (lf 738678305187987488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223397525) (lf 878304193193394216) (lf 88521223397525) (lf 88521223397525)) (node (lf 828761849185206420) (lf 9298023798844391161900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12913288357382309134366) (lf 120955406614536) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 1153058410315284712) (lf 13288210502) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1105927) (lf 141304224686273) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 1035953271707844708) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9372081032898448162936) (lf 12953575599) (lf 12953575599)) (node (lf 8121032805) (lf 9445777877827245113356) (lf 8121032805) (lf 8121032805))) (node (node (lf 96767761809544) (lf 3424565) (lf 96767761809544) (lf 96767761809544)) (node (lf 128105521160357) (lf 9297870667660967264284) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925325) (lf 1112497969947000858) (lf 1925325) (lf 1925325)) (node (lf 9298240007367613317292) (lf 140747421515796) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101715094446217) (lf 3375481) (lf 101715094446217) (lf 101715094446217)) (node (lf 8781505959783715618958) (lf 8855274911780210950174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 712729) (lf 122053777408080) (lf 712729) (lf 712729)) (node (lf 1153054011597586608) (lf 9445624766435030515744) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 18144022454287) (lf 1035935128222482476) (lf 18144022454287) (lf 18144022454287)) (node (lf 1368215) (lf 8486313017503677579310) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 1062924286098538504) (lf 123710025212065) (lf 123710025212065)) (node (lf 9372081034554964132026) (lf 130856648556636) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 6198808653873847435288) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575969) (lf 999897532694511624) (lf 8657575969) (lf 8657575969)) (node (lf 136905372803241) (lf 792711605111881742) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102266259734690) (lf 7822194192156302082076) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465167) (lf 11811577904) (lf 5436465167) (lf 5436465167)) (node (lf 132507192090799) (lf 90170288537626) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008792731) (lf 878304192119652376) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879702701) (lf 1008905283852206120) (lf 11879702701) (lf 11879702701)) (node (lf 14967070931) (lf 1044957171353976926) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 122056797306916) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326807) (lf 878307492533633076) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622745) (lf 1080987067951743028) (lf 12416622745) (lf 12416622745)) (node (lf 59930162520101) (lf 7305577262904345001996) (lf 59930162520101) (lf 59930162520101)) (node (lf 1153060609606975708) (lf 8191345269503022563398) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 1153043558988234832) (lf 548883)) (node (lf 10625612834976808796184) (lf 1080969471201927232) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 3959857197) (lf 1144037463540351040) (lf 3959857197) (lf 3959857197)) (node (lf 61029942616135) (lf 96766418878476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13758603405) (lf 3293461) (lf 13758603405) (lf 13758603405)) (node (lf 15503532199) (lf 1008900884731887640) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 999897532962947084) (lf 1630279) (lf 1630279)) (node (lf 2056427) (lf 999877188910710798) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 3277151) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 7822284264148849655836) (lf 15906218149) (lf 15906218149)) (node (lf 14698569875) (lf 14899634270) (lf 14698569875) (lf 14698569875)) (node (lf 62129856913457) (lf 9445624763136495632410) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 51129237069837) (lf 1080949679992627228) (lf 51129237069837) (lf 51129237069837)) (node (lf 417811) (lf 6862999537914772619308) (lf 417811) (lf 417811)) (node (lf 9298167940976811344076) (lf 720650712538939400) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9298276040562678857908) (lf 129754184122416) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1409359877) (lf 141304359002353) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 1080981571400237142) (lf 12953329821) (lf 12953329821)) (node (lf 11658630516849915559964) (lf 1144046261780856944) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 66527500755045) (lf 8781541968785162420236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805698697) (lf 3260709) (lf 10805698697) (lf 10805698697)) (node (lf 89464347826474012186542088) (lf 1117015863091724312) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 860241) (lf 16577101844) (lf 860241) (lf 860241)) (node (lf 132507057823917) (lf 738671708118220820) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 11879702671) (lf 9298239962830412316700) (lf 11879702671) (lf 11879702671)) (node (lf 122609976631447) (lf 135802974240838) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419363565) (lf 10738073632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506572230805) (lf 123158389915688) (lf 121506572230805) (lf 121506572230805)) (node (lf 93696104730989123072213014) (lf 8855401020266358947884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315186360) (lf 129755660517446) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2617368583) (lf 141303419248833) (lf 2617368583) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 1144039662764933220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 806229004821676040) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 84671925010446) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570256915) (lf 3424567) (lf 5570256915) (lf 5570256915)) (node (lf 128104984289417) (lf 6862945485923151052828) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 10737836064) (lf 1794243) (lf 1794243)) (node (lf 69826572574823) (lf 8781541973183208931348) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 828750302635278484) (lf 3219847) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737416622121) (lf 1080987066475347998) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 129749620490291) (lf 8120868889) (lf 8120868889)) (node (lf 2023669) (lf 1071944679627030560) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165839) (lf 1116999921515298860) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515577) (lf 1080987067549089838) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 6051171644292049518604) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067565) (lf 130856782774366) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 11342520455) (lf 3178765) (lf 11342520455) (lf 11342520455)) (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 1071955126732570632) (lf 141300197744801) (lf 141300197744801)) (node (lf 1117020816129425576) (lf 108861181181966) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840616371656237060) (lf 3195211) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 128655344124066) (lf 8855211860285916020764) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449862223) (lf 891811144321777712) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 792718202181648410) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008776339) (lf 123155503407128) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953460911) (lf 1008911880922071080) (lf 12953460911) (lf 12953460911)) (node (lf 16846119067) (lf 7305541231908302716936) (lf 16846119067) (lf 16846119067)) (node (lf 8389599349) (lf 140748495257636) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 1035935128759353396) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711688377) (lf 9150620987438333214772) (lf 16711688377) (lf 16711688377)) (node (lf 13134568226422340206628) (lf 8707529812508821061644) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 2089087) (lf 9445723866517553774662) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 1153051255569743952) (lf 1204357)) (node (lf 1297071879269629976) (lf 1144021520621748288) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8389091373) (lf 9372026958916594040896) (lf 8389091373) (lf 8389091373)) (node (lf 128108608643271) (lf 108861046964236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9961448981879698046982) (lf 3277083) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15503581351) (lf 8412526029114077249560) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 806241099852414990) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930661) (lf 1152999578523009038) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080563219) (lf 3375461) (lf 2080563219) (lf 2080563219)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852499029) (lf 15570231400) (lf 7852499029) (lf 7852499029)) (node (lf 70926084186217) (lf 1062934181703188506) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 51129505521685) (lf 1144021518205829148) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466515) (lf 8855247897879028072492) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 8191093033839028895752) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2040055) (lf 8781541988576371720240) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483200005) (lf 141304358969569) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 125359359549540) (lf 15101075617) (lf 15101075617)) (node (lf 11658900736126092673052) (lf 9150621013826612281444) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 7584161895) (lf 1044912086343876620) (lf 7584161895) (lf 7584161895))) (node (node (lf 11879424137) (lf 3522857) (lf 11879424137) (lf 11879424137)) (node (lf 128104447402149) (lf 9372026936926361485336) (lf 128104447402149) (lf 128104447402149)) (node (lf 745551) (lf 999897533499818004) (lf 745551) (lf 745551)) (node (lf 139104127590605) (lf 8707655917696434176020) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677893641) (lf 3285391) (lf 1677893641) (lf 1677893641)) (node (lf 131403519221903) (lf 6641602572536254922782) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951382) (lf 1153030368271532102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363505) (lf 129753110380576) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506840682637) (lf 1080971124227833896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515671) (lf 1144037462198173740) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 8191246156226359771144) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833147) (lf 14898937936) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208302727) (lf 9482770506746634698944) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608580) (lf 1144040762276560998) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 12013600776) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 8707556835206096961550) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 8560081976655523119240) (lf 8486258964412544385052) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906611405) (lf 135800424103968) (lf 15906611405) (lf 15906611405)) (node (lf 69826438291503) (lf 1044916484390387732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 62125695672361) (lf 9372026940224896368670) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869851) (lf 130849266335795) (lf 6241869851) (lf 6241869851)) (node (lf 2007219) (lf 96768029491236) (lf 2007219) (lf 2007219))) (node (node (lf 52228882882575) (lf 878307492130979886) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543145) (lf 8412553066105004310580) (lf 4362543145) (lf 4362543145)) (node (lf 1859683) (lf 639588118269378572) (lf 1859683) (lf 1859683)) (node (lf 141304224768221) (lf 140753058660456) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 756688309476966532) (lf 3293453) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526040113757855906) (lf 9297861658262689251352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 806229005090111500) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (node (lf 59926672416805) (lf 6862999529118679597084) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 13288128563) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 10335420442) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981886983952629915) (lf 1080971123154092056) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11879686313) (lf 1080987067146436648) (lf 11879686313) (lf 11879686313)) (node (lf 1567303803656110108) (lf 8781289765007005958152) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 7852564565) (lf 990882084149657636) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592731) (lf 1144021519816441908) (lf 122608365592731) (lf 122608365592731)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 128108474425509) (lf 693631313797922828) (lf 128108474425509) (lf 128108474425509)) (node (lf 115457138711704186634616894) (lf 8707908146763358076998) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 1044956066809086032) (lf 286725)) (node (lf 8191210140627843104918) (lf 1135014320964337722) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001528610971) (lf 8855464078357723643962) (lf 138001528610971) (lf 138001528610971)) (node (lf 134706081079461) (lf 87970325725196) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1206980094170578948) (lf 3260687) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1368103) (lf 8412426949922274918424) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 9396215820) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726115) (lf 8117459183229922230286) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108257235077) (lf 3195229) (lf 117108257235077) (lf 117108257235077)) (node (lf 7315234853) (lf 8412526031313100505116) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 1466448) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 878297595318222876) (lf 18143888236557) (lf 18143888236557)) (node (lf 132504104607913) (lf 9150611973642008690728) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510733455517) (lf 84671522357256) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712114357) (lf 8560289139485441769508) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597575) (lf 70926889590849) (lf 8781713156148537688168) (lf 1597575)) (node (lf 123705863954585) (lf 1080980471888609364) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362444829) (lf 1080987070099226708) (lf 4362444829) (lf 4362444829)) (node (lf 131407143297191) (lf 129751768203276) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745353871) (lf 3211553) (lf 11745353871) (lf 11745353871)) (node (lf 26940786663433) (lf 9297996766251510611992) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 1112497969141694478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 7305604288900155785236) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14429659287) (lf 3359079) (lf 14429659287) (lf 14429659287)) (node (lf 61026184060943) (lf 1080987066341130268) (lf 61026184060943) (lf 61026184060943)) (node (lf 120960574963860) (lf 16577822828) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129722499121) (lf 8707908122574102265882) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51129237020685) (lf 1116999920575774750) (lf 51129237020685) (lf 51129237020685)) (node (lf 101716973625493) (lf 1008911881190506540) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913288357382577635406) (lf 8560081958509419560968) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 113643749955258445950943288) (lf 8560289146082511536176) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074117765) (lf 141304224751841) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 136354475827320) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 9298276037806919712880) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642341) (lf 8560289126291302236172) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96766553849992) (lf 3260721) (lf 96766553849992) (lf 96766553849992)) (node (lf 97318121808009) (lf 1008893188418813980) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695949) (lf 1112485875318915098) (lf 1695949) (lf 1695949)) (node (lf 8855504637150434525356) (lf 127553281785876) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954929289) (lf 3359091) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040452239) (lf 8412526032412612132894) (lf 16040452239) (lf 16040452239)) (node (lf 8120885333) (lf 135804450734160) (lf 8120885333) (lf 8120885333)) (node (lf 1085498367919587504) (lf 8191246169420499304480) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 990878240020267148) (lf 878307491996762156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564839) (lf 9298276000423524368428) (lf 1564839) (lf 1564839)) (node (lf 9371954918370892693662) (lf 990866690986868744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816731) (lf 122060555403356) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436579) (lf 1144050657881211000) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543137) (lf 74774777298952) (lf 4362543137) (lf 4362543137)) (node (lf 136905372803301) (lf 738668409583337486) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46731190542357) (lf 3326269) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550774947) (lf 6641602571436743295004) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 98417297195044) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 87971265249306) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590957988797898440714) (lf 878287699444989976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11216124826914795126824) (lf 1008901985317273640) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832853203) (lf 140749501890640) (lf 14832853203) (lf 14832853203)) (node (lf 2056419) (lf 108862657576996) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615247) (lf 1116999921649516590) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 8412580087702768582708) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527069) (lf 999907975236288582) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286727) (lf 9445881521099734106302) (lf 1044957166320730192) (lf 286727)) (node (lf 1318945) (lf 123158390112320) (lf 1318945) (lf 1318945)) (node (lf 4362559533) (lf 1080987068757049408) (lf 4362559533) (lf 4362559533)) (node (lf 1099008066820260004) (lf 7305649320498383061004) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10537246853) (lf 3195157) (lf 10537246853) (lf 10537246853)) (node (lf 11342766243) (lf 6641602569237720039448) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 98415686582284) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 8781541969884674048014) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686285) (lf 7084387479601361141788) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 14765416540) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 8560181047596826542106) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946378261) (lf 954870333855924252) (lf 1946378261) (lf 1946378261)) (node (lf 1466419) (lf 9298239969427482083368) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 8559982879317617229832) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547861) (lf 120958090969136) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 873787397950718084) (lf 14167680482238421401664) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10805813401) (lf 123159665205334) (lf 10805813401) (lf 10805813401)) (node (lf 8389042221) (lf 1080989269927788644) (lf 8389042221) (lf 8389042221)) (node (lf 9076870067985174806694) (lf 8117459182130410602508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722761) (lf 3326241) (lf 9597722761) (lf 9597722761)) (node (lf 57727112224777) (lf 1008923974476415000) (lf 57727112224777) (lf 57727112224777)) (node (lf 860231) (lf 1062947927880466446) (lf 860231) (lf 860231)) (node (lf 139104396091627) (lf 7305631310497920057364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429708439) (lf 3178861) (lf 14429708439) (lf 14429708439)) (node (lf 11142328850567594819598) (lf 8855473069064303984668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 17181335680) (lf 1761367) (lf 1761367)) (node (lf 70926083956785) (lf 96767761055776) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88521223397517) (lf 878307491728326696) (lf 88521223397517) (lf 88521223397517)) (node (lf 1098979476296319140) (lf 9371810775139363586092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195735) (lf 122054918258696) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445854497302812360888) (lf 120959567364166) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1006706695) (lf 141303956250849) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 1080989267981631588) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 806221308240166920) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738601) (lf 81373390077966) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3522869) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 6346436651858344083484) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695939) (lf 98416626106394) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 891794095449096212) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (node (lf 1450033) (lf 1008911880250982430) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 135804584968272) (lf 8120885273) (lf 8120885273)) (node (lf 974965) (lf 990879885126402080) (lf 974965) (lf 974965))) (node (node (lf 52229017165851) (lf 1080958476085461003) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023591) (lf 1008911881324724270) (lf 2023591) (lf 2023591)) (node (lf 141302345490593) (lf 1071931485487497224) (lf 141302345490593) (lf 141302345490593)) (node (lf 2072701) (lf 140752253354076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2751668233) (lf 3227913) (lf 2751668233) (lf 2751668233)) (node (lf 125906229469349) (lf 6346382606463792283672) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 1044933528968298504) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664621465828) (lf 8560081961807954444302) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 128654538801314) (lf 7895981168451274506268) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989319) (lf 12013928496) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 7305649328194964455450) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 102814874558611) (lf 878307490654584856) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783081) (lf 9297969753449839362088) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846151899) (lf 1062971569863491678) (lf 16846151899) (lf 16846151899)) (node (lf 1859763) (lf 127554355527716) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282383) (lf 963877534721294388) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622837) (lf 1135030263480287284) (lf 16711622837) (lf 16711622837)) (node (lf 59930430971941) (lf 666609716033650700) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153060609606910172) (lf 8560280150977884684358) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 548899) (lf 2105473) (lf 1062977062656868432) (lf 548899)) (node (lf 1297054836638056472) (lf 1080971125838446656) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 3959857181) (lf 9298194946625347829824) (lf 3959857181) (lf 3959857181)) (node (lf 108203214782563847118798886) (lf 792710505600253964) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758734477) (lf 3162395) (lf 13758734477) (lf 13758734477)) (node (lf 11745419427) (lf 8855211858086892765208) (lf 11745419427) (lf 11745419427)) (node (lf 6912925767) (lf 1044933529236733964) (lf 6912925767) (lf 6912925767)) (node (lf 1941613) (lf 1044913185855504398) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309060) (lf 3318163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218125) (lf 7896071240443822080028) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 16577708126) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 990876586591518746) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6241361947) (lf 1080971123422527516) (lf 6241361947) (lf 6241361947)) (node (lf 1482931) (lf 7084360466799689891884) (lf 1482931) (lf 1482931)) (node (lf 8265136760400524181660) (lf 8560009900915381501960) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 991351) (lf 130853695766576) (lf 991351) (lf 991351)))) (node (node (node (lf 2483101701) (lf 141304359002337) (lf 2483101701) (lf 2483101701)) (node (lf 15100813469) (lf 1117010368419266646) (lf 15100813469) (lf 15100813469)) (node (lf 11658900736126495391788) (lf 1135043460572610680) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 7047274597) (lf 9445624755439914237964) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879440521) (lf 3309861) (lf 11879440521) (lf 11879440521)) (node (lf 89464347826477860678582280) (lf 1135030261601239064) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 663561) (lf 891811142442729492) (lf 663561) (lf 663561)) (node (lf 139104396091597) (lf 96766955749396) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 9372026939125384740892) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 999907980940656710) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107185) (lf 120957017227296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572230797) (lf 1026927928699289640) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515699) (lf 1080987067414872108) (lf 1515699) (lf 1515699)) (node (lf 140202699612375) (lf 140746616209416) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849851) (lf 130855172161606) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4764852231) (lf 9482770506747171700960) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044227608610) (lf 1080990367493259366) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 806234502379896840) (lf 17114325179) (lf 17114325179)) (node (lf 7584161833) (lf 7305604285601620901902) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 128105521160329) (lf 7084306414808068325404) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 12013797408) (lf 1925315) (lf 1925315)) (node (lf 62129856897071) (lf 9445624759837960749076) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 62125695688745) (lf 1144037461258649630) (lf 62125695688745) (lf 62125695688745)) (node (lf 991257) (lf 129754385449040) (lf 991257) (lf 991257)) (node (lf 2056437) (lf 1153009474127659040) (lf 2056437) (lf 2056437))) (node (node (lf 52231030448159) (lf 1135014320024813612) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362543157) (lf 9372026949020989390894) (lf 4362543157) (lf 4362543157)) (node (lf 1153045214564941984) (lf 6493893502061884063756) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067549) (lf 140752387571806) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 92919001325703) (lf 3195149) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905692565637) (lf 1008892088638734360) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288670369) (lf 806222408020246540) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117024664621465768) (lf 9530114062) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 99516071190675) (lf 3260747) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 98418102501424) (lf 6375989263) (lf 6375989263)) (node (lf 132507191861423) (lf 8560081968405024210970) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 120409073901723) (lf 123158389784600) (lf 120409073901723) (lf 120409073901723)) (node (lf 132504104607919) (lf 9298023796645367906344) (lf 132504104607919) (lf 132504104607919)) (node (lf 9224371956933029675162) (lf 630578719991365640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 891802891542118436) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076311) (lf 1080971125033140276) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416524441) (lf 9150666023434607001652) (lf 12416524441) (lf 12416524441)) (node (lf 13134604255219359170596) (lf 6493947545257412608012) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023825007) (lf 8560289158177139441734) (lf 70927023825007) (lf 70927023825007))))) (node (node (node (node (lf 1335429) (lf 70927023808625) (lf 1153052355081388112) (lf 1335429)) (node (lf 1297071879269613592) (lf 963886881576763476) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 8389091357) (lf 9298276011418640646208) (lf 8389091357) (lf 8389091357)) (node (lf 131407277777095) (lf 9395896332) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593097067773902854) (lf 3326235) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15503515783) (lf 8486313005409049673752) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575865442498) (lf 1112485874513608718) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722662957) (lf 8781650056275731136526) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838725143) (lf 3391845) (lf 5838725143) (lf 5838725143)) (node (lf 130303739076749) (lf 9298023790048298139676) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820693) (lf 16577790056) (lf 6241820693) (lf 6241820693)) (node (lf 62129722695761) (lf 1071941381092147226) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214830093) (lf 878307491057238046) (lf 2214830093) (lf 2214830093)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 9298167940976408625308) (lf 8560027915313891016712) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089207) (lf 990888681219424304) (lf 2089207) (lf 2089207)))) (node (node (node (lf 9463472261) (lf 141304358969537) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 126458871177318) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 9150666049822886068324) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243881) (lf 1062926485121794060) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879587981) (lf 3359023) (lf 11879587981) (lf 11879587981)) (node (lf 97318121824393) (lf 6346391615862070296604) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 1044933529773604884) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 108861583835156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797321) (lf 3309935) (lf 2214797321) (lf 2214797321)) (node (lf 11745419407) (lf 7084324430306089467934) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 1153057307581481030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347177) (lf 130852622024736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 121506572181645) (lf 1116999921246863400) (lf 121506572181645) (lf 121506572181645)) (node (lf 2023609) (lf 8855464070661142249516) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194702) (lf 8560181037701221892104) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599019) (lf 15570108496) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355786375) (lf 9482770504547611443392) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552483) (lf 1117024662070427760) (lf 95119098552483) (lf 95119098552483)) (node (lf 9371810785588751483038) (lf 9127780360) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608659625) (lf 87970459942926) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161240211) (lf 3178813) (lf 14161240211) (lf 14161240211)) (node (lf 8560118009301034123400) (lf 8855193845887406506012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738445) (lf 11006271524) (lf 14832738445) (lf 14832738445)) (node (lf 110621361578709332567834702) (lf 1062930883168305172) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 32437673631771) (lf 3473791) (lf 32437673631771) (lf 32437673631771)) (node (lf 62126769446957) (lf 6641602578033813061672) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087635) (lf 130853897093200) (lf 6376087635) (lf 6376087635)) (node (lf 2056439) (lf 7305703376888051138596) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431759) (lf 954870335063883822) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543129) (lf 8855274923874838855732) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 8559928838321111941132) (lf 6913040483) (lf 6913040483)) (node (lf 139105067180253) (lf 130857722298476) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 106507) (lf 3326221) (lf 106507) (lf 106507)) (node (lf 8412490009117514285188) (lf 9371648634557661675544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194036617376) (lf 1112473779751305228) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8255283307) (lf 129751902421006) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136283283) (lf 3260753) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288702989) (lf 7084360458003596869660) (lf 3288702989) (lf 3288702989)) (node (lf 13893165199) (lf 13289021510) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 120956614574106) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983818403986) (lf 1116999920173121560) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953460909) (lf 1117015864165466152) (lf 12953460909) (lf 12953460909)) (node (lf 1567320846287716380) (lf 81372987424776) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 7852564533) (lf 999889283538616356) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341787) (lf 9298023806540972556346) (lf 4228341787) (lf 4228341787)) (node (lf 130307497681061) (lf 8117261023746805940236) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358985967) (lf 8781713137456840015942) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 548869) (lf 140204578824415) (lf 1062970465587003472) (lf 548869)) (node (lf 8191210140627843104910) (lf 1144021520219095098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845856923) (lf 1008922877649125440) (lf 16845856923) (lf 16845856923)) (node (lf 1099008067021611234) (lf 7305631306099873546252) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1206988890263601156) (lf 3293455) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3154452519) (lf 9297870665461944008728) (lf 3154452519) (lf 3154452519)) (node (lf 1153027619828400288) (lf 16577036300) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16846266603) (lf 8191246159524894654478) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136316053) (lf 3244381) (lf 117110136316053) (lf 117110136316053)) (node (lf 59926403915789) (lf 8486313007608072929308) (lf 59926403915789) (lf 59926403915789)) (node (lf 184725470322766) (lf 974928) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129856946281) (lf 140747824168986) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2214830107) (lf 878300893853155356) (lf 2214830107) (lf 2214830107)) (node (lf 16174686377) (lf 8855473075661373751336) (lf 16174686377) (lf 16174686377)) (node (lf 139103053766813) (lf 7305604282303086018568) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549861) (lf 8781650068370359042084) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 70926889525313) (lf 1335443) (lf 1335443)) (node (lf 12953329823) (lf 1117009268907638868) (lf 12953329823) (lf 12953329823)) (node (lf 8389140525) (lf 1117015867118256212) (lf 8389140525) (lf 8389140525)) (node (lf 9076870068535266394310) (lf 130851279847436) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13892837519) (lf 3244321) (lf 13892837519) (lf 13892837519)) (node (lf 31339370061861) (lf 7822284261949826400280) (lf 31339370061861) (lf 31339370061861)) (node (lf 663623) (lf 98415820800014) (lf 663623) (lf 663623)) (node (lf 13429788193594314407980) (lf 693635711844433940) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (node (lf 61027123585039) (lf 1135030261869674524) (lf 61027123585039) (lf 61027123585039)) (node (lf 1098999269653364884) (lf 15973376110) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084153425) (lf 9445777885523826507802) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6241361941) (lf 878296496611885096) (lf 6241361941) (lf 6241361941)) (node (lf 134702591025317) (lf 8855301941074556616748) (lf 134702591025317) (lf 134702591025317)) (node (lf 12913148743045081579550) (lf 108860778528776) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141303956283625) (lf 8707863098672456384560) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11074183301) (lf 141304224751809) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 138553499082876) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9372063014101892137072) (lf 8523341855) (lf 8523341855)) (node (lf 7584161893) (lf 8707863078881247084556) (lf 7584161893) (lf 7584161893))) (node (node (lf 96767761825932) (lf 3309873) (lf 96767761825932) (lf 96767761825932)) (node (lf 128104984289445) (lf 8855148809891132719132) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679555) (lf 12013748250) (lf 1679555) (lf 1679555)) (node (lf 9298240007368015970476) (lf 129752305074196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520954912905) (lf 3391859) (lf 88520954912905) (lf 88520954912905)) (node (lf 131403384938639) (lf 8855247890182446678046) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167513) (lf 122052099571763) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731837104) (lf 8707755003485306273824) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 990879889489035404) (lf 123158389948460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564823) (lf 9372062976718496792620) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 999873890375827464) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816699) (lf 127558113624156) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 1144052856904466556) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362477601) (lf 135798813491208) (lf 4362477601) (lf 4362477601)) (node (lf 132506789388457) (lf 96766553096206) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 15772115117) (lf 6862963500321660567580) (lf 15772115117) (lf 15772115117)) (node (lf 6376005711) (lf 990890335318802468) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 7305631313796454940698) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590957989897410068490) (lf 878294296514854936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11216124835161333678124) (lf 6862999535715749363752) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16846135515) (lf 140746079264848) (lf 16846135515) (lf 16846135515)) (node (lf 2056403) (lf 11006509092) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282395) (lf 1144021519413788718) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 8855301945472603127860) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 6493920523659648335884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131228) (lf 1062958370958999622) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548871) (lf 9445881521099733975230) (lf 1062971565098647632) (lf 548871)) (node (lf 18144022470681) (lf 1026927930309902400) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362559517) (lf 1117015865776078912) (lf 4362559517) (lf 4362559517)) (node (lf 1099008067021611172) (lf 738667310071709708) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11610988677) (lf 3227925) (lf 11610988677) (lf 11610988677)) (node (lf 11745435815) (lf 7084324427007554584600) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 76973800554508) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 9445624756539425865742) (lf 1958123) (lf 1958123))) (node (node (lf 7822230220957885309074) (lf 3162463) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15906250925) (lf 1008908581581832220) (lf 15906250925) (lf 15906250925)) (node (lf 14698602707) (lf 14764925020) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202601) (lf 8707755000186771390490) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51129237069845) (lf 963877533110681628) (lf 51129237069845) (lf 51129237069845)) (node (lf 434227) (lf 9372026945722454507560) (lf 434227) (lf 434227)) (node (lf 139103053717709) (lf 87970057289736) (lf 139103053717709) (lf 139103053717709)) (node (lf 16443547829) (lf 122057602613296) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 14167680481138641338432) (lf 1089541) (lf 1089541)) (node (lf 106113677893785) (lf 1026938375871692886) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389042205) (lf 1117024664016584816) (lf 8389042205) (lf 8389042205)) (node (lf 1908841) (lf 8191246158425383026700) (lf 1908841) (lf 1908841))) (node (node (lf 10805698701) (lf 3195173) (lf 10805698701) (lf 10805698701)) (node (lf 57727649128457) (lf 1035951069798907928) (lf 57727649128457) (lf 57727649128457)) (node (lf 581641) (lf 806234503185203220) (lf 581641) (lf 581641)) (node (lf 139104396091621) (lf 720657309608706068) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642887) (lf 3195245) (lf 14429642887) (lf 14429642887)) (node (lf 11879702695) (lf 9150620974244193681436) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 17181892736) (lf 6376054855) (lf 6376054855)) (node (lf 111225898279995991730552880) (lf 792721500716531744) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 121506840682651) (lf 954870334661230632) (lf 121506840682651) (lf 121506840682651)) (node (lf 1098979476296319124) (lf 1008922876306948140) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862871) (lf 127552476479496) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315284664) (lf 122059079008326) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764803079) (lf 141303956250817) (lf 4764803079) (lf 4764803079)) (node (lf 55528357437477) (lf 1117018065000661092) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 806222407751811080) (lf 17114341567) (lf 17114341567)) (node (lf 7047258153) (lf 7305577264003856629774) (lf 7047258153) (lf 7047258153))) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222793) (lf 6420223628153316507676) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794255) (lf 1044933530176258074) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 8560181044298291658772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 26941189365801) (lf 8855301933377975222302) (lf 26941189365801) (lf 26941189365801)) (node (lf 991317) (lf 127555362160720) (lf 991317) (lf 991317)) (node (lf 958563) (lf 999887084515360800) (lf 958563) (lf 958563))) (node (node (lf 18144022421519) (lf 1080958476085649452) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023575) (lf 8855301942174068244526) (lf 2023575) (lf 2023575)) (node (lf 141302345474209) (lf 1152996279988125704) (lf 141302345474209) (lf 141302345474209)) (node (lf 8389615709) (lf 127558247841886) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 9740061028098481635332) (lf 3260681) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125905424130181) (lf 6641530511643681980440) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268019740704) (lf 1112516660436992008) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150666052579048063144) (lf 8707655914397899292686) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371656237074) (lf 3227975) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 128655344124076) (lf 1008900885000323100) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731143) (lf 11812134960) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 738675006653104154) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407060603027) (lf 954870333587488792) (lf 120407060603027) (lf 120407060603027)) (node (lf 11879702697) (lf 7084387486198430908456) (lf 11879702697) (lf 11879702697)) (node (lf 14967070875) (lf 1071978769118249054) (lf 14967070875) (lf 14967070875)) (node (lf 1728691) (lf 129753378816036) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326799) (lf 123158390014004) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526441) (lf 8855464075059188760628) (lf 12953526441) (lf 12953526441)) (node (lf 64328745918501) (lf 8117234002149041668108) (lf 64328745918501) (lf 64328745918501)) (node (lf 1139548161054703836) (lf 8707854103567829532742) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841401) (lf 1153049056546455632) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 1116999922857476160) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8389091381) (lf 9150666030031676768320) (lf 8389091381) (lf 8389091381)) (node (lf 108203214755541699262988326) (lf 8191147079233580695564) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828892453707908) (lf 3195163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503515811) (lf 7084360455804573614104) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 1071955127001006092) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930667) (lf 1062927584633421838) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820755) (lf 15570108467) (lf 6241820755) (lf 6241820755)) (node (lf 70926084202545) (lf 999883785980477466) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18143888187405) (lf 1116999920441557020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532083) (lf 7822230229749414133804) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344028) (lf 90169080578056) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1040503) (lf 140749300564016) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1409392645) (lf 141304359002305) (lf 1409392645) (lf 1409392645)) (node (lf 12953329817) (lf 1135024766928781398) (lf 12953329817) (lf 12953329817)) (node (lf 11658900736126495326236) (lf 1144050659827368056) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 57731273498665) (lf 990868890010124300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587983) (lf 3375401) (lf 11879587983) (lf 11879587983)) (node (lf 97318121824421) (lf 1144037460855996440) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047094281) (lf 98416223453204) (lf 7047094281) (lf 7047094281)) (node (lf 139104396091565) (lf 792714903646765076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143619751945) (lf 3162479) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015240155279) (lf 9298275991627431346204) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 1112516664597741638) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363561) (lf 122056528871456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88521223348365) (lf 1035935127954047016) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564857) (lf 1117015864433901612) (lf 1564857) (lf 1564857)) (node (lf 122610245099679) (lf 891787498379329544) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615675) (lf 140750776959046) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9597689991) (lf 9482770506747171700928) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 1117019164512288870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 806241099449761800) (lf 12819226783) (lf 12819226783)) (node (lf 8121032745) (lf 693632413309550606) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 7895963154052764991516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 16577200160) (lf 1925339) (lf 1925339)) (node (lf 69826572574767) (lf 990873288056635412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 828750302635278472) (lf 3359103) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62126769446959) (lf 8855464062964560855070) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 129750358917200) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 8781641058972081029152) (lf 2007267) (lf 2007267))) (node (node (lf 34636696870927) (lf 1144021519279570988) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825639465) (lf 7084387492795500675124) (lf 3825639465) (lf 3825639465)) (node (lf 140752589668512) (lf 78074720927756) (lf 140752589668512) (lf 140752589668512)) (node (lf 8389501021) (lf 129757942218856) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 11342520453) (lf 3244301) (lf 11342520453) (lf 11342520453)) (node (lf 125906229436549) (lf 8412417942723020161048) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 806225706555179020) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117024664621449384) (lf 120955809267726) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 9371720694350722990108) (lf 3288703013) (lf 3288703013)) (node (lf 7449731087) (lf 1112511165563125808) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 8707655920994969059354) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 837756402579759250) (lf 1026927927625547800) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16174686383) (lf 1008922876038512680) (lf 16174686383) (lf 16174686383)) (node (lf 1810525) (lf 78074452492296) (lf 1810525) (lf 1810525)) (node (lf 8121131061) (lf 8191246171619522560036) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014032031887) (lf 1116999922052169780) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418583777316) (lf 84671790792716) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70927023726687) (lf 8707863110767084290118) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1597573) (lf 70927023808577) (lf 9445777921807710224476) (lf 1597573)) (node (lf 10805829789) (lf 123159530987604) (lf 10805829789) (lf 10805829789)) (node (lf 4362510381) (lf 9372062987713613070400) (lf 4362510381) (lf 4362510381)) (node (lf 131407277777063) (lf 120955675049996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9961593105863866925062) (lf 3440927) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8486285992611741450374) (lf 8855247886883911794712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 12013649934) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930605) (lf 8707908115977032499214) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893331) (lf 3424613) (lf 10268893331) (lf 10268893331)) (node (lf 1062946280693858444) (lf 1008923974744850460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 15838576691) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129722695729) (lf 1153006175592775706) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 51129505521677) (lf 123155906060318) (lf 51129505521677) (lf 51129505521677)) (node (lf 3557072917) (lf 7084387488397454164012) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 96766150443016) (lf 1826911) (lf 1826911)) (node (lf 2023655) (lf 999895880608383024) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10000343173) (lf 141304358904033) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 131956428636171) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 9298240002412830916708) (lf 8523358271) (lf 8523358271)) (node (lf 8121032807) (lf 1071933684510752780) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879587977) (lf 3440943) (lf 11879587977) (lf 11879587977)) (node (lf 128104984289447) (lf 6641539521041959993372) (lf 128104984289447) (lf 128104984289447)) (node (lf 647179) (lf 1062947928283119636) (lf 647179) (lf 647179)) (node (lf 130307497500845) (lf 9932767252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825475609) (lf 3342703) (lf 3825475609) (lf 3825475609)) (node (lf 16040452263) (lf 1008900885134540830) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 120952453726259) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057856689) (lf 140748226822176) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 720662262378037388) (lf 1135014319756378152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564851) (lf 9150666019036560490540) (lf 1564851) (lf 1564851)) (node (lf 8265145767599913156766) (lf 8707754990291166740488) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599003) (lf 15838576720) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10134610055) (lf 9482761497348356702400) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063587) (lf 1135039060579942512) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 16577003528) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 7305631307199385174030) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7748434236364146507923) (lf 3195197) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560118009301034107016) (lf 9150341751067296202780) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906480269) (lf 12013830180) (lf 15906480269) (lf 15906480269)) (node (lf 110621361578709332567834670) (lf 1071938082557263892) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 85231410240267290920763402) (lf 3211649) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62126769446953) (lf 6862963506918730334248) (lf 62126769446953) (lf 62126769446953)) (node (lf 8255168603) (lf 130849870561360) (lf 8255168603) (lf 8255168603)) (node (lf 2023651) (lf 792723699739787300) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550798358) (lf 1026927929101942830) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120705081) (lf 9297996781644673400884) (lf 8120705081) (lf 8120705081)) (node (lf 15504023779) (lf 8707502790911056789516) (lf 15504023779) (lf 15504023779)) (node (lf 141304224719085) (lf 140753327095916) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 122891) (lf 3162383) (lf 122891) (lf 122891)) (node (lf 8412526037914533249156) (lf 6346391613663047041048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 1112485874379390988) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449960547) (lf 130851414065166) (lf 7449960547) (lf 7449960547))) (node (node (lf 99516339658901) (lf 3293521) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315267629) (lf 7822230220953321111580) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 13288529990) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 122056126218266) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983952621714) (lf 1135014318682636312) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 132504104607917) (lf 1135030262674980904) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492372788973043740) (lf 7305577260705321746440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980582645) (lf 1062939679261327396) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592719) (lf 954870335869190202) (lf 122608365592719) (lf 122608365592719)) (node (lf 8254873627) (lf 1035951072080609338) (lf 8254873627) (lf 8254873627)) (node (lf 134706081112293) (lf 8559982881516640485388) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358985951) (lf 9445795924111591833670) (lf 141304358985951) (lf 141304358985951)))))))
set_option maxRecDepth 524288 in
private def p40892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac274917b1afe139c27184bd0976453404180ad096a45dc6df91830d4e36e40d09191926241b42be518f815600948c6c68f09b1462e1888278a313158c2e1514d869a138c8c08467229a254c46183670642461e055918580ae032a8a6c4bd125e1a9c8a651839b7637046e1917d8ac620048be518189ce13a427184bf097a3d2c7a28f49226e20047a1917f8ac645f62e485c2a2f745ec17f8e8aa2f70bd417b82ff1ef23ff48bcc3450d1e42828bbce5f1c0e02b46c84d7f9afe45d28b9c5cb22e545d62758e72a2e713740dd85630b8616542cc880722e31e243f44d7f9afe12d40568da6a2d306842be4d7f897a3ecc3538933122a21ec27584bf1afe37648a38089224a064401b81811d0a39548b78e4e9aff12f47d986a71266245443d892f12a6230c27184bf096a45a40598d73228e02248928191006e06046dc8d871afe45be06b87f0a2d345ac02b9169015545b60189146a2d70d3406551698642459e2348366a2cb10dc8b1c3fb22c31a3c179514d9c6212fc43a914d011206740598f46a2bf0674044515d81ae456e2b78178a0e312fc25d81a920e145662c6915781222eaa8a9c4bd22a63fda8aac4bd1e8e454e17f86a6a2a3170c606914fa1fe1d1a8a6c875125e12f43538dbf1c62452e0188086a293443c47f5147897a449a8a2c7a10f3a171a8a1c4c9098a45063d0879d0b7944fe121802ca27b0f043b68628a2770b2403d513983de445289bcf47224a381a89ac1ef03f23b9a44dc93b113544ce70d8fb309961314184808910e6254444a816307f60d1417786ff05e61cec6fec243063d046e0b18165023637f40f0513184860bca897c8010b8544b602e84a0a2570aac83d5129848609f286fc92d1266254448a889510f6437a893d119010d44963eb83090352448e353904101114486353890b8b8a242a88fc47308f20f4288ec4c722370e6c1cc802ca2334104353507980620abc83c51178c3a128288ac3450155444e150807aa223217c3798858a21f2454463510d8036442e26f8096a073123481c83d10942128c14684f9005a144429d510985aa052c03d506989b641a2883c07d006e065c042461585121852882c0370116440e82086a48b8b245449945c18b8a133c2e0510189a2135c2df50ff8de21ba426c50fd825214ea855c79d08aa42aa407c79d101d43ee3e087e8a1f30fdc16e487f8f6a1e5c40c86d70ff121a643f895110d143de1dd83b7041543d62e5859891ef23dc26150f390fa239c48050bf889e11fa436c94910d91ece3cd87b292af42fc4ab50f192a624ba82cc79b20b143be1fc9058a1db113c4208484a1d70eec1db8200a1d325644ab50e78ac207640b050e5878e1212871c233090543860678160a1bf02140018160a1bb01ec06250db82c243668228872a1af04b486ac5090a79434e487895111f143461db82d8a19f1984866c2930c55432e2fc8770a1531e6c1fb90a8a1931e6c33487aca11f1e6c85443e58722110c0ae879507ca046484750c7889a1212862c4590df9081e3c38206870b0fbc227838508fd423e0ef8dfd8766423c44f48cd834e37f2432c8651199430e3ce87bb101543060c78ee4a17f25644a550bd8f0e1faa1d8c3950761253e3dd87e8917322e44a1894ea1770e541f383aea1731acc13f42078d5e1fa2101c203078e081a85bc21510ea42d64a988a4a1671e2c3f550b18f161eec3f54929928624a2857c79b0f0242b41dc87ac928b1e6c3c283ed0f59219e43389450ea142b62ef862aa1571f1c40748cf90ce233c1d9492592b22492854c77f0f5925064a18940a14f0e5c3ce87c70ee10eb61ca83aca14b1eec40650a38d12428612182eca13f047c0aa508384820a7a448c93b1121414628485288fe315a40bc43ab872a0eaa3f6c7f10eaa1fb2622cad516d210545b748e98f420494284853a8c1f1e6c3c0908888df10f423783b320a223a2304c79b2105121e3cf82970bca18a20acc6090eae183a0a8c15907760542241c487076e120a60bcc17188a206c623509d83d2426e06b8178a1330fd416e509788ee11c41e85095878a11fa849c3f30f65424645f908f929a234a250c48d094142363cd83f70f6514ae3d086e909b2143c2da87c50a760f1c40745258a4a1d64295508b8eaa1d9c29142df8736049c81c42db85b60ee416f508987ee1ec2840d0811565421e0838528a10b0fe43d9508387f21ec2840caad0a8a2aaa83fc29b0bbe18a283ec7810f5541ee01c82f920f3021c83bc36520eb21d44a988c2a0e70cd437e5071811215f4837c87920db24ec484506b852e0a5437e50698d121362833c68309b141961248770a0c70c543625061828e042a45ac9151169417e2b58770a0bb0c9404f505b8ade136281fc039207e021e03e8086a0b31dfc3d7409f80fe027a82bc3f1090941564aa894691db254447650538e1a1a92828c959119d413e09b8214a09b015404f503b88b61eec81d504b90e641264a8887ea08f05141e8504592a22252821c89712a62202820c933122a21ea81fc257116321dc4a488b0a07b17b4352503b8f3a16cc41a880ea0731e7c14983d0a06f11543e38408a06b140c055503384c209bc01650318f3a1bdc817c29b0c5940b61498628a0570dec048831ea053049429d42bf85a20afc1e8502780ca129230ac5dd0c29097612e82690059) (q (ReplayFast.packedGroup 6 0x13a42738e071c6246c472a8ff31d0a200472f80b309ae35cc7479125068a1bfc39b84b71ff53a3e27183450dfe1cdc25b8fec9d0b12fc25e91ce9cbf07bc8974e558fa61f547f74e4f9fce1f5c7f14e079afe2dc471691a5069a138c2758e0708ce06746c3887b10ea24544a988c7114a0d9c1908e31230e38ce0e48dea9c633a2c3eb8e849c5b38c43eb8e2c9c0f12fc25e91371e8537ae233821896e335fc6f58e0716e2397a6ecc2f3004602aa5b8d1a50f9a12fc25d85630b9616642c98181037206bc28a8b711c563b347858f0896e3158c8d284e3097e13ac2748e331d1637647468e551c9e1f4c0448e8f10e644bc4a881c916e138ce27491a5097e12ec71987d31c623b447878f0b811200dc067887310ee25444a48895111e3c2a719c4e303de02cc2b1859f097e12ec7199183011200c4439887712a2252444a888f226a45f476a8f451e2544d625f84bb1da63c447a2c0cf1e17059420b80f09c0f381c72f4e35a23e0f443d4885e9c0f37ac7d58fb309d213ac2e59143099235fc3e684e30fa6381c7468e8f225e200410f81eb0b7a43542cb4e339c6a44bc7194e2f899609fc1ce843307f60bca703c4e303de35fc3e98e0722fa3eda703c4e91f6937ae8d28deb23ce46942738f4523ca38ba6f5cfab069a381c0658f4708ce46947188d8710f624544638367064221d44a988a509d63a2c6f584e300ae3c2a899ce8f0b9241c68be88010b26435c2de4e079afe1f4c2749071234a1f341a684e3018e032c02b8e072266158c6458e351c6617248be88010b32164c0fc81fd0b7a46740df513388ce13ac6f584e32266361a703c4e90ac6138c8c08e071e963d2489a915f0b92200443985bd12a2467a72fcfab09ce3eba6f5cdeb1cbe06746ec51df874a0f42838d1a5069a031c065907123be479e7158f4123cb06748f351dfa34a139c7a28e2f033a4792838cfab069a031c6f580cb00ae469427184bf20e23d1c8ef8e30a3d30c840e480aaa0e313a41a680c71bd6032c02b8d7f0fa641c47da51e7869a031c065805709c612fc8f28e2b23be3d028f2c05709c612fc2738f4523be38ba8f1d1e11fd213cc7f251e189d2139c7fc51df88ce0224899c87b10ea24544a988c7114a44561b383211e173c2c0555071a34a44540e481f91e62119c83891331df141c625f90711c6944ce25f84bb100244ca8eec7370dfd44562719114a3b7033c07551d98ac645f44a785c2a3af04cc08651d58ade05ea8e9c24905e544be2e6912ea3a320242e151cf9fee44947f54ff3897e12f471a8fff224a3fca6bfcd7f1f5535ce25f84bd1ae636fc8928db8a39b200437f51cb8efe1fba8cac045232947262488770a38f1a3c8e151c58ac646327bccdbf1ffa0aa43478f7923870c4485051c184860baa8dfc24304f146f61a680c696e3225487048df92a6237a5b6cb7108162db28ddc3f108f946e61f7847ea36f12fc25d892d1266254448a889510f60584001808aa1c312fc25d90e0a36b0c848d9c45f06cd46c625f84bd1ffa38cc8928ff0a35f135c17951ad8a2a15fa8d5c0450486462a773c56f02fd3ab618882ea9bf307e48b74deb9bd607e46fc8ee70322381a6f5c1811d5a381c6fc81990ade426c6f54ead830206740d4819103463d0c773916f1d59469e49d88e0a34b0bfc17e8e3090fb239c43e4d7f9afe45d28afc4bf032202228a9c43504360e74099810a9e17072410c4d87897e457a6bfcd7f0392139c25f84bb1b0e07bc0f291531e1602bc8d28e2ea1bf12fc25d818521bd453623682189b2320042b184dd037a17242ca919d0b79361e27584e922f6139c25f8d871e8a454c499891510f636446dd80ad22be38ba6c8cd8709ce3d148a98931127624248a68feb08ce13ac274917b125e254c4618369114a3fdc6bf81c922da0aa47178f7709ba01146c88181232b0c4404b51938e6e1ff437f4d91827a084a454c93b1151361e25a84eb09d245ec6bf81c903f246546c891a71b0e061c8c94d87815a361a8d4c8c306cd464e25e91930d4e02b46df519388ce464a8d3c4671afe072427584e922f60d348d38df9833a061c6fc51a7897e12f48d38df922463c3a8d3c4bf097a469c3538e3120e302248388874a34f12fc25d892d22ab254444a8163068a0fec6fec68f05e637f41774d919afe072425f84bb22aa364489a80ad1c0e46960c890dea347254c48251a18e6e232e34786fe8e9b1d344a688bf06591d3646988cb07661d341d1519f912a1e842b181fd0392138c25f84bb226a0d148cd816702c6033c0c08ead0b2a467628f853ca3370fec8ccc68f05e600ac26c5197804645928cac4e9097a3ff47a48f110d4e119c0c39193925e41c64a988a5043135fe27584e922f6139c27184bd097635fc8388e8d1d163a1c747917d10021a9c7428931127624248a68e5f0b9a170c2b78e5522ef06542be514d897645a2838c4eb09d245ec6bf84e709c612fc25e914d016641c46df91831b7244940578d72a0e3453427584e922f6139c8bb90711fee45b40578e2ea2ef13a4275917b1afe02bc8c9507189d2139c275917b1afe45348ca85cd015e13a427191771002170c2b791971c6241c47f75197897a12ec353916d126238b46fc893b032a24242be519589c602bc8bb919322fa3fdc8b68e2ea3273ffc8b68e34a2ef3ff48b68e32a29b) (ReplayFast.packedGroup 6 0x13b427284e3097a3b54809900f1e9e1f4c23482ff0d4e24b4497893112a2254c49d8895118623846bf81c91ef206040c381991ff63c5c76c856901ae16540be878921f53de627684ef09ca404427184bf097610dc21d839d1ef215a478b90e102c23b640668043037a044c2c18b1c9ef30fec26e90709dd306d458e898b02fa165426c80dd0f12381a6bfc367064202ac0108d7f0302061c3f88f169aff10ec1ce8d7e9dab3b547744f5385ea0bdc8bc8f7e91bb10dc0b1904511b93c4e1fd90709dd313947df4ed58ac6323c26e834d0906139427184bd05fe37e42338e850d4e24bc49889531276230c4708ee903f23b540c38efa9dab139476a4f0b89de139478e90e11dbd3b5623384dd069a138c76a87471ffa06f458e898b0b2a13643c4868d0fd13ba61a68f0b015600948a84ed59ea62e9a742c4e50fa63f0a6fcc4e51e65323e27884e5097a37e46478ddb1d2e398474d83010fa644646c34df989da139425e8e392026403c18087d322323fba647c4ef09e213941a684e30ac636442338c8f1acf354c6ab8e3d05fa361c43d8915118e0d9c1909187039207e41f08f1a991f119c27784f109ca12f417f8df9039207e46b187d30d4e24b44978931126625444a9893b122a225446188e110f6361c1b48367191e37ec0c3832d850e13bc27884bf097610dc21d839107ae11040b080d10659358e7208d671ac60f8478f4df985fe119c1a684ef09ca138c25e91870b860c846fc87d30d4e393e4978953235137e6241901d1aca1bcc76a4d91897a3d447aa8e0905fe1f4c3538933122a21ec6c881810322068c7748df91d5d364625f808899b72dc427784f109da13942718cdb1aa635548078d571d2e40647a8856322fa07240ff81f91e360f8471e84dd1c9e1f6c204907087c3061c23384bf09760bf46c3887b10e621d448a895112a6231c44a88a506ce0da40b0816304260a1c22080d107c20cb61d990910659336e5b884ef09e213b427284e3097a0bfc7bc86a7125a24c44a8893b112a238478984dd19b632a46538e931d3239842b1880122fa119c2de81c9025a3644728819921c210dc72b83fb036a05f42cc802901ba1f847424cdb99b63fb27f9cdbb0ee135fe23380ad1b8e0d9c1b4832105420aa40558f7d0032008c8c54cdb89ba12f417f86a7126224ec470892f12a6230c452892d12a2225427784e509c6158c7f98cdb1afe20048be85bd03f207f43d08d911ff941c61a291989ffb4004233836706423ff2800c18703323a9a7fec4e3233610da6bfc46709c612fc25d8369015a37341548f81008a3ff40e481f91e3a061c6bf81610876084c76f80cd073a04cc0de810a9ffb45fc419883718193d4e0488b1899b713bc27284e319b63d4c8be81c903f207f47748d911d5e06348704f13897a0bfc7bc86a71266245443d8b7109e213947f78f131bb6361c7304fef89da139471c8d871e9d3c4e5b882ff097a3de43538933122a21ec7f7892f12a6230c272834d09c63c4c8be87db039207fc0fc8ffd08ce361c1b38c8d064210246fe4fff897e12ec6c38dfb030e43840b0843b042637b4066839d0266043a7fece091dd206448db4fef89de13947a98d871c7d3c4e7898b709ef32dc427784f109da139427187cd1ef213747f78f790f9a2dc47f98fec9ff706040c385990ad23c5a7f9c4dd09c6393c27784e51f813fbe6548e931d32158c8384f799ef22dc27f6c4ed09ca3eea7bcc4f109ca39d43e684ed09ca3eec789c4e51c3a13bc272834d09c63f048be8f13039207e439b82ff09ca12f47998efb1f7a119c6c390df10f61a9448a88c70c9e0da2789c8011e253d2e09e82149e9315ec7a3d1a311f53d160fc915c9e8724bc4a988fa9e27216c42a83f308fa07fc1a485c309ae1bfa788c85b236a1bfa785c32106cd393e8be81fd1c9d3b565d3831f068a1a3c12182f3230e1bfc0fc90369da721ac446c95311193b461e3847c9d1f0fec2194e8d90f222a410e4e878272084a72ac7a121ad38c609c80ec9b8725244474dc1806e386a6dfc24304fd36ee248869109b136e634986910ee12dc65b88faa9aff04dc8708d3d8426329644a895111452dc66bf84e7194a2dc47f587d71fed2dc66bf84eb194a38c472a84e916e202b469e8ffd1ffe36fc40084b71ff61cdc2718d73868a232a69ec7d7096a36e2652c4e709d62dc46bf87cd09ba32940dd8d3b015e3a1a69dc56321e932965b88ca509ce13ac74380ad1a7522b647388ac9a7712d46dd4ca596e2137427484eb1afe1f3427185631a763a2c6528e8d0fa644ca69dc4eb09d245ec5b88d7f0f9a35cc0e481f903fa34ec3e984691e8e3ff47878187068a37ac4558915118e0da40568f789a77158c26e834d09c6370472784831e9634ec69e8f1308ce061c6e18ed5037a166c4c585210a3e3a1670384d89b87438444a89511146084c09b80ad1b85393e2b185c91002164c2de8e2d8f424352703c68d0d161dc26e0c56309ba40047a48f110b92119c0c38599037a3b4c870889512a2228c1098137015a37026b9cd7f0f9a2dc42748d730fa63ff42b18e069ae7158c6b98e0789ba138c1a2918e9ae7138c27484e7015a460c2b184dd20023d242e484670b32164c0c081bd036a14547698f11026e033c01980ed111e2524453821c96e335fc27184bf097a2dc47168e4f09d6))) (q (ReplayFast.packedGroup 6 0xda419082a1055202ac7c080190046018402f827f1c5e0f441d385931b76242628487708e9b13b427784e52022172c0278d5b1abe083427884bf0976117c231841108c2108c3a6811b02ca0a94067806f1dbe237609981b904791d3678e81af0fe208f437580cd026603aa1f0c31f068a0cb63479130842f251c3a8413596e213bc27884ed09ca138c25e84bb042e0f8419690032022403c7498f4f0fae068417f84670d4e24b4497893112a2254c49d8895114a230c4708909087610dc2bf839d0a2a302c0e4813508821d3476c413589da139427881351d250cb61f0821716e213bc27884e5069a138c1968d59200e3a5c80c8f510342119c7a98c15039207e478d891911ba0fec1a2868f05de0bcc05683110492372c7bf82a90122025483885b91a7e1c0c37f8483219e2b5246ec4bf0976237248ccb7109ca0cb410b83e11232401a69fcd591a85305627284f11d2e13bc80c8f53182a401a58ed1571639305627184e509e23a5c277901918163d4423381a10976305421b88e511ce24342be4c659002468260ac4e512331f5480d84e509de406440084f11d2e02b46e584e509e23a5c2779019068a138c25891a120290cb61f0821716e213c427284bd09760bfc48c832d1d221f5c0d08d628e9b039c1094441808606c406b8112865b305427281f9065a061c0d08f14865b30540fc81c908ce0bfc27284bd097634fc6bf86a7125a24bc498895112a624ec44a88a51186238448484371b0e15fc09ac467087610dc27784f109ca0d9c1b4821301ce02b409a8c65065a362209ac3d708820a1c1c7813505521d326c3c3fb08ce0d1434782ef015a0c446e28f7b05520da26bfc46709c612fc25d87d30fae402c78a88011afe058c44a8951114608626bfcd451a870fec1a2868f1a8534fe23382ff09de139425f84bd0976402478e87d70d4e24b4497893112a2254c49d8895114a23844848f0b02c210ec2bf8043019a0e7428a81110266084a60ac2ff09e2139425e84bb1a7e30547488d678fae358e8c886a69a871c0c37f82f30e6e0924123862a9a7f06040c381990342336e78a915d1dad3056271846705fe13bc27284bd182a138c056846705fe12f48048dcd0fae1a9c497893112a624ec46188e106ce0da421b832105520fec0558f8100463ab260accdb0d4e24c449d88e11829336e27280ad0fae12bc6e24c8f8e6e12c48024c15886e302e1fd895f868a1a3c6ec49199bf22dc21f0c21716e213b427284bf097a0f8424bd0031c72449480743e1842e2dc427884e5097e12f41f08ddb1d22449474b43e196e213942788217092e119c277834d09c6359c5b884e5042e13c424b8c0b08ce13bc25e84bb05fe24640e481f903860f843eb86a7125a24bc498893312a2254c49d8915112a2294470890910f646b47ff43e19a8634fc71b83e11e2924665b884e509de085c4af834d09c60d148c348a192322282605c19d034238da4afc4bf097a40248928e3e892f12fc25e8f511e9a44947044217991e35fc2eb8b71191e336c10b84f109ca3a5c25780ad1b95085e5b88c8f19b635fc1a684831bf2119c2b184ef09e2139427184bd05fe125c74c8e9b0fa61a9c497893112a624ec452895f11c220bc60a81c90b62085c0c081870332395c72880d7008605f41fd9152842f30540e482171816153458a4c15982a06040c381991cae45bc7284c1589ba302c4c5918c981713742c68a192319125e17f8b71191e336c6bf8df908ce139425e8497030e302c0e481f91e3e1f4c05686a71b1224bc09e8953114a086a605c199030e060417f84670ac62dc427784e509c612f48a286eb162e1f4c353892f1262254c49d88c312be238441687f30b8e302c80087f101ba036c29e4c0b89ba361c1ce8f1308692c5e770916f1e3d1bae78e916f1dbd125e5b88c8f19b635fc1a684831bf2119c2b184dd09de13942718ed50dd607240fc85b11816262c58c8b1509b2125c3738b169817137427284e3037a16346b187d31832286460584d9092e1b9c60a4d639dc2358c78f46eb88ce158c1a6848309ba02b48a28d9113162c6426c914f0dd61a342e380ab00be14f43ac85090fd2166a6c8c2ff08ce06f40a88d910fa645626c8cdcf027a02445474d8780860d9c19080ab0042017c8ce81129aff2dc464785c91fd9358e87081391a79336e1a680c71afe1724272834d09c636442338d631c7a0bf40ce8cdb1b0d358e27284ef1afe17246c8846709e20d3427184bd05fe3ba40e481f91ac61f4c353892f1266254c48a88a510f6361c6f581871bf53ba624191871dd206040ce8187033237ec8b78dec9dd30d1476ad01d0e8e1f4c58c858d183135fe27884ed09ca0d342718e39201e3a4c7a78301033a119c7f78cdb90f621d448a8953118e22941b38219064207248c34c8f96e213bc27884ed09ca0d3427184bd19b6120c64784dd1afe3a4c74c8e971cc23a6c2b182ff08ce1f4c353892d1262254449d889511c23b540e48ee90302061c0cc85990b2a395c728878901ae1fa43e0817c9dd313b427284f11d26158c2778e99194e32a426e84e3086e0fec7bc8ee91cad3de627684e509e23a4c2b184ef1d32137427190e11ca21a3c0de898b09b13b562b184dd0b863b5421b81810b3216543c491d89dab13741fd868f233213643798a149aff323c26e834d0906) (q (ReplayFast.packedGroup 6 0x24ec4b048ef929223ba46ac95111a921864a8886091e7254449b48f192a2243a261c8f50985235e47984c291ab23c426143b391ae0eca469c8d50765234646983b290c723441d9401790c6005a430c861002d4136278807f209941f63cd90ee90ff111443f50558f3e433281bc79f219d40be28890fca05b1e74852502987ee4322813c65b215d40763cf90ac870b21041c2501b8f36421280cc79b20f9404e3cd9092a0131e6c84450078f3e41fa252c48d09491276246849ca0031234813480b8f3a202a409c79d102520363ce880c8f631e6c3d847ad8f361eb23d5c79b0f5520463ce881081bf0e6c06f47af8f361eba1d7c395075d18ae3cf862a9fff1e7c817462d8f3e18b2313c79f0c4d3ff63cf902c8c531e7c31444a3891a128a24fc48d093d179e24885e69ff71e8481445398f4214e22a0c7a10a8114ee3d0853a8a7f1e8429f47638ec644f27f7c3132145183e334860e922724ec4894fed80fa062c06790db01153dfe01382e502f93de618590a09ea70f440a483a502153d46185827c9e2713ec26c4d918ace3642785c041227d3ba620387709dab13142678594927b245449e4ead861609ea74dc7f70dc53a46023827c9d0b1f041784e4180b2390272fc6110ce1390602d83d0917f19ec371432b8766234c4a688bf065538ee0d787f09c5f1a3c19a82ec9bf31f5c2be4dd9827a08723a8c3b30ea24154468428385960f4213dc283003a09ea6e5c1f307a136462b287709b0f40dc6b94d7fa3c613b427790109acf0b541e84d6387f2217246cc3b311d623626b0c85b2396217244bc953112d357e18891789abb009c0884d5b87de11f26acc69123a5355e1e88061067a02aa6a9c21d120b42d44824d4d8f4e217a43ac95310e9352e24784d89a8f0e5c81b4d4383ca45ba6a0c7c5101d34fe3eb86a699b741d41b44c8f876e055260ad07506cd302e1a083d096e3200c1a486fe91931134464820888130e5c2298408962f113423e83bb0409251e1a29034926712f425d8d66925f0aac12b48e1872e102246ec3450d1e0bb2464c3bb08f914f63d0853c918f1dc4703849109b122564548212911f2254076895111151bae233836689c71a4c3b8405f96e2017c27284f11ce912fe188849784860bc209ad17d22e5017e09a80af00bd11863d4885c80bf04d45b884ed09ca1bac02f81c903de079478b888f1c7206441a684bf097602248aa887282371a3c177405f96e204d437584ed09ca02cc08d818108c2017c6ba8191034636248b78d8088c3118480181a91c7111860c084611c6e06540d38dfb22ba37b2230c1810322068c0d48cda80bf11840c0805f1c7206440d18f1722de3b6202fc8c709c6172c2b1917d0b8645148e8805f092d231e0c08e3d0322068c78d916f1db9017e44784e3097a1f4c353916d126a017c3a6c8e71191017e6468181111e0d341b3836906420a8415480ab1c1e008400c802300c2017c0bc83d1206e37ec1f0818d04f20e946f64497830239040c881a3162d118627180b308d211846ba8dc71b9e06a48be8dc488c310a4234888f09c6125c230874d22da06a4803474d9c6e39040ca8e5f0ade37ea24bce3922da403a230c4e322fa39048b6901a823704d40598b7109ca1bac44784ed097e12f408d8d751b8e372c23091251b89118627180b3097e12f48be8dcf0fa6448a08dc11b16e2139409a86eb111e13b424b8461200638e480787d722d911865b881350236125c27286eb111e138c25f84611aaa35648038e3d011221ec48a88c711c60d9c19080ab0046018402f91650faa406c88f88dc88c32dc409a811b092e1394375888f09c612f423084e509c61f4c3eb88dd1a82402c2398e5f0ade15b4204895e892f1394375888f09da138c25f84971c7235246a6900f22da02243e687d310f6404c48a85cf118e0d9c1b48321055e02ac806806100be1cdc88f885b100638d224bc4e50dd6138c8be8fbf09ca223c27184bd1d0a1186353892f1262254c49d88c311c20d9c19091970155046e09a80b316e21394375888f097e12f43a6811b1aea37148928dca82372dc409a86eb09ca223c059874d09da12fc25e849716e204d437584e5111e138c059874d08c2118c234845f041a13c427684bf097623744998d531aae38f480d88011cbe022426b856f10f621cc78d891512a2302c463889502360a941b284b10642477480a4933826a2dc427284e322da39042e688011cbe15b44a387ef0efe24cc42e494790b624ce39b8919896238ea46ec4e50f9a23743eb901b0b9a200442d87370962405246ec4e5201617344008c8f10b51d3623484ed09ca138c3a68dc722fa373a447c2ff1ea51d36230846308d2117c27684e5097e1d3471c900f202645b401885cf01121f34208887310ea21dc4a8895312922254435888f11ba3c5c0d785690b2e1fc411e8515019a035c09980ed1db1237627284ed1a96351c027820d09e212fc25d811b02ca0a94067806f11ba3b623a6c46909ca138c8be8fc28dd713bc27684e5097e12f480c8e3f202207bc89290090e9a06040c881a30dd51d3625e84e509de406417f8e3f09c613b480881ef01663734018808710f6245449986a50bd221dc4a4888f10ea254c435887312a2225447188c722da1f4c80e84bf224a40248bf87ff100a158c2e585bf0f9a35846ae874d06ce) (ReplayFast.packedGroup 6 0x13fc26c52e180720c1c04352df8e6a140c37e52dd8bda40fa96dc30b0486135c2b4856721420bc419888e0a5b30c5c04b52d78cf21f3436352d589a244042de845b101949ee93d909aa55b158c95652d3835e4b462b48594a59f1f8c42f52cd89ae1652965c5c922f94b2602181bd012d4b1e2b792c58362426a961c0312583067c04252bf8ad205f28bec4ff22f94af60c9855b0af542760d5909ca5771e6c33752b98fc6173c2cc84d70d814ade09d80eca56b171435252b391122402958c7e30b254abe8798084a55b14042df52ab8d4a410404352a9806e021a108c21106cd4a9e1b280a1254b412446052a3891a178c2ef802d0946128427c902ea277052c89d52a18b92166294fc62107a14a7627c84a0a537412494552998ade082294bc6830dfd4a263c79288a40b1a3c902529585920ae412e929381aa0f42948c7c111c14a3e2ef8770a4eb15b493a528d8486485a945c05509e20272944c27307594a1e2d3852d093d4a1619280a0a5070b3413f528189aa12fa82ec4f720b90f661ec87a4a4ff16642ca87890f7a1dc293ec0cf24ad11563e38455101949ee229817ca4f3072410a524783a6491a93bd1932472222448652758d261362939c30d019149c60e590b4a4df0c3404b526d89b61b12935c12d0a7d414e33d90529acf0b046b352698e821b1a933c56320d1499627988d4a4c70fac1d751f7848647da605c33d181549862a38214a4bf07f40ff83d0a4bb144429e4b6386a62d8a92dc1b301ae05f292cc2650059495e0e692558ac20582929c45f0715372e0fb8dcaa4a3156c0e58161194a08528aec55b039645740b0524f848e0f42926c02304fd233e46788b7056938c628e8e30a497154410a4e91891a3a42924c1c90139491e91c9245842a490e4548884a483010403d82c5018d48fe0a183d0a47b019c1e8523989ea48e291dc0cf01d948e60e9809ca46f015427881cb030a412e04e904b01093d461218f50a46b136c3f285210b35416e341905aa4671a3c82d523185da0bc4147922f88a20d2a915c4df245548b626f831d008a025a915c315012d48a64488878a44f188425148999b862262912c2f9010d488e12485e6a3f71e148fd43e583b20f92910c32f05d9487e27a81d90141097e06b810b04be00b290ec10b0f22043290dc5cf0b31486634386850ee1480626d9200a42f042c08692158f220eb2909c78f07614846067818b1285483e124860aa41b09e413e8605075d482e3a092098fc61b1a903cd910ee21a1c26c5205868a0bca901c8d71221480636286c90fc61d228ffc4f5214547f618786c4a19b1a0c27d8731219921a68a1886900dd479627a91e4a3f70fb43d751f9804e09f2748c6831e25045674883ae821f045400d810ea3ef0c4c13e51f58ace15a447051f38d120c3c17651f183ca02aa8f7c5710ee147b61a28feea3d7136c3608d4b8fca1f746c88d4b0ee1479e0f2913ca2b3062c8ac51e583b202728f1d04b2099478643a808aa3bb1f7c3b851d989b6474e3f186c0a3a3220443a8088a39f0fa43c883aea397217c42e87bb102546de10f80aaa36b11543e38812a19717fc865519f8e0a467a8d8c71320f146b62ef8628a353131426886c4925324a446951a18a1214ea8a1c4f72285467e2f486c4a33b1a0c39886c4a3370ccc7f750478ab605920a6c14d208d465e29b8130a32715642bd519190fa02128c7c771080e07128c5c3211fdd461e22888e0a30705c42b8857320ca0bc28c0c7890fd545f640085bca2f7033c0c78160a2e71f24204516d87a24596093812b0059457e824809ca2bb226c442809ca2b3033c0b05157861a38ba8aac61d0939416e27f905aa2a7017401651518bd2095a8a7c3eb075904d627f8134a287013482e50a5848a429289ec1ab213544de38185c10c2214b41d1513589fa018c19080aaa2670904016512f8ab6058a891c1a5006e022a88bc6a7221313042be509183564242882c56f129943f6400885a9ea7011c7a950e1a08a156c8708160a1eb23444ad50ef8a3a15ea873d0450ab60594870c01311a9437e2ad90db819e059286bc0310109435634790cf89f6433630e86fca19315841f250b5809a0272857c301229542b60a0814907a142962fd86190bcd428e026809ea12713f403180aaa123035c086508989f6127a843c0870002027a842c2cd00f541fe192904c9aff07644a18d7380160272371c67b064a1b8a167c063123d0af615e82cf07a1350e02688732092027a5b8c05d091a3c2a4b1c3fb12c3140c4af452b8de214aa4acc07d22090f9601b8fec841f083c1f249558a062dc24a9c68d2325254601f9108929b13fc897494989fe47424a1c08121cd18563cc86148ff71e4484346178f32185a200c39108011e963ca87a48ff31e5c3fd44998f2e1fe21d1c48b0931059e040816682bf02040af4165810205920b1c08102c505860408160814301fc050438f871e0e8a04dc07f0135027603f809c810b01f4042408980fa0222045c07d011524ee0d58d42924324846bf49378a0635ca490c4e523c1247e27d911691d713fc8be48bb91d622ea468c94d11a1239e4a6891e91cb239c472489d91ce2272444c8e71111235e4a988d6802f254c00b48af92a622ba48ec9431241085e4aa8216922b255448e48bd92b222f2487c91512c5238e48a88e291eb)))) (q (q (ReplayFast.packedGroup 6 0x135c26786fd047a15a42b392f30aca158c18f82f100464ccc25085389a673bc473780cf1d69327674f8f24909f135c26487330d811dde613823d0ad2159c979847b08e611e4264884f0e664ba418a831318fe420419f8c9c87b31ddc1ec4b2d8c822cb267bc63b0ca219545c44c999bea37546f380cf1931332e7808e7b1c463f3c1f28ec4997737c46ff8ddd2682391264ec0c50e6631fc26484d70d82165c2b28c9d0bf236441cd8529007e485a64ec0c50aca0b6464e4b4b997639cc7d78b4b1df133167848e2b1d9a3f941f28e82997712a477d8fbb169639d2654c4ad096634c264ec5290c1600fc3b6932e98ff135c26788ef8f3e1e7437c484f984e08f42b4856725e611ec23c85650ac6135c26984cf11de213c382873710821c0c190833f19763a9405c803f1d72090c17882f518fe00b45b8810b00b20e5488f8c8b9a6e12b42598d3298ff11ec22f8021019a0e6c06a911f0a76129469b8c8b198a31fc67b8c9d0322250a645c367118621d46548ccb1b12322a654c3671182412482684a9195134de69b84a71aa13ae618f9307242d3a9623d84790992133c06291950086485c010839b01aa128488f8e899b6e347270bc4d70992025c00e82f09b1306440444ccf80ca12825acc8c310ea4aa2427c23d11de213c61385970ad2159c979847308f2159426b84cf10aa1bf43ce8321067e3aec99982f11b1212fc5ac85e71b220e6c1ca8cf90a5132f66678cab1ad64d0c65e4cf9808e042a5acc23d109e135c26786fd064211e423988550f3a362417a85690ace4bcc23d845f0ac609d4139826b16b20f4465d80d5021532ee2cb85650a5132de7448f02995b3ad40c58e6e9933385c9a08de696b3135c26786fd0642134c1cd911b0216012c656849d0cea33e46648b591d4a32da5acc72516b232645a58cba96b3033c5ac805f06ce230c460887520924aa404f8c7499f333e42568cf29b130bd442a879d047a11ec2398479099e0c7c05c808f093a3622752cd4f194e4cdc6664cad995a33426c4cd891cdb134c1e180692235362616b83ad047a15a42b392f308be158c1e88ea5242e19d46c48db71cda403406784a71d9d3a9606680d50cea39b2744cec71fa24d0473e4e6f9f1e250c7334e6d8ac636246c68e6f16b339b499a8b5926823a92736d00d0e4a39b47d293411d7139be6db900d094e3fd47444db7895a12cc25c8db69b1b15a42b18acb1cde3a7a6c4c5691b12363478684ab1e31362625984b91b113aee42788550f3a15a42b392f308f615942b184d709a63aec2a083c3025e04a46c8824905e2179c01682751d153aee2b28563099e14ec09784a09d17023c18f484f89ae133c41e884f0df123be11e8479184e15a42b392f30f3e42047fb83210c22158c7458d910f62187474b8d31194e352482684f100aa14bc44188ef07453a5e2538cfc999333342538cc8997f033c4a14cad872a32b46b68cbf03b206345604e8b8f3e42047fb86190f6139be7378887221e0d9c7cc84a91f4539be74584a9209a3a5a72dcef71cb64cfc7874acb8ad2158c5658f251dee1cac78d4acb9d3e2b2c0678ebb031a250c737872b1d2d3aee7d3872b201d2b2e75d872b1db92b065658abf082e2b0274fcee320424d0c74f4c3f8ad2158c61f933b1dea40343928f90a01b3a5476d900d2687033c9a0c18d12853bd677a87251e314cee73d933b1dea3c3499fc367254a413299dcf9106ce23047fa904920993fd67fa8b4b83b22d2a61fc56909ae30fc99d933d9cea12a47394ea58e3a1c7c7354c3f987e1c7438f8ef2987f3a9460285ed1dd612fc59281a31bed301661f8c05082e2fba752cea509523a9a99dc563266e2d645a5933983b23b0a5acc71d0e3e3ada5a5cb59168e105c5a55337819e06344a1933516662c2420b8b10a66b1c7438f8f9e9287487c8218942a10345846ac83991b213fde37b86ef10a9309e11e84d7099e160c3f08847106e212c37c8ff7184742046118c2b0a8e309a611c5530a9a308a65ad04d196a34d49088cc8a667134c0138023003a04c414a5293808e043c086839525254cc699893330caa191c5c25333a6622e2c3278c3ca663194432b864b17054cbe720807a9fef1e7c2b285630a760f0c6c886230a713a2e7fb8f0f243e3a2a996c5670ad2133c1a280b712be45cc0578dfc92bf08f4979895ea657147498f53298cf613a446a53278e4a141a8afc04d22be21ca992c1c90a5a16aa991c3010e1a1a9a990cd7302c14c7e0d29305263b41bc2bd48bd80ba127a45bc55909ce235a2cec8bd116d165e2cb84c90b394c6e0c2830101114c6626b817505e54c5e201840710194c2643a90492612021298ac7f70b51446688c808aa2f7156c8bd5313862a4c4634482f0a61f14748c9530da1e6141a985c87b110e021c984c00101394c1e01382f0a60b00dc0d28084a60709e413e866512891b2e408880b076e1d543d746c38d86132c36547bf853618a214ac02d22360a541e847bd8f7a1efc26c530187f2055a97fc223014a082297ec44509314bee02e891ea5f313740dd8594a5ef217442d877f20114aae01c85ed25554bd63478f78a5e71124470483390661164379902ca5e31e2c3e088e1076e11447f783aca5df1bb440852ed8ea61d8429452eb82d61022974c6830d8d4b9e3dd880ea5cb15642be52e38ac6) (q (ReplayFast.packedGroup 6 0x21ec78c88b50556096a615c84f184632dc27a8733064215a426b84cf011221ec439910f20924114826809f0096332465e85690ac632d46158d378bf2364265ec5690ac6133c250891f0c4632f46c84cc986421cac78883650dee0aac2508eec996f15a42b18efe98470c845958c23006e213c1908b2b184617a4399856309ae133c045887b10e6443c45a9049196e3df46a4839f1b22096c2fc82ab201932de190904d09d6428c04f800d009632dc3958f1106ca1bdc15584a11eed32de65b8cc5873e096265bcd9b1f0a4bec7bb4c238ac63b0a595d21f1286220400191e095831e843cd8c22954b32dc76380cf1e0509d66ef8df31c8e32fc700426997de2fd419a812b0376135c65d82f1063e09a4135827505ea0d0c19084cf09a615a42b381b912be161c0c085650ac608cc0629111154a324c560932f0776037c016804b198a2cac2568e1a998b15a42b18557011221cc8248cc9013e41342758cc499934cf46654c938ad2158c26b90a51b2233246498c3f9a6e00dc6584c27825200b2134cbef17ea0cd409581bb09ae32ec178831f05ea161c0dc8c3f099e15a42b3895f184e09a413f8019005e354491186f70dde08cc42d4d51864206ec0dc8587030236446a88d87846644426a8c3b50aca15a42b187b1078614ec6c3861d1aa1361e26784a51aa334dc63d8c9398ee324c65f8c749a6f022c4399049208a32d464f4269866a0cfc2b2856309ae133c1348d371b220f0c1da8e6d05ba187429d849c9a6f0cd419f90a5244643e47fb4c2797de2fd419a812b0376135c65d82f1063e161c0dc8c3f184e327265dc3990492364264ec243008209fa61fd0bb075e0fb48884aa5808215942b484d3099e01745b8911b01be04a45528d90984f0b3426b812b00822fbc5fa8587184e488c8048ff6985739648268f0c984f134c6c8807322352fd653c908097df15a42b3812b0b0e351c47092f310b621641db87370f61257e1a291b7016e0064011806300ae01841769161072e351c4708d870e060edc3998737203a0c7c31582dd04fe1d5c1d7412b8ace15a4267812b068a29e4996895f0fc6213c8b98b3721012d2e6e484a71b792d2626b84cf0e6e186437e4b458c461292585cdb715733ec42538fbc9567226c43c808a94f3135c267879f0f3a1c0a3bbc2fd06063d8a105c2f71c2104ae3bb85690ac6134c53c8b0b0256114c1729165041504ae5858a790eee04ac3f08ab30b2d04ae2b4856309a62ae410583cf0256049c84082e100592ace3bb8583044e15a42b1878310b2200c105812d15652c2e3bb85690ac6135c8b982f105de0e64124834304160f3c0968b4494f315a43bb84d7003a29e48b982f094f329e458587770ac615a400e8b21041604b41e783c309ae45cc8b086f724462d166c887e10b2e1e0c5594a798eee158c2b4801d1642082c1e783c309ae133c13a8b371b22177c53c87370bf21bf419a8e8a94f3158c3bb8569003a2c8410583cf07862cdc6c885df099e0bd453c84d7168a1bf419a8b49062a155c5828cca969309d40ac4b4584ea1ccc0ac4b0b8ac61ddc2b4801d1642082c1e783c309ae133c5858275166e36442ef86f90e661cdc0ac4b378fc21e342cb4b0b89ae13242678b0b0dfe4ae419a8aca965737fc65d80cf1be12c8622b845322c12c2e39d873315952ace5598aad0aaa30aa559c5490a962aca53cc5630ad21ddc26b84d314f2165c3f187e122e62ae410583c3079e04ac0938d912102092419a802d05e22b2e047831f0082031255cc3c908ae420253cc7770ad2158c53c8ab904160f2422b845321012ae63bb862f14f22ae42c185630ad22c2c565446f86a60a1c2374b0f89d60282585c4d3024e04ac1e783c31b22092401685650e7614a4582c03f00860312565c85f10b61ec440183bb04152b061da87b09573089c3bb4aa58c46400254fc4b11f5529e62c187770f1a1e0c1138a78950f133c05c849f1b6d29e62b49173109e158c267885910be200c37686f30e76082c6fe812d017240046db4777984e165c3bb85210f2229e439b8a87153e12cc75f4a9f847a2a1c54f85690ace4bcc2b184b3031a2b04551cfbb03b239d254fc56909663bea543c23d0ad2159c9798f01150e06347624a8796062c3c542c417164d29e661385970eee1e3442787910f0614843ad8753047a15a42b392f308f611cc23c85650ac6215456586f722c237f401380230486091c05c83d105ae04c429c861d266229e47eb9331150929e69988a87153e2b7453c8b0900da09446ce4a9f9d8a2a8c54f855517e92a8e0718ab0950f2cac55c8bef01c63b12542cef51d8a2a1434d8aa3150e2cdc2aa8a7a950f038c552815d150d2a8e5858bdf02ba2d22542ca85160a2f6c0ae8b44950b2c840718aa302ba2a12565cc270b2e1ddc3c6884f0f221e0c290875b0ea608f42b4856725e611ec239847908be135c26484cf0dfa0c8419f83d11696465405c8e1705ae0bd43378ccf187e2b2a5a5cc270b2e1ddc3c6884f0f221e0c290875b0ea608f42b4856725e611ec239847908be2d2c69b4acb89ae133c37e83210ad2333c5658d8d1cb52d2e26b84cf0dfa0cfc1e88321109e15a42b1866d199e03146a88acb16963272656ceb51de2033c6564d5189ae090c17882f5099e1bf419f83d10642134c7208041005a04a48008c3e9a6f) (ReplayFast.packedGroup 6 0x93c128843a803300649264b4986fa120a582c02704fd2b9e5388afd01ce2c4a560c1d921692ace181808a950f16cc22d881094f3398c73e85ed1cf5257e29e929d0a752556212842b08322f5a1d0c3a10b0e2b942058ae88b0f0e8420784151729160e18c92e88727033c01b8ab302c90a8e1ca82a307262e7420e8ae487432b9c5c98421173d0e4e1518417082a2bd2151c397072a2e8c5c9842f15cd09d63bb8e1882ab1f846a6414182822eac5ce840b174505060a08b9f082e2e520a0c41108462e4a095c2ff1f11034e25a80d1895e3eaa034c4d700d204ac3f0814101a21cdc85282a281a3034c09587e1028209d406880690aca15a41c980c5068a29e46c8815512bd0e4e0a3814500e2037c560414182561f8413a80d10fc6159c2b484d7099e0c7c0a0802319761e843cf8c7f094a1cdc64542758ad2135c26783350e762fd4117cd470dfd050613a82ec81a304ac3f0858701a613248ca914f0256161c05c87e10b0601a406985650ac6133c06881410292010c7fd8113004208bc24e879f18fe129439b8e88845f29e44af8d91169205563118b0a81a302e406985670ad2034447083c7191d0346264812b0b0e465405e80b90fc201a40688bf502aa1e7c3778d910c32177c31182db26622a920aac0d302561f845fa85871c2e0b8426480d1232a1f8c05c806909ae05546c8922302b21cdc0478955093a0fd433a4155879e0ef40aa412b81a608dc06980d1045e04ac2b48567074202e42b188e9099e217c42c91110e6e1bb48b08023150e1294552412b81a603441c985690ace0e8411b812a954b2d2c2578fb0845f165c0dd822e92bf15a426b84cf2102351c381495589a6048e091811f00590a8e63f8d9084eb0cd41a1831f11c20bc212ec31f05e108be06880d30ace15a42cb8393074208bc095c85f22221ccc6fe41059c8200b2034c06900eb12d468240698eb60e6426b839705e21db4034827505ea2fd41a2832101a615a42b18075020a02e497d8c831962068c61f410598d6313c629934318a101d60a38c5a80d31d6c1cb8bf5068a0cd41cc84d705e20f041da83c3072a0e6c06880d309a60a8c082807521320b5c39b825d00d21874336407580ea04aa427c4eb013d04161da83c3072a034c0828c9d1b7e011c0aa410585461d6c1cb8bf5066a0e6426b82f101a204ac68281050bb7346425b8c5a825702e418f41058e6e19da068c0d30aca158c26984cf0f360fe40958cbb01a206e40a381410f623fec39b85db0b2e041407b802d109e25548aa806892ab135c1a2895521020e5c1e8484f89ae133c30f833f0df9176e39b879b09ae133c41889370dfe1be419f8335093a18745828e6c893b0cfc1a183d087fb0aac5c142758c0e0c4c30540d18256034c1fc879b1976159c2b484d301a206ec05c8155213e0f1c09188e1005a023c70b40d187f21ec439b85650ac63fec3cd8cbb0ad2135c26782750cb61bf424e86f9066a351c17883fd068a03446c843fda14a17e418f40d185ea1cdc26b84cf0cb61be441886fd06421e6c2b280d1063e324c29481810b2d03462b285690ac618042948597030230fc0688c7484eb0ebc65d84d704ea36441cd839707862fd41788155066a01d418f82a38fc6213a13ac619244504ae06987e10f0608b42cb4075958201d464e40d381a61d5c26784d70ad2159c09581b90376257c2c385650ac60a8c1fe834d17b604ac2b4856704ea0ff42ed830101a6133c26b81b90376257c2c38d870f4e308a2edc569099e135c2b3812b037206ec4af82a30bb60c842b18aa48bb70ff41a682a301a61d5c26784d70ad2159c09581b90376257c2c385650ac62f6a13ac3fd069a0a8c0698757099e135c2b48567025606e40dd895f0b0e06042b285630bb609d41908bdb9bfa351c47083a10e060f1c1e280c50f4e18ac29d88bc8bb70ff426784d70ad2159c09581b90376257c0c085630bb52b062698f0a8bb738743928dd709d6141c47c8df717de38821fec2a301a6133c26b85690ace04ac0dc81bb12be161c2b1855707fa176c3d38785158211ec19a873b25b6216c6a382ef05ea308c7128bdb1bda37946f88c790e3a30125edd2db0376161c7058c79073e2f6c5f2841117e131e62f68e22984706042b48563184612cc0dd81b90ad2158c2ab8cca985712cc73d4c239cea02244398efb1f762fbe822904909ea35fa560c7511c2a39ac75b8f9f1de63e8c01b81d906123fb23a8c4b31f21176e15184cf09ae15a42b3812b037206ec4af85870302158c1c983a11bfa0c8469943fd8ad2159c09581bb0b0e034c3c0839305460e846c38dfc8743351c9798858872711ec39d885e8547034c09585870e66213c3c0823310bd09a67c781d91ccd058e39992e881a7133c26b85690ace04ac0dc81bb12be16145f78bf5066a2b0465d826905e20c4c17a85870b0a06e40dd8181109e2b041908c231bae03462b48df70ac615a464c85e91c42155c90f81d91286220400880030726033c06980d1112e22bc63b8c791bca058c6c8825904ae0ff41ff85db07ae0e84151875098470c8461185690ac632b2611c84f0642308c61585f9193e3642615c5e91856399474a8e5100720aac1cf808b1162096a615ce7b011221ec887872b06ca0aac7314c23909e17a42b48c2318563bbc6668ea7007236441cf808b0bf2))) (q (ReplayFast.packedGroup 6 0x14bc27685a6a6c30104166824326bf180413e535d864a41ea1fcc3f90f5d4d6e28390f317e94d661928942a6af13e426c535581ea00b2936c68924d9477e89991dea6a7013491c535189b2472624791c8a69f137496481bd0086035c2b48441021a166c3c583eb06220eb293ec18324f94d3618e86c8a69706c47a2523b826e060c91d53498f061eaa9a3c06f001a095a9a2c5e920a541ce347873920e54d0e245855909da235284ec56f21394d0634482ec9b7b13d46de5173826e29aa65bc4dd196d05d60ba91729d77074c27a85591d754cf627a809ca4cb1564932470185f2022a37dc70109a21bea99dc0d702ed44ce246806722654bd619a92f4a66f1e440839262a66b1dcc32987a4a66719ac846532d87ce4c763c583aca60f211c1f99058a5b7116440847f990361ed43fc52d1a11a09fa8afc4eb22be435a958d2b3243d22c64588258a53b172c11e52878a0e23ec47c88752092421a928c79120a1160e39a8582a44b1e14912524d80a2014c468523d889a1202913c3ed075d48961f687b0a38b0fb43c283aca37312342478b9ea17f0fcc41e90bea0eb0d9c83a808aa36f0da483a8088a3231e0c304515585360d2a8a7c80503e2170a75dcebb0b4d44464448916a13f14bc5764ee38142348e95283669a3f11a43ea882c97eb067c04440ff81fe3efc5fa8db1094e3ecc97d8eb8952f1474763495b83960614050888110ea225c042800302bd03fe7df8bf51b6203fc7c987051a4234946918d1f1fba1d143a384e9102a3c4402e8a971cfa0c9478988fb11fe23e4887893d20924174050800b00a2014c0e491111fa213e424f84a10a6e184431086610dca1b8422386810ff2256c46883d307a244ec84f8e25007a01ec09980b91e76054c0e58ee31e06100c8ea513b86ca0f6c1b3511181fe3e4c82e800109d20c94050887517ea36c40e98f3b2222021c87c511197ea36c484f90f98172389284fc0ff05fa3e4a84cc2fd1c49420617b86eaa09f06d404b4f119e223efa810c2fd201b06a40445001807248927fbc62121053fd615482f906d13fb6031802c9fcb0bdc6f24fa78642471a7d1d143064a3e12560c4f515813e6624691c49f0b4a941b24e078ee2381c24892e29eef13543814dd988ce37627b1c19b209d3a2e2348e8a87eb0fd416b4f258fb61dc277ac3eb07552a5e03180ad0166389479d8a971ec63c941a28fbf0e0a3f74274850721e63bd27b1cfbf015a389403184fd0e0a3d8c7ee84e90a0e127c47d812910ea2dc47bb4f63868a2a5a792ca971a4234946054a979f7e02cc79d80ad1c4a018c27e87051a4234940558a971ec63e141e881f703fe3c0c7e8818509ce3c942834f8580c613f407f84a10c4218943a24f779d4a3dba7b1c06309fa04b424f4f2591f63bde43a8897010a000c92b4a9780c613f405581c901662a5c0568f3b1c4a3bd443c88a91dee3c9403d803f1d8d3c9679d8e25032e3c6609c82149def04cc0a58ec7032e085277acea5220e3dbc7638e19808244ea54bcfbf00c613f425086611d7103fe07f80b518090e1e03188ff1c3224f426086dc81ff30147df8e7d09d60e1c6908d250176389478c88fb11f221d48248ef51f924c14763803f017e3cec752819f1ede022404282f50002000c04e809f247245740e483211fa23c0c77b856f01ae008c84d817f04f203fc1d28a969deb3efc73e84eb01763c6447c904911f621d405f8ef49e333efc789c7050a0d3c462538fb29e1f100c1754f0d8a5a1292785cf470af93bde8838ec7008e02740e58f0301ae3de412184d500593bd679d8fbf1c4a441c7638e7d09d63bd4000819d01093bd691c809d1fa207240e585631e0606cc84d41cf80a2073c04e4eed81ae44f42b887f1243a148c0864ee3830206f40db81b11f923cec9288f029dbb008c24384a09d9f01047a84ecd8bbe189a75dc9171112027275cc4b31fad3a9601c8303010d3a7e1928e95a0ee0222745c7d5086d3a2644088752609026e0e58219114a228c44b90490142026c25d800b02c13a0e06d81e302f139be1f483aa9cdb06846f54e5b8572090413c4e5981aa050c0884e47a0de0222722c6050bfa1dc2715d30d2609386627e88ff11f224f447885a90b4a072429680ab094a0c8430886e49c2f139c2834e1189d2139c7e94e018fae19ec88c48d98722110c46c4dff8512185e2ee86169be713a43858506892f0c4c24b4df192b61fe26f3c60109be0c748ce4de588ce0da26efc55b031205826eec1a10ab237e26eac19d011537267a186a49b7b156447890492472074c02592869b6f136c26b86ad0b35367618080869b3712f418386a49b1b14246c3c12d0a7535fe30086c29abb15f46a8d1911219353698e808a8a4f1e242934d4991c20bca699d0d9010933362b185c92561332e98e808896432c841044cc980ce489a65ec065247932de0da92d0996b2fbc4394c07980e153c6074cad873e0bdc5724c99870646e2649c19117dd323e95985069917009c00e811098eb011c6ae8280987f2edc2a98bae9847090c1404be19b7e0c7a573c37305d92a5e201932e81cb2b9c54b80e517c130166d88bf5896a3efa5f0c0e317c12a5e54b8a7097e31a3c553c48d1e2529be1cf8a6e952f2a5c0748aa697cb018c27e849e97b713ec8aa4ba387e212025cfc1250a792e4e1b782ea9697) (q (ReplayFast.packedGroup 6 0x424a230d09708c101860309082a9271f4c235843aa9230e5c1cc82f29e2b06a40c88f14a8131f4ca04548f878a18b2a46c4f511a9522e3e89408a9131714a3654878f1e498aa42d06d0afd520e02e84a2a90317eca3fc61b0d213b3e1628ece98df31bc63683d0a8fb32f429b84a4a8f71e7437d54798ab215e2a3bc30b05e151d6384867b0fa6068c88c54098e1250227a9c5691d0606e40238569227a035c7a954738fa6064488c54718f361e7442e5133a2660f42a37c7f310b551b633d870b0d4d51ae33d870b0d4951a68f7817ea8cf14dc1e85465898a16fa700c1a91c01177e33b86750bbe1832a31c32106160e2a839c4fb0c3a41ca6acc063093d1e5e3cb87990db9138e1798d5909c5062e0c5808492c3351c4b05461859a01045b880f500f5517e190907a9e8b06cc7a2545d835e4f12a2dc1b90b2d51660d785692759515e6e590929a6706146999450a8ab1244122802ca6f30e5408846818e464de22afc6810abe2352a29c56902fd51460c29256a89f1c2ca26d30d010d512e36785a4a8931e1c3065077a0ee367286fc4e921bd511e34982eca88b0f9c1e854438cc21d12a20c39707324582a1fcc7f228950f627993a281db04ec0c780eca877036429154398b96158c4a45437836e042aa1ac50103de02aa37bc6f30dee19ba86fc67b0dc1258e8bd896321bd50ce29681c926e150c61d2810ea85f14f42e345c18f421e742e0542d85fe1f5c35551778fae45daa15cd471bf944e62809138a85320dc816542783ca38eaa12c2831b7d4cde99b83af0f16165aa11d02f0949508614782d8a83f112c23f51db830e04dc1cf91da9eab11a47aa541d8fae4f82a0bc1cd282d506e0e4916e9aa737740d08d52a3af03348eb4d3d839a34f493e54198f1a148aa0bc1870425258e0e48962a7a304e49e8541591522312a09c44f1021477e02391de9c0f1f6c3f08e06a823158ca0853998a060d1449b9399015550462e48594a81f132c8e14de58e4a0bfc6f253e9a7d239b2a06c18704394a862b192a0a817187425254098cf61a9aa03c5e9225301141889128a80b0bfc3eb91178342445aa01c08127494d8e2ac9362a8031fcc3814167804e03340b352038102480a67cc14b19f1480e2b0920327994ffe06d802ca7fb0e541cc827ea7f745241b253f9807e050c06a810ca7ef015c4a342b985920ae41e853f58a5e4f329f9c35906a22d9267cc3a519f11bae17f86eaa7e300b406a8c0a8263050c06a813082e7049c0b953ef839a4f8a9f6c1991bd54fae6e5916ea04b1c643959024a53f254494f84a0a79f010416493cea7d30d9c9f3c1c922694f960138278a7c7061c6f543498692424a8efc1b322de035c08981f303ee477a9d7c4fd275d458e40089369a7f0bfc69f4167a2c6059a9eac55b27a94f8610e89050b0123964728934a7bf4f2c35553dd837a46529edc39d01e14f6600880f0a7af13740da9194a7ab06242bd504f89ba413a9e9c34903fe40d2141c2bb05054f460cc821ca107187c84153cf874a09e2447c13724fa060c067888ea79b07342b085a6a7974f2c1b451219bba1f5c89053cba1e2230a9e4c0d7036204329e3c1b5278b15a40bd53a381024e8a9c4c56f27114f0e24f902f16e14f06226847c82e7114c0b98204a77f06c499d53bd88da0da26e4cdc91c2d4eee0d08ddd120a37aa9c0c4dd27014ee60ce8218a5bf1a0c96f525b8ad2496a9dbc46b04314ed60ce81a31d5d496602b8041223509de13b9258a3f3006c8fc4f4d833a06a47a653b38ab6064c2be53b18992135c36353af8f3e1e8403184a4a75b07940bd4f5783523d5a9d5c5090a4547f634491fca7531e7c252520789b6481a9d3c19f23254e0e2629382a74b139c9d1c56111a94e8639f8d7ea73f1a2419982eea73b0e6c1cb817ca7371a24360539983921fcc2d4539784864e528f7c57323dd4e56178918705d94e4e43a938ea723132426b86c8a71f23ec70b4f5383ce44cc7a9538da61a02129c5c50101554e2606b817ea70f1e3c1d653858eaa1d9430552bb8f3e4aea96fc61d25bd4db684b838aa41f1a241788497241d4d8647988f89d3713cc74d52a38f0e182a25ec4bd26d93bb60d58eec9c030c24700446f87b611ba8c1c75f254545760c4915ca1cf135c8c150e18102439a843c08121c1255627590868b0f25542c343e58ac20f921c9c18b07254ae626d92b8a5570c1c95546e38e1a1b8a892c07d224941f618c907ca29f17348a7533590464cd26eac0311ba936261848d88953f12dc54f40698b9e01a296fc33b25bd4bfe22b92fea32f01948cb50718a0641c2980c31326c1396601f8e589cb7010472d47f9887e1fe26ffc6371bfd2d1627d8b44a5930494980510583d2441286fc18f21bd185631b8614a447137496444978d12125a348c6912445429634590a4a05f1e8481750298f0240a29c1c4d10d8d045608a827aa70315a4553507d85a61cfc020860104fa1b0c3f1802300f641f433b537f824208229bec4f9091a499a9bdc569035e16629bcc46d06cd4dde225834aa6eb1c3437053738d121b1a9b8c5590b4d4dbe36b85a8a6db156436886d91c2e434c2d4536b8a2a42429b4c78f0c0d097e01f80d7028e06ac05f807b02160fa412f82d8a12300fc0a39090a18b431437c53678b9616528b7c1b322dd4d96422907ca6c7) (ReplayFast.packedGroup 6 0x46bc0bf44c38986226a53fca7f1906130c4518abf167605dc44d4b3b9a1a226c0d88cb11a263d8c62d4abf8176320a540c03b198929fe64184c32a2602ec44dc4b518a51a5e2538c88898713ac0e58a7f098632440c4855b2532228c48182150aa215ea261c1cb09d601fc6908a810306033c686855b22ba377c007889b208a23f426189030d2e141a541c03d22a52a0669080bb15011a5e34b857c95032a0c65c8a8118a12a0e0e584eb008612d463481890ab64a644518903042a15ec099851526f12a0627581cb216a412447c88812346013403f81890ab64574283857d00261a5c46b4a7f877e0f0c0ad8201190634840e58a7f07320e5c1ca830d22ae0bac9118cc106e60ddc3858b41169e107c5a34a7f830603840e583b507320f0c1cb80bb029e29fc18b80451726527253fc0bb072e0e5455f80911676315409b8a8314fe104c5404b3b873e0c1459d4abf872a2afc5348137073e3152a93c8f91be5525e1cc8397292d543ea908ceca5334124822886082ef0efc1e18397073605dc94c939ca5374a6c4394d13872e0e6c0e481cb03a6331c7738d1298d748e404e950f18d554960e58214aa470b1ca4e552187320e5c1879310aa3f0c848b054d1858a5342a8dd51b19d954762558cfcaa3702d4a8b55198f9a15f2a8bc4b518b5545626d8e90a2a70e641cd848d22a5544e0da9508aa2312341cc839b007e454aa87c1c91dcd055e0ab810aaa1b033c8ae55098ad24e72a83c10d07d6044a903c5ff240d5416820946aa9d3034c6d354a1896a2b8a024c04928e6528405a8d70a94312d402440098012003c99443378e8614dc298861b0c420cdaa39cdf3259323ec43a91df833a0c240444049a9e63eac02480b51b51446645182148093012470e42bf834253a2024c049057e3ee47a2c13d2586067ca494d5983f2420a15fc2bf06512b3642f885b0f5220141e842bf80620afc7a28efb030a021443c88a900c613f49d7867b1ab2128429b85310c42186c8ef813d159a08540e49504959b3414184947322323f0c3e685c9212e2b328efc7050e1234147e18337a12e17240aa87710ffe528215fc031057e3bec0c2808510e619ec7dd95091df50afe03184fd091a1b3405a80d7036645bc0f982bf1ab2128476e853b005a1d643b5851f008e18a41dc8157075a043a15fc67b033a45bc0f9803109fa1a546ac82bf0a761c143a1851f0bae541a15fd16f03e6496c1cb81f7275e0afc0d9806309fa02d46ac84a10a7618843ac851f066e477c2ef92c907da043aa84d0452a1250f2a85c3092811542600992571df551ce1849472aa0f06cc2cb87cd06124462a82c377212553f609691a10b35524e43c88a929260852a64c21526e223c445154938392420a7fbc4550b852b8e2598dae8093012438584e9016a2b8c6b894c91af92b8e25a80488b3b066c70f4049816a36a4024832989723ef2024d4f31f5602d46d48e1d016a0ca4024859c959b216c0aa94fc8b3b00c42468063223613f49d793b50612021443d8877116a370c75f8f67292604dc8ed839f0e86537477d80cd002200b4458825309420a5c2f482a1066619dc84987a91b950ca605a8da906520c2470e43a7874e180c13d4329858e1674366834d0666090c7bc830b05d61a4c069909308120e5c125862f01324ebc03190931fee4bac0fc8dcb236a0f4c194459da76a06646f64329959a2b8c57b8287088a0ca42ce82b0866f372c1e88337015534de2ff8d36aa07133c2cd550191ea23f2a7fc8531096164a99bc3eb266d533e0e6927d0ac2533aa7ec7ff0ee153ee2809266a9f30fec0bf54f79b2e12ac7b354f58e2a141aa79c0b529e312bca77c4a71b5153b60fc9388a9d7069ca74c7d70b01539e3c583b0a9cb12bc6d450f588ca43d244ec89d24f9538e0d2912329c341bc98754df894e3f029cfc30f273d4e960c88916956715840e6818500fa13cc6998085002621cc43a88f1274a23ec2d486cf1c2d245e01c8ab2913b4f3444e8916a4171344262920aa56b17a495a54dd807606641cf80eaa9273afca3a8fc291cb2394a4954db894e386aa6cc5d71865535e8798df2a9ab129c79854d39e8637a401d8e0a9e8700e401b8eb09163068c1cf88b1011531f67a1946a98f731f463d83d0a547124426384d50d8e4a8c36254d180825272a67c897122216a2754c19103523aa2a66c60b0f1e1e3464554cb8b6214eaa64d30d220d531e2118af4a98b133c2628ed522e21662a61c3f102a5530628f80d902193d4e23584369e1f06e47a942b785860adc1e84d7386623c3a430c1cb1ae6377a14cc23f10c10a5614a829907a152fe1cf8b9aa97b064c5f74e859d0a4e52a5dc77f0fd552e606b81ab02f952de18786c6a6cf158c0dc9366a96b1f5497254b3839a395aa58c4d70b35397e2f48e5ea95f091c17954ad8faa1602a54c2c7295152ae06b81ab021552a63008f50a94f1f643b8549ba092526a3b0c7610a454c5639f91a88ebf0c84150838a8bc313dc2b081d92629041618582c500825274767824304f24f3c3c786070ebe12443b285e1272a0bb406b83310209529622786fea947114c10454a18fb6216a9bcc39b26f1527e23b838aa93b0e541cc8278a9370c840505499a0b21ebc3c1859aa88b0e54a225497866a4582a4ac80111970cd44654e2f9c5e008c81a50838666))))) (q (q (q (ReplayFast.packedGroup 6 0x551e17d8256aa8b1be48628d40a64719ec9915543864a44aa9dec729277955061218e84a50b13dc9424895912a2212924d24922dd54fe03280db093e04b43f8553daa7a3f5c7ef87291f2554f6a9e8f910e363e5aa9ec7230e3e3f6aa9dc1a9122d54e601c8086a247478c891426984d23bc2a9bc6f308b22032a9acc791c151dde1848776aa67478c8005531861203faa97ce1f0a3a37a2a96cc49182e312e6248c4a983b307460b8c492a59307640e882110323072625c82718953126414881f189154b640e8817183131264128c48aa570db41f7941eaa5303fc17f8e12aa4713c47c2cf85013d50861b89420aa3700fc77655138336491aa70c1d922f6410c9455277a60a0694a705159a74e067c93b890d000221f4960418b806e456486c818a994b07346378ca524f942de0cb90b7220d486e3f1921a91fb074c2ac857b120624348369049115a23f4050821906ae385aa87c46b04394d5e2b7848d26ad5426021922aa9a34e14360549b808606dc91554958ade07a40d68179003648aaa29c8f90a0d51069f188a5114650de44b904910c150168878366a7e319ec3868d3ea73b07a471d538b89fe525287ec5cd21f94a3e2b5856d09ae13fc400873302c61b1437c87df251d4de6392850711f6468c8789404a67b1c642748506a62721e445493ee95c302445704ccd89b63332988c0572715179614b85e50c554c260e5928aa213022443d88790b8a41b488486a8a27f090c9f84b0d85fa0c0c7ad4afba7061bfa3b0c52501ae33e43a9876f211601047208761020e050c1e882b9048209fc016878d23911d8629280d70ea61dbc845921d239244fa3a9c7530ec11dbe3b7875b0a45161e53a8aa1082a2a621d0c3a10b0e2c3457d840d15f92c3620f841316194b6634285e6a2fb0d148664e558ac645f472a88eaa507136c3f18162a50306dc0645205832602128dec19105fa022a8d7c5110252037a8c2c04525b145ce026933ca0c31e0c3d74fed895e36c27b1c14f1a093b9e6b78c9f1ec6316c0188ee7110221d418480869dcf3d8c62d84eb1dce428a7b1c0bf029d3b9e1908399072e0c2c1754ddf80c613f42504d6f9a42543c1cb8497167631c466f8c832a2e40044399049064231dc68c834d07820efc6b78c9f0696413497d8cfc9adf02cc0a7408d87820ed4674808d0c020b726b6c75b0ede0e541cd8523022535ae01f90609a6b0c64163860104f502361cc8395063a48b404682809a270e541cd8043286d34361cc8395008e09fa674c399072a011418e827899c70e641cd848d1fd933560d79508998f1a0c26d92e2995f0e641ca8601250532569548089195e06048304c7b872e125a638c689292131ae190944098a30e7c5ae44c3896e32520a7cc711a4231ac2618c5107320e541808ce3029e337c92c8041091a33f4663887b0b8a31ec166827f0bd251ac6744cc798a2053c67184c319be49642698cd518d60c04044931b03024e74663414f829e45ac2614ce999a2349a671cc5119a231ac261900110ea23ec6f98d2699a30e641cb9204998b23ec47c887520922552661c81310a933068c2903498f712a468c4c778e5644aa638ccd5029e0f041df83b507860e5c638819d0332061c0d08c7718f6496c6484c718986335423383990d120e5c1798321069a053c06383451906269c261808910f6443c1b387191a4d31ae0a78c8298a3053c8de84c2934f0bd40abc399072e4c420a7cb3b029e2a0c2618cd51a4233f439284e5015a327c6898055013a221c88786eb07320e5c190832522c2349a0a7c4c318a2269c048808f076a0f0c1ca839b02ae053a544c42116cd269e261834d01922cec4d3414f87860ed40a783c1069a0b5c66a8cdf18b632c41548c6b026e343453595130306331a4d3c3b50782130c1a68c5105ae0e641e1839b19aa348466f8c5b05f60aa44d384ab19fa018c0168043029e32c409b8a8898a30114638911b06223142644c31118a931c61cb928098a3130c1a68399072e3142637c1831e3131ae0cd917298ab0f041df8399072e0bac178868f0695314e63982a919d1314617580a301912e4e95286ea96770e641cb931294ff0c5417844c399da546c66a950f0986327a44dc317008a548a261c4eb0986226c0e5818514fe545c17a94d119be0bd41cc839700720214439949b05d52afe47d930911f129fe261889b030a0224a8b84eb039621cc824809d0096022443c88a9096608540998b3b1a3200fc169807a9137129c53f889b14fe130c275817703022e4c4398875209223ec55f8c5118c2314c02584eb07820efc1da83c30a0e37cc38e8c73123e31ba629c397073631aa628c4eb072e0e6c026915f214648e40e48321096e05fc26b856f0a0e34d46b58df30e0a433c6b74abf98e201348af923903922afa5c9c18121ae02241848c7094ff130c53f8873172605dc0c08085011200bc01c82f522a653446714b9399a24b8466194d105ea2d1e0ce808894ff13ac8248a7f168e2e4c04e4b47968e2e4e0e48b92968f130c5a38b93998e0e5c1cd9452968f00041df83c3072e08040bb925b0302021443c88a916773c646584abf872e0e6c6688ee71ad929fe74b8d21098613ac6869511196238ac38e870b1a324bec69344c3990602ec53f84eb09862afc0268c5a957f41241cc83970736027404f81c90642) (q (ReplayFast.packedGroup 6 0x2e041b44a89872e0e545448c4510962b4c20b841d15a12b4e1cb839516ce10bc5694a89872e0e545bf840f15112dfe1cb839515a2102c5694b6f80aa13c41928f849097212c4298b7e96d30e5c1ca8b69082e2dba5b6c397072a2db45c0c397072a10442118b668d2f130c3a386951ade359467a83bf076a0e5c1ca815708fe1adc2348b6916de105c5ba44c389861a5c2ed8d0489874ff42618a830d2e1c146268b810d2a35bc6a78d3118d642e402a952297031db43ad860701320d341e083b51702322416c4b818eda0f04541862b0eb60ed43d88b811a3131366688c9e89871a5c68c84c307320e5c8b086ef0dea44b465444c38d2e31b464684c3189931b69fe86970e0a31b46b78e4f1a9e31ac83c4c6da7fa1a5c3828c6d1a9e31ac83c8c6298db1a5c66893fd07320e5c2598c6d195642bc0268ca310e54ff6a4b8ceca1731a546b78399072a0a841558ce5008242e413c51e399a23152869c63f149d393e6b78c629a4701149fe46978d2e33cea8b8d04994f139c28390d30b4d328e824951f109d1ce662d951d1a091a5e3988d550e6e1ce4382869700820b349fe85e907320e5c676951f1a5a1f4c2348e4f0d551a5e39b87390e0a1a5c0568ca3192a33d2651d2fb07320e5c8b08321192a34c46b28ca7193741342348d22992b02e40a746978e721cc48f192fb1aaa0e641cb916119a20c84a998697192a21cc8248ca3193641346794ca390ea23ecad08ca309d64c9a64ac14f072a0e6c9708c94ab4321cc824904d193d54ce67a8c8d1a623394a998ca6a3c74bec6aa8399072e00bc8b08cd106423a5c67a8c8d1a62329c8f18d9cab3f1f2c8e4559d88960dcc2424afb8d062bea2ced59b1c0a16746f450c1ab3a4304755559d8312066c751559bab363b040cb8f34ab37067c0d28eaa9d5300dc754559989a600b2a81c4a71f6152c601e910aa4530fac08381529eef131c26a86c89d530694982922901e537d62668f769bdf009c1794de389be1b02262c4c52a0533de0d481951be9310e26284c90b852e16226820481eb0fac07a8b84987b06740c88ee49877132ca584c39a9423ef25c5c30b23812e26a41849f09f6121a5c3cf010322388a598c79b0f3a2152596c6010ced2b7e3ea87d31f912b6e5c48cf70c7e195c5c3465395be194c56d863915b9194e3298b2c95bf2b7c598863d165d2e2667b8c430c862e2a322c5e90c8a5662466cb89119a378c0ca8dee919b06344664b8983463aa25c2c3af0eb2037a5c0cb810c6a193c3258b8897032e0431f864317092e065c08657187518eeacd863b1872194461d463b8c7e18ec61e559b8c6a191c3258c428c8b193432289baab3326f452e8649149d565e1b98feea2130c243eb910896532b1458f85a316514bce3e092f2ab2b4d547ca870b1f154d56392870d1f81426633d912485230bfc84c410382064d52146c291051903b6019851d01d9062e2b0818aaa37051ca8d51198306072c5f79118a6df074c2ac84eb110223ec48880a126de141aac9c05d093e14dc0fd929eab2306d4915558f8d120c4c24b82430d8a1b1c30285fd1d0a1f048e487710ae21362ac6c7ab20321dfc3605157803a455aac5c1d32509562685586fa85330a64179411b866a046a978c7c125e21fa2146c28d0059561e3e1880a84b71cf412d558589d21c442835583851e0d2a833c50320cd54162e787e30b2d529ea828088a59b132c9664127a156116c10182091a82049c0be52198d120bba12dc25b24321f7c2ff86c284b71b1436385ff0bf2529a12ac03500dd001612d800504a956063e49394aaff17b47e35577aaee3ce2abec76b0eca15d2a42d485126155ee3b587570a4555e60e981cb1e4555de79d85ed1e5155d6331905492bb1b347ff4941a05e00b424d812f0a7d1cbe36b849989321cbc4a0895caae7193c1288f6caa7f0f141db82d6aa4f0c549115351836246527ccc4f91f311ab63ee86ad0fca4d42a51d16f24b606cca9f94a2a4234ca4a935043a422410c5604c7d98fa37caab8c1d31e3155be3449396aadb1434285817c973b48140c98cb4972b2e745ca843108562fa25cacb9d175610bc5ca4b9d884a10a42108b9caad70fa498e5569872a0fa41e8556784ce47125ebc42d08362f5a624c23b08f92f7e20384e2881b1034213841f17bd305e60e8c171892306aab2d22d2ac706ec0645561861a488aaafd2392abb4acc70b555b80c650d4065547780ba01ea90dc2a9055e3db260ec7f318390aee26d921a80c30aec0304e2f868a38ba812c7252049223e019888e8dc713dc37152f98b964be2122c5fd048949ee06b927a995f010465743a785960e9aa1cc24328ed07c60f89438a87f13fca1f413180b204c29d5c78327554e8618c93a0a66b0f8c99a52ff82424bfa92ec12924b933660a78cd89aab35bc6aa513789fe44da81cccbd20710e1e2798386a4ff135c93f55598f861362aabc88110ea4002a89c1372a255556067818f1285554e4608364aaa3035c93d8760a5f3158c97c554f83924b129bac4f500fe412446a800f2471437e38590dea53f017494f515d8cf613cc9ba5087832613dc0e5908710e64b04000800322b907ee0fd8403271155361a281f9262138c60cd8e30aa97072c78c543791f650dc47c52078bf2481a96cc3150d910916122862325b1552626e81bb2329) (ReplayFast.packedGroup 6 0x2c0a46cc44307221e6446c8119076622840ef815d1509236622183910f322ab408e83b31142077c0ae841714f5161e14487990c2a24ac46c81190b0d0a2e04a86b91bf9083e5be8ad915162d94145820e955f2d0c20a8ac4953b2034376880f0b3e54dc5ff8b5116f22a745578415165d2abe5578b23041e0a1c5e84a9d97962fcc5838a9d050e083a81ac7c72156351ca9b880d22b615bc00d8021005243fc04a903521b9489e1f3847e85371e7c14d83d0a41343ac9e051e38df20a6c37f4ff3a4ea3fca8dbc5e50c56124401646cf8ab213ac03f936f116e1b4436780a1222216a2467c4eb286e141a1edc43d050e0f6c4674bad8d061cc437c48c78a3e1484463474f9f9255fc7b445f788ce06748db45f38be61d3c2fb4ba997522eb28e6d2b11c2d45c66c39066a2db07bc11e513f89d6513287bcc2f186220946064ee785761cf477350f3a61a400242cc6ed10b142e62738f859b3a3d8e87993269dcf34dc95c4e4f8e624ba26f8d0490cf62354007905c97931c946b74bc7a1ee08f25e2c73525d12eae1dd83b704112ea65e28bab102e2ea25e2c81f10362f125d6cbc9175a20945e34d878aca133c9034d6b8892112c8b04d6987ce0fbc13f4d658f12148a6b0c4c10d4515e62ac87d10af1353e123833d2681350ea9f8d5a9a7f0c543448503068a4d041778023005602ac0ba8c949a630c5426f86890d9201149168fef092e090c894834125220a040d883e91a5b1e2c1d74d23808606c467980c89a331ef48b84d0d89ba025a2dbc5b71b0d33d623482f706cd1b963fb8e9b0dca130430885a50a5a520a46bd1a311ae4b5c2be4cf38636442a613c67b184d339e1809053125a24d4824887d20ba00046ce4cd98b52334619087f30dfd32e6187920b20d132c617d82a9189d32ae1a2955a9953143c2da857499473a143634c978362542264ac68909be1362648c12f0261322629884a498e7020c0654c6d810645aa634c4f5064a1fdc372462580ce18942504c63862a4d02630c31d2445315ea03905298a71cf49044c4f8e1a3e8a626c5c511fe37ca0a9c12302a53116183914a984f1c1c9554c218d06174c2ec8b8189fe1ccc8e64b7f80fe52325bac047227d2db641892e696d70fcc3d64b6987e621448304b67890248f4224817a87db115c8b6411587da1e1408a91c496c31e0c1fc4b5f8f0a489a097c12f184d2d763c1905092bf14244af4a9fab0e430c36349a78fae51b247bc4e929e9226e27584e91bc11ee62ed8cf28edb162c29147638b12148a3adc67b09ee23da2edcced017e3d8a261c5591ab90f064008d60873308cc60c40ed819e03b21b8cc1d2a5a3082151c37119da0a8c17a815707320a8c6aa82fb19bd0e6615182f502ae0a8c1cc830101fd0e662ed83c105460bd41cc83950eb6199c26182808eb70a8c17a8399072a09e4261c04519050f061b882a305ea0f041da82dd0985176e15182f50082527416685db05460dc417a91e30e89176e4d382a289871db43ad83950c0e09ea1b8d5211aaa0dc4151830519bd0dc61b8889b1a0a320c0a780b71dcd0dc6a9082a305ea1db43ad8399072e0e54303837104f50a8e15185db016a1ee46b78c631aaa1cfc6a78a9f0f72355415185db09861cfc3b14ad18a02172c0f791888f730a8c3dc85db016202dc0248cd89513350c8a5437186e20baa2edcd050546176c05e814e8bb72b442ed87b91ade19ec15187050e862a246418d2d00722b4e3e9912695a332541518a89192a1ee46b78c8329ae54e2544cc831dce337a3b1c7631bbd212e40b8a1a8f73130c6934739864a13dc7c242a3854634121c6c6b7102e2862151c2a30542130c3828d6f0d2a1d14a21838d0f72377c39c47b98f7233b46938c9f09d20c940268f848f730f041df834b18e6315c62783251096554a1c6c2a1059a349c0a78c95016633b464f8cdf26ba320a151c4c30e0a33b41518d051ade1a543a3881519e6349c0a780b31ade0e345448c9f0f2f13a433d892d11e61e5c49a874d20920c94371905d01420d9c89d843f0012168492687b91be12a266b7838d28da325464192a910f621cc887893d193e249e274867b0f2e412419286e320ba02841b3913b0f6a10fc00485a1249a37c2425c3251ade0e641cb904911e6417483f90df0096318430882f309a212823f7cdff06c7177449389150be90a8e6828ced06c6130c382814f05461fbc0dc8cb08fdf053c65886972a2d0a8e1518cb08d2f0e541cd8d6a8547053c3f782a3036e344c34b814718a50a8e6b78d690fae1a540a787690732325c15181a9224a06ac044867910f617149ca86ab063e17a468647ef8ed21d6c6b786950fde053c1cb839510962a2464882a30302529c2f48d0d063e08cc0a042a38ed21d6c3f78697063e0a8a544c1b71a261a5c0a38ce7055231a2425cd6f0cf61da43ad86950fde4494425869705460c7c0218d6c9097053c0db8c828d2f011c6b6436399da1a5c26187050ed21d6c1ca8d05029e35bc34a8a8906c6092c568831f037606dc3f78b6d10962da43eb885319720e7c5b5484b96da212c5ba4ad1872e0e545af8b5d0816105c4258b6086c7349c0c08d6f029e19ec5688ad319061a543b4875b03761fbc5b68363118643c469f86a519ce17a46914ad387320e5c19082eb0122320a568cd6f011221ec2e2910f0d4e))) (q (ReplayFast.packedGroup 6 0x18f2321c36d18061354015802905e6351c855939d0faa3f1a31ecfbd091a540a319c23b1365120622482f286db08ac317836d0c6618f424086b70d5e26d43258642936b1244015801f091a295c52789d30c4e415437789bd04fa2794127834f1eb525e61dc90948c871abc6018491091a292c313862b0dda0ee41e28a5308fe207c50744818c7a120432188478c9e195c527464389aa00ac246862f09220db4319863d0902190c31386ef0d660bb2321c65714ad120631e863306da18bc1158c030c86295c2408a59136e205c1f78a5b147a08ec87646438922123432186268c8b12442468a4b20aa26d2321c491091a415437689bd137e205c4e0463d8c5e1244246863d0c560ee43d94641937e206c4e0463d8c5e2514319836d13e618f435b877f1396211c20f8a108c7b18bc1b68c0314b218f452d881b2026284231ec36d0c5e123c2468a3d20364d244bc8a230a8e28c431ac5af0a7118ce1158c030c6618bc1b6822b0922123452a90550c560ee41e290770c8a18d423f8a1486db300c115836d0c671ca43938f8a86db300c1b686330c7a1e8c52e46398c72190452e463d8c5e41dc5d483f3142a18f44d6463386da18bc26a84c72b1a18ca318c6310c6e26ea319c36d0c6a18cc3188a5c8c6b117c1158c030c6a190a5d4c3f720ed190e317848f14ba49345278729206a1af46768cf11bdd18d63d18c0289531e743dd91c886db0db425486138c6a434a254d3330c260db6359836d0c5e4a8c32184a881cf039c75844a998061e8c4de436d89524bbc81486af0c2213542668ba90e0618bc601848d161618fc1648a6314ca206c50b8a4504760db25d4c6f31fdd12a697790290d6618bc1158c0309aa00ac24682db09523e245d4848d1eca0a8438286110c5e135426687030642508483d83ef1c3602e4798846d0c7e285a9aecb0d1c260bdc7054ba98de60bb2254c22b25de40a4601862f0d5e1acc26a802b05da1bcca1083ef175212a47c54ba9975218bc16d935d017218fc2548a1708da3cca9aed35d095238729aec2f909523d9a977c62f04561d2296bc491091e4bbc5028a19083e207c4fc92d714cd4bbe248848f085a109c40b89eb13fa286c96bc78f214d345668a89bea5471244015801f26062ab63c0860a845708ac015837723e5184e31a8643136908ae1a687b9098e300c1158aad061e4a8c30984cd2b1d184e24684910c4e340468e8d290c261c3c52a508fa05209e2320c64113752ab61158aad09aa1cd4263958ca0ef1354263908f0f5a1e043604aad891a08ac1a687b9099a135439a88ef25ae4bbc83b8aaca5df131c39a91fca5af300c39a84d5098e1b1c1be924ca0ef13542638491099a352c3dd90bc8903120452c4d15935a20944de448194ae2094508422b8e7e300c26a84d3099a41dc1de83c90f361e7468488ef1a521c545308a5d0fee207c68a8a43142a45141158480a573300c85991c50f7640d2958c9bb04a227d286ec4d5098e123c36290dd0f76432a926ce5b14be29744128a14a3d329145238823148541de39f84d5098e41dca5b5199846a291a87fc0d329de369a83bc34d0f7241da872d03514c2207c52e50dd93ae274440e89d2a0ef41dc26a802b061e0bc281ad035104220a453250778e7e131c24787c1219647f282bd0571042209c533505794c2206c52f50359436207450b4e5b9cb628644118a169cb720a44138a629bdf4a8c3dd8e4498cb074c8254c03891a2ffe7db84a71f8518e631c863d13792fce8f48dea97a30a4c3164bcb8f220ec25bec58b020214925bcc4b31fb52d962a2855312e10af60a1919684e30af49b6426384c609c40164b51877643925a1c4ff18c92cbe57294c715d12ca60d18916964715a4a8a418f8ab6063c8774b07880e125a581c4ed00aa074c04e92431bd504262c981090b312b16087943b02150e6e1cd80dd1c892abe1dc83af1cb52ab68f1901d0df12a763008a9d155a3ef2423c84716d52ab6300804129412a76020860115312a6e2b68e449533528425c8da895172ed45dd881d176d2a168e2811094f737bc0be492b8e1a0c0439c8325000241da46cc3430d1e0c7c17648a18f761dfc41887e8901b16448c04221889a088423e479788960dcc378c23723751ba6386879728d9171e02c93fe8a17142c2914485824a04842e3436d88960db424246b9825a532a1bcc3ef06f211fa2dac3ef06f211f22c3c3e708f90ece2b18598870b08cc1138b28851732f4252420f804e45820efc3f30f5d057611b905682330e242278841070a11fc1dc81190eca1f143e1815d21c62d2411b8227206a42fc0ef87470e921acc33941df8f8a1bcc378828b2331057637692ef0c5a123427c84d90d721d1a08cc389089e2104913838521c62d2411b8227206a08ec85f8a9d0712113c420838521c62d2411b8227206a08ec85f81191806155455041198712113c4209227070a438c5a48237044e54dc407859f08fe0f4c11d90bf155e083c0ae880f206a54dc406828b041a2abc37482f30d661adc14486cd0b3e00ac87f85b50b0e236408c415d871221042279227217e0e148718b49047608dca9b880d101e167c1139035155e083c145815c8233046454d415d851213fc2cf844f108211fc1e9820d244e37f48cc81350b6a1fb446c8a990233110c1c8879902320ecc45081df02ba) (q (ReplayFast.packedGroup 6 0x47408b82a10456300c263801f01c20c8c08882b3077a0ed486e848326ba0d6e11980968567047444f811704560acc1ad8355138656741c6c23b138d04460708111023a0fcc44f811704560ace4e8834f283e278a088c11d07e6227c08b822b06b60d54a0f89c281c3047411584d5005603841f989c081c308ac08e8979022e0a8435e92bb06da1a5460184d5098e1244015801f099a123433781110c5a4a5c225941f244e0ed41e98d691a960e340708a53149a207452740e1891e09443be85f31ed2248c432838f01c2147429382b2871b27d44fb881d13f50ace5138a25103a28aa088c11705421af495d811d113e08ac26a84c70922007c2668029091a113c3dd9031244e11fc0f083b507e2352c8c08111071a0d5452689f512f60acc512438d803e00a408889df13b225a44ee82b384a2039a08ec4c7023a007c1158667138a045c15082b306464d7404b889f06b62854398834f13b60f5c508879905460db434a8c0309aa00ac178838d141e1b2412785dd0be620cc74287c1147a33747b8891b1436325c827880d142e1fd47588f6914121dd428c8866871b124424786650d5e17fc50b8a19214e212a191c02b003e4d7a159c667022e227c08e89c506b62854150836d18061354015801f05ee3db4981827d05e2285c35783fb25ad047615983230626471430a86671806286450b8a0d0ee6045c1f18795136a283c1c6924d06da1a5417183d708b21bcc4fe8a111022434c1c882890bba16bc4ce85f11416110c48e811d11a518563338c03064628641598313238a28341c6924d062a08ac26a802b004a0bcc6a390ab262e16cc39889470c86031a1ebc491091a1bbc7ff43238566227c333811706da1a546018491091a1af435b8a0f142a0d5438b89ab13b6092c2f9891b124a1854508903113490ace18a82f5113e199c08b82a106da1a5460184d509a6131c248802b003e133424689eb07ae0acc35e86b7141e09fc50a82510efa17cc1aa871719be3d946708e0b1246276c7b891eb10ca0b8c8388f69071e448c73142b38cce27ac08b82a118061354263802b003e0acc13f81e10d66563492642b38cce286408b83d7113e0db434a84d5098e12344da8a0f0d8209447b68f650be61cc420b89231ee23d9c4fe84ab11760b8c159832313b526d633381170542300c00f8025091a1acc926878107f201b64b688e700f601b46d349ab9806135424884cd072a471492690350d7a4ae43ce91ea934b47ec1c649819f12259e2538f8a91cf2864601848f091a493450a9027103228445068a1b092a18d4505489f8456227a333c22b0cce227e7c5848d0d5b129c7c4466788d2300a320ca4b148d18ce84e8ef083c300ac00f860104fd045e32081170cce41648fd83b507ee26a451e840b1355045e32089e5136a12442468e5b022e20cc818866c822f300c34a836d136a199c72d8633206a3ddc32086b70922279424687311ffe260452b822b03c2259c24a8a3513a6293c2478117113e239c2f9841f0a7a092c4fb83bb2639078624687a11a02125451a4117980626d43338e5b0c6640d47bb86410d6e12444f2848d0e623ffc4c08a65148a26f421f828f14ae0a8c11584d3098e123c26686ad0bb217444b3820d0b3e125451a853d0b62045c1e389a5069602640f04981891e207c4eb841f0aaa27ec4c0854f0ff628aa7bbc4d5098e1b149518a5c9cb7199c320863318061abc87286410d7a26d42ff84d5092200ac24789b1a14e0bc2333c633136a26b43339013142e123c246855512da2e7c72d46678c6626b43208c030d6e285433387632069199e3198641135a279422c92e70cce285c3b1c3f720b1199e2478a0d0b5e282c2a28a090f121d8a320c9e50c6626d460186410cce425492687311362285c1c692db141a16bc72dc549141526c66018633136a190484a8e5b0cce26c49518d1594ca206c53149b184562794320828f136a300c3199095249a1cc422c834b12ce41dc23480b31f1612ac6cf4967891a11a47c4464193ca18cc4da8c03135a26fc68a8641104e26ec4d987312a6e4b6c3aa85af07f226c42a5896693cb18cc4da89e5135a300c26a802b29220bb41798f770d6e28f44dd882913793dde60189bf0c82209c6a389bb0e624c5a51ec79b09aa131c24884cd0f82352ca5d49e5936a1354248802b099a524417989e50f3619ac334909523d61f04a5d49e589aa00ac17982ed0c6626d46018491091e279450b838d1a8e42ac85393171eee1e245048a0d0b5e28f21c6ca17206a286c1c68a1493cb26d431989e509aa00ac1768c0321da40d49518a6514ba206c35b8a62a547209440f8a670d6e2982876c4d500560bcc7f7822b180612442478d47214e4c5c3988f772ad61e248768a5d0a9e2892876c4d310520d5c4fb8a451eb640ec83b839f227a3ad24f2c4d500560bcc60184cd13b643b44f38d47262e1cc44f186fd1052198c4f250ed9042207c4f1866b13c9434e6018a19142e205c50d8a871419425626a84c70cd619a4360507788d211ac796463384561354015863307de27027bbc4d5098e133439886fd0cba1b02333c4d5098e1b1c3338f76a0271354263866b0cd21b126f7cd6f1a0918ce115863309052ea611583f31395292e4128a44947b151450549cb89aa00ac4e0d41f090211fa4dbc025099a089c05549b586da) (ReplayFast.packedGroup 6 0xac11a837f20ee0e361bb82ec82bb045408880e118060e340ae83d5249a03fc1de8a630d420fe21dec15d071a17a41ea811501ce300c03686410b161e4c248848f104a207c4fc83bd14cd0f560ae811501ce16342c883d3943e29142a9854512ea46e4516435d9492207c52242b1822a039c2c68763136505760ae877f022a039c2c6806d01c20ac43b487e885631dfc3cd91c90f8227bc2058a0082bb0e342f4806d01c2300c22c89f907aa1df41ae89bf02ba09443278f6f07a6197c52c82890bba17d449188bb08d20ac21e9c9bf04a2297c3908f6686bb01b407381151806291c2c58a292666415c1ae83d288b301b460184590b5f209c293c42313e91466521835d0b160f5e519854314490e36073811501c20e34248858d289228ea1c6c06d01ce0454601838d14a2206c51d8a530b160d745108543145d0e3608880e118060e3492680ff07ae112e3e98a6287f30dfc4e943d79806038403684910c1a1e3408bc8250a9e28a2036c11101c2124403683d70c1a0e343c6811687af039c08a8111141e0f5c1fc8a1887af0384225806d01ce045408880e11806123450a83f91432493434d8fb31ede0f5c4d68251238a27aa1ebc11118060f5c84644818a9e2822036cc030222120450c80e1088601b21c0d1fb04fd01b6088806d141e28640708c03091a285492688190d36283450d8fb306ba282c28c91fb07011466015801f128a4b42240c0e7022a04441fc406d81ce0454088806d07f31634506406d8222300c00f8025091a120492690290f020fe403689ac8903044450c845981c2112e60184438fa603fa08bca090a9e285a073c0e70222045c1b68a1887af19ac3318a151422206424a8a0d14360d7450543818056007c473849504fe198c50840e79806038456f80e686bb123c246863481cf0db407381150222300c926838123320d721c0cc0314c6207c5338111249a135401582ed09aa00aca9b87c705e10dfe0488381063d0d761c0907681cf04541b6835d0462471411880e707ee1ebc3c18a2906fe1e0c514848f091a0f5a073c9f901c20e34528848f091a26fc12880e716c228a41ebcb9f07a7150c51b40e7891e039c3c1852281cf25fc00f802914522a14073438d89220e32118c0e118061244247823104e61e044fc86070cca415c1ded0a70723102c50242318056007c8fd827f07ee291c8308a2904620dfe2a8897e8463300c118901b058e41da1aec36d01c200ac00f89d506fe0e44528828104fa251433582c714be0d7434e8f92872300ac00f902923f609e21bfd1c506fd0e363c0860c86ff0db44ea841f13f10db607087ec822b0454070836d0fda26621b6c115022f038456f8c02822b04444c58c0309a600a408a8117132e207c4148991133626543ce903b0f760a8c0bc91c91a8e1e2c4c4840b130d045e4c88111131604549b289650b12263426984c7091e1234a4c83bb0a7a151c4c741159806134c263801f091e00a44cc859b104a265c5b091fb0f06042c294411186da08ec1b682330222290c26a836d06fe007c014823702160f9c90e83950222045c0708c03005613341c6879d089e472464c847f0f760df41b991e903be045432d86fc871b0f9c0708c0303be04441ad838d08fd0dfe07084d3098e123c1bf87ed0b2a0e3e3c48528871b1334465437f8222290c01484d306da089c0bc8c03022247a41f980e109aa13341bf80bd217e507c37f81de86ff134c2638599119a26421bac23b0b310db626a802b16920bb41b9848286b71354266822b889652920efc1df0e421c247e041df9f7e1c547ee41198d362722088c1110456120a088c11902220fcc1bf89ca8233135401581df0231044608884d50056077c088811982320384159838c8233131c00f835a822303841bf8747022226dc05782e307c104461bf80e10e8e045c08887ed0476135426984c7092200ac11982370b2a1e2487d8119062218346b582f306f20f5c339411986fe007c012831f210a0312088cc030476046408843238b6642aa159d5312a5108ae1bf84d50056077e1ba82ec822f12340ef8b49022e124424681df06fa25e431580e12a7a08ac52a90e3132a00a42698b49044e05e426a802b170e0acca95848119310ace3188639149a1e045b5422b86fa1d2a0efc0e103be0e243a541df89aa00ac57381de83c3078438d87211f7907867eb87271f7d077e07084c7003e54f487189d1012e0a4470983091f2505764df8a512ae627e208eca4d0d42297a08bc0b9161503861b680e10456047408b844b02ba134c00f80290906507c871822704760f9c08581791d8a3c040c68990822f0474115848306da038408e889f022e0a84115801f004a26dc119823700f636bc062922d243504465228a49102e291a070c11d0456135401580e107ce2702070c22b023a25e40ef80e10e620a8c26a802b05661acc08881e109aa134c24783c9089e11243e590ca83c30d2c1764111856617fc07086b3022e0a840f0822b023a120c0ef8111113e300c26a84910056123c17880b3214e0c8c17b89d513a6205c4eb4323891a53dc7b242b381c21cc4248848d045604744bc862d0222045c150867283bf04440708731023a045c150822b0922123435789790c5a19ca088cba90239038608e84d5098e038436085ff03be038408e822b180647a411d848281c3)))) (q (q (ReplayFast.packedGroup 6 0xf1c23e43df87be1e944ab87f88c2b088c30a45b58466007c1be80910b6a2f8234fc7ff219519164bd869b12ed0e2626a84c707120df436343c7878e1134322469d87763b420bec40302f919ae1c490e28cd327ac4d4835313b1199e9588a4c8ccb243c41646579ade3392325ca1913d610bc4c543bf90ae215462483bf01d11916269848f099a1234a17461389aa1244266848d0f2e46ec37f948e8be71244246862f108e184c2f9864520aa192c4de465194a628bc2d189a08c9f134c26685c30b79190e33b862b0cd918fe0708a628c6b1244246862f0cae18fc328863513750fd603c83f48c8315444be4639891e506231ad05514a9189e247878d0ed905760ae899684eb124424682750c4d178e31a85e314c118d636b86db14a918c624787910a4516ce514869b1449149e293825113ea1a6c4fc4527937e1a6c4dd427589aa007c01284cd005212348f191b70df1045e08b8a0a84171ddc105827484cf046413385270d3616ca293c52714290476334811c8c5712442468bd08c4b15542a58a348c0f28b43038a1e8c2b25d430a8a2c8b87134c24784cd091a14e429e812d0b8518562a68a448c0f151c4ba45f588a2125a2f9c6130c8a192c52b45b394a2283c21189f084d712b47d5411d89aa131c24885b30f0209ac3638606823304744ea811913a1047608e869f0d3a29421f1c48d21fd0ad61f182b48bc71b5452d45dd8da6278215ac2b511724cd22dbc7d71c3d16ce2488aac8b5f1114397444b8076112a221c4d725a90f0e1e1844281d3113c07442bd81aa0af22cac4df2699162602e8b888abf109c5eb440b9042102a1dac4ed27e9047e01b83b481eb047c07a434780864f22030c34700c1146628785b6895713ec31244a9889e50a2240d47115991166264928e88970c0c4584443877651f2207c4cb24fd102e3828c4a87f3172472a4049841a01221eac5e329990ef666a8f0e876b0c24a3a438189e6157a1bfc05d28c10db601a91da86bb060c69e432383424eda158c491091a55d2118c54d12f5081e2a48a38822f152450b411583b23b92088c449244d03a626a84d307921124acf40e5891e1fea070c549146d01b660180e100da060408a82b1022e0c8c072835d01d2415c07f811114ce1f4476085250461044660180e501d201b408b881b040d03a60368181022a0394191835d022e0ac408880e11806286c50c89eb1032285407f87d11d82038c074896d16c22822072c38106fe0db42c4811526ca1dfc191811700da060408880e109a600a43f487c102fa039475181871d550e3e1c781a3031a37da1c7cea3032237a21c0c11700da0444506842113dd0dfe1b681150efe0c8c08b879b00da060408884d3098e00a424693650b1208a4a4c8179076a47243e080e51d7a3a8c75f8191095637a405c8d7c81cb0604072840f13d2038c4b54323822e04540368181003e00a419142b1822e04540368181003e00a4158832382262d8408542b182220c8c1588a19022a01b40c080e118060d7456f4323822a01b40c080e109a6131c3bf87bb09521f9c1da949885630c8c158435d89a6131c247859b0f0614a2191c42900d90ac60368117040f10844fc4117a3f6045608881151806045c50c80e10886493208ac06d0302300c08b8641040e0ac46a3806d1806045c191882502290c8e2078a048563134c014817d064605e2103cd15104a207c533411780da03846018117040e0e543c580e709520d74158878b0222038450687ed24c616244b6855314110d7607080e700da044460187ed0f1600a40c084d302fa007c1ae8a0d0b1204341f58a0d0302131c1d69195047230f470281871bed0d761ca878b09520ac640f840f140d081e03681810222300c00f8029040e044c3c482b10b122834414835d14861e743dd82a323910ac60368181003e00a408982258f12123c291420782220ac44f582070a4a1202103cc0301c2044403683810302131c248801f091a0dfc81a8a15141a162450480e9085610544e289fd05c61f041038a0f071e0894755819d1bd249bc8ca87471d6237d412890371359089601484d302f2123c24682251d0614f45b2438f804a13347518409030e26740558eab1c9a172c99c43818546348450a87230f710dfe3dd879d0302134c263802923921e242ca903b02f210546a389fc8563300c247881f071e0db403681811806134c2638595056211ac210840f1d5627ec4f485cb21550ac60c084d3005208c481d81791a8e103c4f480e913fd08c651580e913f5045e0368111142e045c0aec42113ed045e0368111142e03840738115881e280a073c78b21f501b608880e118060454073806d02ba045c2c68a4518060384088811501ce01b40ae81170b1a16442a78a1e822f493432080ff0b16045c225415d82ba0384015801f056208c41c084910f021994303423180da039c08a80e1180608c42c688a114862084524423182ba01b408a8c03077a0dfc2d78230877b300c036905702ba039c08a84d50922123c3c28b5f214e06e4a1c9076856301b460184d5092200ac24782a126660ac482b83bd2ace1e144d843bd98064ccc03682a10562415c0ae80e7022a0dfc11888270a310dfe015801f211e0a020aec15d238a057403680e7022a0384601837f0b1a1e2c4a7835c86ff300c0708111249a01b4320811509aa) (q (ReplayFast.packedGroup 6 0x1e497f80e5044a19a200fc02b00da18f439e80ff0e6e1d0c08e8705102a007c012848d04fe0ad4070807b05420b5416082cd022e33ec7d58f891eca13a428382fb11f623fc47c887521e2443c49e900128da249c70d80ad1ce5045e38284a71f163d9c17d811716de39d208bcd0905461c1401284cd015a497c70e945f01550386036864f10a621342cf820d09a6123c266848d173e121408b848d091e2e7c036884d1092038408c922916fa0572070c06d102a03841338206850b4d8486f427f805601b441f8839148a123c24685490aaa28b45cf897484cf1dcc1ef411d823a129c133411d823a0f8c05980b9017e099c036802b0e0a12347d88f891ce6386c39e873709d603fc7da830104d70c94943426784ce04747de84d3099a01b42e6914100560a8c32788390ffe0f4c8e4878d04d618542df426b805601b441c87371f821cf407f87431f161244247848d0a7a0f2c31683e30ce602e405982a11c3a24ac73a4267823a099c1358fbb091e123429c848d1f5614bc516426b891a09ac7d5852f1f75099e133811d04fe1234142852f1f610a16015870500da12343a1873d0e6e03fc1f182b5017202cc356848d0a5e39cc70d8e17064a0c046624267823a09ac133427f891a09d62538fae84d700ac036848f091a213411c85390c4a25c2133c48f091a14e4516411d891a3cc42538f328183067c632402b8056123c24680c102322e7c08e8a270aaa25ba08ec54f0c81046608c854f0a8628d208cca270a922872060c0c1005601b426a84c7091a214441d884502320f5c08e8a29141228ac50e843f0f6a099c15882750cb626bc31786c114420d7c2d98fb3094e01b440a8491091a16bc24c895d13b9099e51584d5099a123437c827f144504762a18a3709aa131c118863d023a196c3608a2f0d36099a08eca3909aa133437c8a310da60ad208cc06d0182211441d802b09aa007c2478025099a12345cf83e3046201ec31e82b1023a425416986f904ce56541ad855114490306015806d01820f4c08c88310b85030601583d3046218f403687a7018108c624680e9896609aa060c79b00560304036848f091a472407487ff0a7204665168543143d03a626680c10f364724036885b07e603a43d882850462046415a879712a508c61c486f0823301b442d83f30f620a1411b82670462196c08c837d0c2508c63cb8230856b1234a6f8fb4850b170c01586068463178c4f185e30bba279a080c1d30d9d00ae24680c1005634042538d088183123474b8d04805700ac24783c707c60304036801f004a47243ed83f50202189c142899514be28cc118807b0ff610bc4fa4231823a01e41188a5c820301b406083c723921f6c015848f0a520f8c26984c7003e00942cc8101037201ec08e885f01d20e0c6ad4285878e00ac247852907c6007c0148627050a01e408583e904da0eb2142c02b0c4e03041e391c907ea01b43ed848f0a520f8c03584d5003e0094266807b02961fec0a1837b072203a442183d1050a478c31f82b506d610bc4cb436b80da205431a83d9129610bc8748797130a21fc4cd42b5892212344fb89a906d618d415a8fff06aa27621c8c06d0922123c42b90a7072208944fb854913d90e464fc839114310dee03684d5099a12345b4883b2322196c37c836b044a28dc533827f14b10dae24689f313da27ec13fc4950da63ed2112c4230c9500ae1e383e3018201b4112802b094e341468491c907ea28cc2978a430b923eea015c02b003e123c2468d0119fa47241fa8a330a9625ec03c87fb04fe199c7b24225818201b426a91d904ce0f1c266848d044a0dac6808fab239212cc392870b0fb618f47c48fb508fa04621b5c0c1044a01b426a91d904ce123c1e3852907c6134c00f8025099a12b4253863d1a1225448e487db077e0dacaca87fd12a61f2c37c91e308a20ac491f932e86d70f8c1e3806d01821f6c012848f0a52254408c83bf07ea134c26384910056007c266848d06f602fc1b580b500f619c44a987fb0202050c316827f0b324a841e28f6710763eec10485270ca111f61b5895287eb01b424784cd091a14e429e812d0ffe45fa1dfc06d0c8619dc3fe82d3077d0f1e1f180c100da1354247848d0f121e343c191d90be618f4321867707f201e429c82670c4a0d6e322897e84cf123478842259a0a2f243dc40c189aa131c247848d044a18e4291876f0a4a18c43a986c10f060f1c0608fed1f65030623e848f091a04641fa835b0b6a03041dd83ef0a7a099a2dac119098e1354360848f091a0f2c1e2853d0b6a099e133863e818311f408c837b05ba19b4060864286b7007c2478029091a48745cf863f0fae3eb42578daa8183046426384d50d8203041ad85b481830464048847d06f601b42488025099a123442f8857046a40c406080ab1b96070a1fac37b098e1354360801f00520b6c336829307ea40ac90e447d891a4cc433b8aa4878f123c2918783098e135411286390d8218c4015801f004a12341e3807b04fe4cc433b8b9f1eda3f5c2938a4f0a9228ba1e3c48f0a461e0c112852500da007c0148079243a0f1c42f885507060fbc119844f08f90f1e31c8525091e148c3c1801f005201e490e82350ba60f1c336863b0c790f1e292848f0a46007c0148079243a08d43c1822500da124424690550c560b54169880110ae) (ReplayFast.packedGroup 6 0x182a4c3c0d70059261641a92e6877f1ca423487d50f460fcc1df882e87b316e41ec87ea92ff212c73c497d894e39d21f9c72907e5226644c917a92f71dd47aa8f2e92ef1804936497585fa459a4b8d2f51b6525be26b826292db06a47e3496b87f61f547a947f5841a39b423381c90fea0d82351c6a3084e4f424b4c04112cb035c121802c92c3101c1cd4173816a015c020824327ee45e4016817307c104c609883d08f2f136c399879692bb15cc8f349578082123e189848e92a7156c8bb468780362c122b6c6870ad9253e28d8517042d099e13391b685df0c3c34491f305de009c123840302f209c409881c692970d144254207a18a081c37c47878166375a2f2c4db0d061cd419a830f23fa4d045e292830f0e17941248666928353b41749310924b3ac4775909d1ed5248e2ad816500064812333c3350236199cac4418d819e063407849218ace136248ed0651d09242610e8133265d23d631882088f5f1ebc93648e7873e068c07748d38fe64a5a466c961126d22de45b938e918f02cc73e48bb8fb2215a45cc19f271922c643a92c091431c84283489f90e621fe478939890cb1cb4283485981ba38ea429c4b51ae121460e4913c909b06a4a5a484b8d062e02424cf4727650e4e17c80390e5a44fa14cc55b0726033c1fd829884c7015482488ed013e098c9454847867e447a422d15724dd1a461218311007a0b3413e91ab0c060ebc55783b70696511c47091c08c331864348484384863fbc24b816d080620fe016805b069520ee4008db4907315647858e16906722b43bb48258002002c718477b8ef617c21e0c63f0781208627f85e30d1e122240fc3fb24312076121843e8d1b172c346481b837a010c6798d9e90331f8c5988ee6886b094421a48178622090c8e184890152136237dc3350236351c37d480f83f60f42406d0ad28624a4a2b6c56d09b11feea079194869f0d3c5e647f989c217723fac32119811fa60d08dd88d431f5c6b086a08fcf1cf48fd47db89be3f223e5cfcb0e323e321e7c3cf079208048a247bd8ac61ed628185e287c7140c341873111de0f8a3d7cd370a9d1e962b4854e8f3315a42f146d38da636c2346c4ff0ac6450426e85b50d1a06f446392cc8f2f1a0c8e9479589ba1e4e2b185e28f1b35f493e8d848f0b13743c0c68f0b691df695290808eef119c9e8477588ce11ac7cb477389ba158c28084d88edf21ac44680ee8edb105c129420fa51641340e48321041e05fa3b1c0cd1c611cbe0e493108e131f5c28388fb234643c488b46f39cc602d47ad46db91f624048d1888d115a1604077842304391b4e73e80b51f25191634784ff0b661912367c01115011ace18289a68d431f5c8b4466d89fe31fc8a04029805241fa334c4672819199e27f85b90c89197698481cb110a22a47364651873e1474328465b873e03ba328c13901dd193e26f868920c5192e1a282ec8c8b13fc477905f09b1190e69f80c888830d1c22083eb26391906390913e8c7f13fc2d9463d861e4a0a31dd06d2959098e0e48321226d007e00f82628b8f007c2e34639803e3fca31ac01f1a3118c600f916487db007c1f64295803e0a52097c01f025d054e00f81528c5b007c64a428d803e0a32091c01f0245040e00f81028c57007c8334627803e2502312c01f20b5185600f94fa8c27007c5ba4607803e481a13bc01f04ed17ce00f925884bf007c12f45e7803e499a2f1c01f2319177600f92328b87007c88d45b9803e1ef22dac01f25c516ce00f92748b5f007c94a454f803e41a2295c01f0a55152600f903289b3007c26c402d803e00b229ec1931dc9149e40085d289ab007c34180570a06419c1a2894702ea45842f286fd0e061ccc22d85b9040d134e00f805704860c4c7f793cf16e90f8e00f87310d06136c83383e31b0e1d5c30c8cbb0bcd133600f8cc6898f1c7481e44bb8e764e2a24eccf52292141a24cc8fb11f2223482480f1092b002c82e44918ad6432a247c01f1fde090c9e7833f093a0fb4648448d91ee1f547854489ab020bc21efc5ed05560f7a242c73d23b1028e00f80451fde125c1218d310152028c64a802d0f92144c722447d920e370c077443f8d12328a217c79f28f50fd62b192ca87e711a41b443e9835237e21f1c01f0d06140c26d917123d50f7e355800508460da21ecc7590ae90f5e17b8c5087a71f648ee43c783564cea1dfc8f511890e462578d7487130a4c32e901c8707007c65c437b9b864f621b5c78d12110d6e0de92230ad20ad216ace2b09764c7a15ac01f01ae010c0bc927b04123dfc8b240f3981e152460440ef81e6000c07742b1a566562a157c537253d0a7695788f684db0fa41369386852f25e49bb427f8cbe1c0a133c01f052e0a740164231906240b2112cadb200e4cc2103c01f1a825564407415d830a4744984411d90b2217a08cd21b1f4a0abc1568f60822f0d5482640e5816a3e22036c30505fe3d6a012c3130d91007e11883e3091a007c012802b9f5e129c7dd40258056047400f848d00da18f439b89210e7a03fc3a180251f563e247da932711f623e443a90492b1639cc05680e1a3be386a014c32517250096015806d023a007c31e873d01fe1cdc2538fc10cf61d0c7c5848d124208342698489091e00a42978539240628b477d8849109a214c2e98a37023218942c5897102f2))) (q (ReplayFast.packedGroup 6 0x26d42538131132a023400b834d0f7239d410781f9061e38ba107c735066a0c3c8f9842f0236008c1238937128e42ac6e582d1293d04c610784a7011a13b47a6805509e2265400b834d0f723d9c01c8303122e412c1c488730392539439a833523e610bc013802322b604c40e34389894e1354439904911b5083e2538e1d002e0d343dc84930bca023410784db0ad218ac4be420f88ea129c107819d1e65083e253820f06063d9a107c08d094e005c1a687b909aa21ec43988e320924134190856909b61cd42498683061e49b41c1820f178a17fc2fc83fb0f9a199c21b838924a511d600b834d0f72124c2f2808d002e0d343dc84930ad206bc15d8e8309b61cd43418335061e49b48f98a7b178a17fc2fc82470806199c3cf838907a211d41c5408d802e124c04689948c8721cc26a44ed802e129c05f94e4811b1cd419a830f0df6046c6a388cb15f6023498a44d5811600e47b3408da5e60e241c54073808a33a404680730b85005e00b88071bce2652220c24306263a143614391832a37ea00bc4d5002e0e44a4d84410c860e4622084ed072111062538f8b09aa265439880170d06201c26f80b90cba02b40d8862502ee52c415a85730ae231fc8658de31aca110232ec80709be2654341865d09fe13642b587e48cbb135440380b90802129c0568315040639d42e984a70cba0bdc7dd8115167d1f96398868309fe23bc26f8b3b062a1f92403c4ed13691f9631f90cb2339135627684a709b6201c26a85690c56202426d85690c56376c0da86251d263994735849313520d6c73089a7073e119c0cc859b15fa1a7429f852f1601166e26d83b10f221f942cd44d5900e13b425384d51c2a34fc7354809894e26ca26ac4ed100e135440484a71a7e26ca404c4a71bb635d464683e31231135640384ed094e135437ec68309b616d405c80ad062a39847328e5704063a4c94181cd05ee1bf226ac4a70926376c64683e309b61352403c4ed094e202470a8967100e26aa4b3c4a710121a0c26d84ed1c2a16d47cf805501323bcc8f28881112e259c4cb87312ac610fa4b3c0b91e5e49f4a938eb6901313b440494f1100e26d2404c099101203242768809072206ec21f87311329202604c84db09da129c34189b5017216d41018809022a4a2c44288a90f6d202625384ed136a1a0c26d85b5013202e41018f7d1e2e3d3c17b81cb0c3d1ede05c83150c3e4a0c3db4807807a56423dbc2f71dde3cac7c181872299187e01e861f245510fe26d83152456007421f46fd92f6120c59e8315018d187e18a928321c625ec59e411583a6045230cc1a303223a9a276d4f10c3e259c40387b70dfa265425384931f7639d4276852f00aa1a546f78d0905fa202475f803f028e06e4a60899b1df615a492d9235080e1dc48658618933739d47dd8aa30ac2479488885a69013202477d8569035e3a0c15d853f1f86068c2348b1504762c7a404cfbb15464322403c083018e1ede25394f10c3e264434a8def07c51bf6a7884cd0c3d195e097853e8c3f129c7c589950c3e195c00b84a71a121eda32bc695195e195a325cbf51e65187e3258017007e26543988683200221cc824897d209a4a2c1908c6b0392258c0a38eed0c3e13fca1f8131252e008c40488071a91187e253899c8263412494581c9209a0c8402a84f111da1cc434184ff0dfa4a5c308861f10120e8c4a8852d0261258e04180c691b7015425388d19e6648e47dd486b81ae06ac90b464b802e265432584a70e621a0c28188ef007e015c2e187b792ae3d9a325c0b30802129c800887310f223c44548f33033e0d149fb81c926c645347dd884b1f8510062538fb8802f129c00b8fb885330a9c1a988d1086610ec46d87b70801005e2538f8b094e21ac00b864b260a21cc824904d01320694190887b11c600dc02a808300fa1a0c2458fef1ece0be414c8efb018e258c253856f220a083c7e183fb1d1521ae43594f092c749dc7dd486b802e192c9828873208a129c73a886b12c63bea435c4a7132a015c982887311e21cc4aa68fbb09da15649cc4017894e3ee400b84a710d60e444cd89ab895e36824cdc9ab094e266c4d78fbb29c23bea4d7c4df132a1cc434184a709fe18fc47784d90ad626ba4cdc9951356137c6f380550e62129c31294f7133606b418a864f0bfe0ec40d38cac934b318c469c01d245521ae00b89b50c9602e4253886b00aa13c477d950d1e6521ae26f84a7017218940d38f8b1e662c0c7dd464b894e3afa00bc4a7134a26c446989bb135626cc253848b29ee00ec6d48efb1f16013c04080cf0552005c435806f026e02bc799401780761a0c00b823f062a192a4ddc8d3072126de0568e74936b129c70e49b191a60e4425389b1136712bc6bc49b189be26543988683094e140c31588ef0ae215cc4d7cd05135b432c3274391894e0e424d5c4a7095e3602469c4a71cea129c0568e1c814b140c0e480a511a616a24d4c0b30172376a4d3ce51015a37b24d2c995094e379c70e49a1a40a4b047724997894e265c7d0499d95463bea4cdcebf1b523ccca898fba93334a0491649978962368232ec4a71e56197477746f58dea122426c4995894e26462568fbc931f067c5fa887b10f2443c454898d88da44524c5c19f199526261ce843a8eb325148df4575a70a15d2305c50f09b115d6abe85750eb2) (q (ReplayFast.packedGroup 6 0x2ec72b8ef31e2e0bdc40f463d89f618f43b04643877e192426686428c9325fc16c83bf164618ec77d81851c39190e31d8f670c7639d416c83bf164618ec77d8e1d1f760c0c5f7864288eb16ec38143bf92fe18ec16c92fb09f61a0c23a84df01762a9c7c58fbd1ece39d47dc85570556192477d818925f63ef415582f708ce203c7dd83bf013620247e1480f8312072c27a896727dd192605d8f8b09be1a0c3128fbb03420bdc23381d309ea086445588a3221e23c41b483610b521c1466844758c760b6497d8fbd12fe18ec23a8e1d1cea3bec7b38fb90396067c01c92c110f222a4836924b27a911d631d8f670c7638747dc8e7512fe00e4960887b221e11d47dd86491f160be415593bd1f86212c190846706c1192639a863b0d060b6427d8fb912fe387473a8039258211d47dd887920da21ec45a819f1a12341402e8303133a269c75f896b20d6203c11f839d238a094c324864d061e2efa4d3c39f0a3a04e4754499d8c761a0c16c84fb1c3a0c0c39a8fb912fe39d401c92c108ea3eec43c906d10f622d40cf8d091a0a01744cd8ebf12d608fc8358259073a203e4078515295a4e2c7e1480f991639640a5880e933700e428e837a88eb21e483688a910e623c40cf81d309ea11d49d3497f8c76097c7994967914a228c44b90492641237e3ba84830cab175c5a6463b85b20fcc16c86830c76137c55380bb25f6097c32a8b23099a159c10188df09663e447808fcf2af224660c38bef11464f8a46fc4eb1e523ce47968f3705561cac17b8115254e0c8418a939524322ce412390d111c11956275863b01760b6497d825f11be12cc7e38f910caa3c040e594408cab4bec05d8f9109be13ec3128fcf03a606846f58dbd1145191e27393cd0a5a422231dc91905b24bec73d82d909f618ec2f3896712320b6431d8b2304be39747318e531cf23a9401c818509ce34cc181887b271a004445a86470caa095a48cc63b099a259c48c84eb05b218ec59192fb09663db4abc80391f9e3c0469981850016412a4bdc2f9227d18ee31d83f305b125ae01f89868d734b046de88728c770b6497d880705b225ec48c92fb00ba259c35c84b3033e13ac27d8f6d00720c0c752938d10f621cc38288e32092411484488611e0218944bf8c43100218ec7ed896b271125fe0e485bb161e0c8494b46b985b2097c610832109d64bec02e84b31eda00e4752887310ee41248228dc32112213c29886b9001638c4762803f12fe21847804997807e25fe4c382e9271125ee4bd82d912fb4bec403497b85b24bec217891905b24bec27d8967033e00e404288731b7a25b62598fce92cf199c16c491984be0b6446fd2fb11b712cc79c42d985b21912465cbab2479191600b8faa85b3005c16c8e72866b0e7c0cc8afc85b3097c19a84df0d2a35bc2768731002e0c543278e4f0bfe17e43228f650f9a00f4a6a80bb002e3e249158181062a3ebc0e982f708ce37ac45288a311be412421b82d9161d0cd600b8e7304be13b446d80c7061e046c1698731066a0e2c22491f3003a008ca6a801712ce232c9c5891892cf0c3c08d82d30e620cd41c5844923e60074011868309b6314c48ccba300f5232e7d6819d1195236e00b8e1a919713ac70d8faf22b2074c2a185512991207e0e9861e8fcb119c9dc4475a4c24dc212fc0b908ea1f94591825f25f613ec05f881f1ece38747de8efb1f863e2c9ae803903221ca423482ab19b6022a3f2c25f1cea097c23a92fb119602fc7b38fbd1f163ee49ae87e51f85232e23a92fb04be02fc70e87331ece3ef47c58fb926ba400415581a910f621cc43c910f20da232c77d8bef1f76212c190836108be43f43e693b2919744147dd927723264dac75f48098642212a12fc25f07e611d237dcf270322202212fc47504be02fc59192fb0df5207e034854e8df7179426684b31eda3e447808b871f9e32d480043f3a5f630aa16cc321103d097e23a86fb04be0b6497d8e531cc639ec9d2830310f621d488788fb017e399c63b82ab0e560fcc1908e1712fe3a02404cf2717de408a16cc0bf26ba4bec02e8807101200fc0a384b31eda25b47c88f01007202141c9855b10e63f6c6ae8bef0e661f347e784ab00f643f423c82d890133d0c043887920da12cc780818f1d89097e37d8475017e4d7497d880704be441484e8808900f12cc7e3425fa01a4bec02e887920da12ac12f84b3100d20267a184b30c773f1c4b68ec51fb6021428e863b10f1201e7e3896d1d8a4c3c7e747e585560efa3b0c735061e046c85588ca8df711d4333d2fb0bcb12cc7114475802e3eac2768475002e02fc2f2465d86060bf47ae45e59c3639cc7b28f89200221cc43a88fb099a3ebc68086951ade385c3968fb71dce06040d78bef1df113b600b8fab002e124e2598fb088eb005c7d58017017e11d470d87311ce63d947d68f8907260be48008fb710e621e483681a909263be42ad818f27662fbc6658ebd0f9a3ebc2a8814721fa17341198a74892744147d7927723264dac75e4475802e3eac00b80bf1c3639cc7d88f651f1200e417c872b227d11662ac8f491c2d10be2598f6c87131a0c27f845909b10dee1cf8b2908960dec43b428d851a0b62168c5b92165083e2ad81931a9904c626d85690c5502360208147212206ac77681e70ec1005e0468017017653c2046c01725ea) (ReplayFast.packedGroup 6 0x1ad4168827a86bf0d7c27d8827014a21fe43f912c9053209c052804123ed0d7e05283130d850d2627d889f06910d561af835706aa2b521afcacf06be2be2413c0a5026247b40624823a1ee208c61a88291821208e4138823181d109e2138fda90ff1bbc7f7428f814a22c4151828f09f601744ab82dd8f424ea2147c0a510fe0e94098899d05ba0a3c7f7499d814a011c8fb48bb9176477442b4395872a255a4c7c98f0846105c5fc498f97b210445f1497f90be1ff48ee49679ff642224a5c24306260a02458c4fb0d0623bc052887f072a255c45846fb90724b9439689031c961bec75048b191621a0c27d889f069204c406248b1814a21fc1d2839509f61a0c47788b101aa12ac1e848b190fe0e5405283a509f61a0c4778cbd008e00b412180a4913f116c22b86fe90ff029402386231845133643f84cd1c8521fe0d481911e41188e18980a48aeb15d471b81a71bd915d60d481a31dad0e4678a83911c6d15ce8f781788abf1aec2dc90bc899b065470143398e6a0ce494b8803216110365348ac30aa62b220a0c40d0282157c5f4841317f9109e25b8db48817102c2138b13162a151c538440b94da2bb42a38aea86e330741b88c170816208c60f442d899a10b45f6841f182110b6216842717c513365cc8bb908462e92206c45f081a050216cc0d7008e55440894131a5ea029600b82d91f5604c40528573099a1a0c9c084df1d2215d431144cd869a1ee42664573814a21fc59d857290ff04c416c8da9026212e461c42d982620b6400b8da705b2034a407d10d1c750b6634180a50d2a35bc16c84cd0aea04c426f8e912702188e18a8489003a03240dd922a8aeb34fc05244cd89be3a4427d84cd0d061cd418d8bc511de4a0c6a586232a8915ce2b9880e85b30b6409880a509be15d4312880f294115d6052887f0aea203e26f8e9109f61a0c30e880f175a008c6a38a7e8aeb21fc2ba80a490ff029434a8d6f0ae604c4a50457589be3a442ba84df1d2213ec18a864f27220f6639983d88ae7137c74885710ae613ec341873111de26b2425c0432502442a41dc50f2111203e27d861d175a12943e28ca88ec31b1485e93b08c8b010c0d8910a814b02943228131101e1d84062481fa3de3a423b0d0730ec1203e8be876090131f549d9479780c647c40654329865236a23b0c0a5026236a405283288c7718ec5f2462b8faa0c8c23581c929f210da052c131002e12d40528da68c3f074c0ce93b6814b04c430f80c5014a136c315461f8c3e029231ecd7719263612315cbe50c56018c31dc519128d187e266863c814b04c425a8d970262029408cc4b51b55029625984b5014a18ec16c84fb0262187c6bb87610ab236bc30e8d9f175a1fcc08c476189f636bc30e8dad1b3e2eb41c9883a8c3f12d416c8131067741cc6d7411989ce400443988f10c91029631d82d9023212d425982cf026200e4052855909ce018c6d2900110e621d447888fb0c3d02962ac84e725be02dc0528d951162244208cc2d902621e5c08c833b19560b3c6e8433b89f61cd419d92df252e424c3b08dd082330b6431d8797101204c465582d90c761e5c40483450262424c86680cb0452087c0f282db02323c8c0c98ad8901313ec19d8735252e424c0e480b725be1d8401c8f592582067c43c88a91e951e5e31d82d9026218bc25b879705b632ac6d182ab18ee0c8484980cb0452087c0f28ad90326362a3cbc7971b591fd626085a4814b1cd419d80a521251ede29685a48f2f13ec34187350676424c37f87618b762f92324c5a50c8714b45ed463b896a04c46b843e389d641244788cd9161d0b66098801704bf12d46d3413184be02b4321864907c6097c26681310c764bec16c80b51df63eec7c58f671f7a06140e6803905f20aac045887b10e6443c45a9045277a49547e1801122a21e5a324c6430c760f8c97d82d904be02d47dc8f8b1ece3ef40cf803905f20aac045887b10f2443c45487f48c870b6470e463b84be0b640598f3287c7191416cc2d907c64bec21743e385b2005c7b242d984be02b4321864904be0f8c16c92fb00ae140c3b0900105f221cc47884b31e02191c7e784cd1f8e18ec4a58fda8ec34bec37ec0b50ea119261f1825f09664bec0598f388c87199c1f1463b8e5a263a1f1c25f0c76005c1f184cd1f5a005c05a94d51c363e2480088791152067c1a280171982212c0e4914d1f6d0f8e00b825f05b2386c34a8d6f01ca400443988f127ee0724249873107c624dc77c8faf1f5a1fcc2ad84e70b5118ee059825e8c3f192470b42d984be553416c825f0262015c05a861f25f6190c7118fcf1f8e3e4480082f909ce1564439863b26b5192638293988c8704c4321872b0556192417c85f68c9304c432182ab0e56388470b88ff221e3f92321cf8f1f1a384c2738559033e00e4042938d10e618ee382887e8c3f04c402b80b5002e12cc7d887311c363e247d78fad2002139c2ac889e877f117ca3742d984be553405994d525f602d479c8f2d1c0a3cdc39593932001097e12f82d90c760efc591897f0c8602eca8a84cd0aae080c30f8eef1cca3df47af8187039613d44b387b68c3f0b6431d83bf1646190c05d861f0dfa39aa30fc25f05b218ec1df8b2312fe190c26686490406072c26680bb062a187c941922305ee1dd47cf8eb702720d72324c4cd0406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c1128041092e0c4c7f784512b060d2c8df91f70772016c3c782770a82035c1d7426584ca2bcc5cd841517410996132842b08322f72132cb1108262c22112c0c502c708940b1831912ed09863e087ea848b00c46d442258032058c18c926d153a09147f78017017e0dbc1128c38848b42a43ac41638032125c3e08fef216642f41b78eac825f3ef43878fc080330b7c00c84db0049029626d84d70ace159472286c0804b1a2418986c68033009400c8979002e4ddc7f74019803204ba012c0a5062600640978017004a3fbc06fc5f52b05009600b86c30c0a00948da920e804b00640978b0b0082037c00b86c31d9a18141b88f9702c6099424b8fef08a20d2c1e583cd0772016c557829512d6051c01280f901fa1334329840b202e408c37d901e82c70e5458540df825e005c36186050f5a0edc1dc80de80330064052c4df063a4dca00cc313014a005c00c93830d8602fc4bc91ad225902960629597003300643cd879d06e234ba00cc313002e4e0c36185fd0c0a0064052816304da09120b1c7ab0ba2208c7cb816304c20d3c5d283571721098602e87bf28462dc2052c0c500331b0c2fe9383002e0294130826d0032050422891f2814b005c361838b25b602fc30280a484df0dd424b412f817e2c2a06fc34b1fdd02963d5837101bd006613082c31ffa0adc137812f0515005e1ec80a5002e006498094e88b73113c97345afa75e515a220c68908811656189881c8b07177441042258c5e0892269c5f309a5028e59d80a289271d9c2494397833a3d5a19cc3970671009600d802482634064098455f89b6314a1b5c7a106d5122626b84888a9313743ed45418f164bc2295c70d124d149e27986e48a27139ca274511966238d2287c4db1a950f6e03f8df086a70d4c1ed44ed85fa17da249c75d17bd123e1ec9200870b08ec1c2445d8e2e31a2216c07f0eb510760d48d5c869f4fcc1a78b7285930b2472085ae880b53547a0415782ae13621ecc01909d90f0e60c8b19083a2fea1c4ce1b03523eb21bac111237d0d7e234835e86731f2428987708597124c7d540258a220092141c1911df109162e8842c804b04bc2a04019814a009419c8c7b09f618745d687bb0e621a0c86288ef0c02091416583c310020a0c33791fb0efe0064644877085971cc427d86830c3a43145d688ef0c02433412292e7130a2db441b86f712fe0b2c141853505150ce60128731014a0b7e1898d7e804b0294039804122a60092168c23306e901962c9810924a1009627d807300ba0b74052806509b609143418d4b154e159c2b28e4500490a3e04481911e0d09ee78685a484e713ec02e93c2845730fc54941c5822a52cc730417b82de39e479b81cb1dfd05be08a8e5d039a394a0a6c4fb00ba0b74255814d00f5058e6068bb506b22dea0abc56b153504c64a2908d04f5037e2138fc280e752841944065814a091427d868301be137c916831d1d22019402e8a8301720b740398625071215ac31f81c10ec239143b8859507521e24168807918e901ce06f80a500ca02e491684df1d2201cc0e0816f16e101ce05280ad01722a0c26f8e91063a48b427d86830c8a22c4101807302624ba40b1852b0cd613ec02e82dd225a12ac70c86ef08ba48fc115413189f6017416e8e910b7220ec7224073863a137c341859507b21b12032c0a50d06037c18e84df1d2248b403281ad116212fa032c0a50262181406f84df1d220c7491682450d06019403980c900c64ebc40f81c11162055c39986af0cd61bb40a0415789be02949d78e91063a13ec34186c70b7239142878be480cb0294098860501be48b426f824509f61a0c1a687350b061ee447785b9103e1dc485e81c101b201941d28277067232f2032c0a50c0a137c27d85830b720d343dc82450d061cd447787711d22143c24f84fb0d061cd44778045063a008c0328279056e0dbc40192968263037c26f80a5008a0c7427d86830b2a1b142dc87332166252a06fc131104e0a3c0ab80a500ba18141d783bb04e60994341827701be13ec02e82dd014a2c1c1cd40df81be1d9c9ca4157904e02940ab84fb10fd055e41380a50082055c03c8313237d055e41386bd026201740528041051e18141228157038a087c11a899d22a6132435f91bf0a9242241158949205d055e05284fb00ba0b74341862302ae123c1648549225a4224115851105be40bc8d78e450ade10140bd448f814a0e5602091be845713ec02e82dd008201ec8448261025e0ae2098c827014a0e5427d882700ba0b74052855f091e13ec41380a5051e1814098868304561bc429382330c11149e0208ac4891f123c41380a5072b017427d82dd0729123e27d882700ba0b74052855f0a4e1af40d580a50c460a3c24786bb1039123e413862309f6017416e848e8d7b02940988609a3da031a293c4fb104e017416e80a50a4e157e15189568a4f0294147882709f6017416e85270626157c247c0a500824ba488e848e8a4f02944138041051e18141228ac50c12051c29386bd1351149e42f852710ad26a635d881d133b13ec02e82dd22a6207a458c7c9272d03e607c86b6905308cc06546ed81f209da35bc01b27c914ae02e84fb0dda14ac25246b58d3a530a20bc31304f50d7e5fd8be7082e306216fc89f05bd0a3e414835f051e02944138041059234b44a542d18d6e) (q (ReplayFast.packedGroup 6 0x18c27e843084db139c0b18017016a10943fb94f3099a141c47d88f910ea23c4293806309fa09b421583868a4f369c0ce90d6899b1fdc27394d500c613f4283847f91f210c6136838711e210ae190861121264c9425244259e7a36cc018819d27190b0e38a82c3052d0fc63d28f04872f2a7ca6c429782c60a5c1cb8083018e136c273816307e2141c47d890110ea22b4883861f1c9a06749db81c922de05ea1f8c08309ce535472e8cd70a0e23ec47c887519263a947728f29018647f424b896116e10ede0ce8abe872f1c54393829702c6005c79e8e7f1f2a3f640e9861f033a22948af88751b66245c83e8f70852f058c40a80170baa0a5c3fb8715186610748da90c3180210446184297852e0b0e00b8f95016a0dd214bc163002e0e5c79e8e7f1f96187c48294b483db067c26186b90f9a4e0a0b1c1ed1f76058c161829703da15a4253854f09fa3eba14bc1ed02c60a5c0578e20852f0b0c26d81ed02c6005c14b872d1c220eb62ca840a858707b47dd816303da005c0578e211f8a02dc7c782c320410d7e2ad848c858721d447d8e1110c90a5e05b8f8e83db0d7c1d684db052e0b0c38b834d03da1fdc0b18815002e06bc057893b28b2115459a846918360444224847f17ee0fc41db8abb01c637b21dbc449002e115417e81a308560de418980b3171e3acc1548d8086bf0eb426d829705861c5c40a80170b2a109440891b52826202c86183b706bd109623487170fee306c11d8c32875b0b0c23482970e2e1fdc40a80170ba210721afc755075a0d7a161c1ed02c602dc7c5426d89fa018c38a84f30fee23fc47c8387127a23c43088e9b094a13043db41ed85860a5c38a8815002e07b426d826d102246d4ac3941321862a7c1db86c125120d7a136c2c3052e1c543fb8c3308d208ec60d41ed85860a5c27987f702c6205400b826d10224b6c0f690930e2a129c7d6852710c909b61368296858710940b182c30166367a212c163052e1fdc38a82c309e610940578e1288572a7c5e144258062141c9c688fb11fe21d448780870862109441643af883a30cc22f90c30d96208a14bc0171f820a5c0b1801709ce1cb40578e2705fa141c47d8875229602cc6d942c3816e058a14bc163002e02dc7ca416385863eec0b18815002e17cc21587f7099a1c5c14b81bb08d226940dd92db062a10fc60d910d044e1fc214bc7170fee20541d78815002e11a42fb92db052e306a2fbcbd528262f3a2f9c42b099a1c5c16188150d2a37bc70e8e7500320c942f0cf67200221ec2a2d10f19e9133616181631f1510ae161836f802e3f02161c163102a005c34a8d6f00320dbc16180b91fa63e3c73c87151ed636b420ac2f705523e8a161c36f102a1a546b780190856133405c82c3082a127625a8d76882b02e40dd871509ce0c9420a850711fe23e48879049250a487c0e48469093a0d9c6c182f5101d105664791428587058c7338163102a0dbc26680b9037610ac3fb871509be005c6cf82c31de20c5420a910d0a8308a471d44cd8856205434a8d6f003213342a287f70e2a150473b4545864a1fdc38a84e7093a3da42a0ce170a4f540468f44cd82c6399c0b1836f08561c5427388151c2e23e482480b91b3e013404f83af86420eba215c36f002e02e41ba43af89be0c54344864f0d8e48643e090bc86df0dbc7108163102a1a546b7801906de005c1d78f8f09d21c54205d0f31ed50ebe7d48f871c920e4c74e436f902a1a546b7801902c6005c273836f0e2a102c1d790f30832375a20ecc332826303220cc32509ce1c5424e43af82c60ebc70944159866430c9bd43af8816005c0b188150d2a35bc00c836f075e399a205c01702c6205434a8d6f00320dbc38a84e71eb6102c6e980c5064a141c25388ff11f23834209c93d11e2149a205ce6309ce1c5428388f911e2412447f893d11f621d425380c5064a2554293865c86df139c7b8836f1f2a1cb471383d9807225ea1b7ce711bc21cb487942779f2a389c73f83931ee1058e05e82771c3a09dc00b8163102a0d343dc801907b2389c38a836f017e388471387f70e2a321c6eb84db069a1ee440a8d71058637dc2b4854f061e49b49c18a9f0fba30cc865822910b10dbe7108e270fee136c40a8e2306de1e8c62391c5211a40645fb8b8f04a231021ecc277102a0d343dc80191c1509de05f827686330c3c3d74277902a0d343dc801902c6136c13b8e75002e3d9c18183191f763f043fb8d091b520c3c344926d153e1b1c2fc85ff0fba1dc41618bbb1df6163411480dd0ae50c667dd80171f821fdc40a836f025e0c3c5e14277802e20541a687b9003209dc73c8fd3075e3daa13bc017102a0d343dc8019017e38441ba87150fee09dc18c43af80721c541cac303227d0c667318d9700620c642834375896a36ca1b7d5871016430ca684319a71a44fc47f8431084a199216fcdb3096e3f620b1c0bf02c50b0e5608225a22217820b1c163044909b638a88150fee17446194163902a0d343dc8019002e384413687150a0e23ec47f88f92346243c478816304ee387c71087d50ab21fdca3c882b0a8a169213bc50711f621d4752426d9fa63f2c6d98e271ee21f540d48035098508967dc8e1d1f761f542ac82450839058e7b58f69109a382a02dcfd31cfe36cc5608f048033006426f922d035a165200cc019002e) (ReplayFast.packedGroup 6 0x1c0189211069236ca03bc2450056192c2708e1d1f723d9c2ac900110f621cc2e2910f116a01dc73a84f507b63f0497d8fbd07d31c7c1ef40779c3a3d9c80088730ab213f403b92fb117a377c2238fc080ef3d9c70e81591f7a0fa438f8275184e4aac895823f1f8219e419093f711b22a9c0598077263218c410245a18b420f6a223c6110a5a111a325c245005638747dc83010d7a3ccc325887920da377235ece1d0602010402e80b31cea090c35e8873260a022475f8193130e3bea35ece1d04860174a5e8efb12d61aee93b8ebe8d730b6c0ac83e99f7a3d9c38f83fc848b00ac70e8fb9048a36742ac887920da0fa2357c85d2396116c11e43df85fe0f7a2d0c6e30b424a12341c3b9069519be2e98a3f14824ca2332c2ab0bda551a329c2ab0bda003400082568c7f00c47c2462597ca50cc8494623a6461f34288461fa1e610ba304c1a710710efe3e683be8b13017428685090b1200b22fcc13706b917de3bb803723c222922f9c89901d910268178409022517560d48e4707d10ff62f683fc8b1b074c9dd452ba09e07141018b408a4f49dc76d44d588ce354a266c19914dd124e2ac898a888f13cc47888f30b4e4f9c8ae440991d2042a1f0c1991e310dee0d1837a869313f4031868f126e0f842f183491a810f868bc8937068a251c1f087fd23e21022015cfbb005625b221fc1cb27c509d618082ab25b900ae7c78fd11f7600ac21f8fbb088e133413a92fb1c4239e42158fd2888f3eec01580b3099910fe05c84cc885724ac15083250602339c2f486710c22437c49c893f10ea22244aa441d91fe107447c402b9f1e00ac7e84387a10250543bb402b9e6e3eec015838708560322218c6cf29b910ae17f92fb0e4a10ac73c8fd3064a3dac16686eb1186230487888f328d6397c86f442b88563f4a216c32521bd10ae17d8df311f623fc47c90f1221e24f473c8d110a5651b21c3c3871f7602b426643879f1e3f447dd8387018d1076374910f127a14aa1c3c0cb094e3ebc27e872525f622f470884a71f5e40bc5b8840a85130c04386867b064a13dc673892b20ba1b8c83f928522761b841448dff00a2111c49443738486189a1afc4fb00d2178a161d285111210b2130c78b04c104be0978fbb075a0d7c0b1837306fa20540b183ad06be0dcc1c3841d0e2a0b0c215441d870e0d7c40a8163025e005c7d4872d08610b0e26f8689062a0b0c21f43ad825e3eec0978017070e0dcc20e83ac881738842058f8e875b04bc1af837309b6005c7e984e90e2a38841d68f8e86e7058c40a85d5070e0d7c09780171fa61c54215435f825e058c40a835f09b60dcc18d922309aa3d3c76c846b0332124c2b481b5230a44343f8859b1efa02c45d5839f16ce2bf2249cf4f033202ec6e38137002e404478b849304263d3c0e585268927228c82484930a4f02c474944d586e602ec09784cd896a36b21b9c12f06e63eea249c4f724e10dce0978387002e0d7c1b9841d88d638847e9819d11ee0a744808037115a3b0ca0d93b886e704bc0b180171e6e11ac7108fd3187a0a7447b8031120236b445680b502f64ee21afc12f02c6205400b85d506e60e1c7dd831b01760d7c3228e111fa63f146d68ec30e2a066c09b8507120222b4a87435f883a010c67981811fa63f141af8efe883b0c6c26f8e111fa63f1477f8715218202042ad8a4111ae23ec47b4373825e3eec1c38163102a175409780171fa613a438a846b181a38840ce938d06e600e47f78f6a870f058c0978f3686fb0c5413643359f020cd476f426d836a15a4a58910d01921fc4053862c825f04bc1c3826d02c6005c40a85d7092504be266838704da04bc05d831b244636a475f81990b1904be40a81630bae09b41c38815099a005c7e087f708d634241a687b909b6107409784d529e63eac27e839718260df43d744d59c3a067473a861f0a4e22946d4887520fa3d9c18184d4899b0e1c1368163102a175400b8fb90926068426680bb1b52163629380b11ce9149e0e9935324864eda266cfb903423874a5a890d10fa22b448b861f1ece466c73a4493902a3e2c7e0871708da1fdc20e438784da058c799426d84da0e1c396834d02c611fe40a84318bae10aa209d3af1a710e5eac3880b0f8a13621c3c3870fee058c136872d102a005c2eb8396875f23fc20988f8872f2054234841c870f058c191c0171e790b0e2c686c684db10c4191826d02c6205400b83870fee0b0c1cb85d7075d0e5e79680171cce074c241877508562d3c543847e8587005c0b1826d06460e1c218839729e602c427382c31c350e5e00b816304da0c8c1c387f70862136c40a849306360e5a249c7f7102a375c70281d308d6107423f9413150e2d3a23fcb5b1196306a218c32304da058c00b8715070f389c79e8f9501760c6c6d992231d9204dc0588e7f009a0664923432384da058c40a80170baa0e1c1d783228857120c3ba8c0c875f20541d78f2d1f2a1fdc3ba841c875f20541d780b11c4d0ebe3fb83ae8647053c40a83230fee30cc3ce8811236a202c96d845b0eaa1d945a9817b084b51a40138492870f058c1368017070e1c5471380b11f290e1e38a832389ce39fc7138fcb1e7a3e540e980bb1b6642d444288a906450b0e283829789fa018c3fb84e708fd09b6161829709ce005c1368f950fee129c2838f8911f2))) (q (ReplayFast.packedGroup 6 0x30a2365cfc31f7a1c7c2568fab0d3302e470e85cf1a1219bc77d81af077a3afc0d18b248cdf324c4398d8886a300ac00180b91c3a3f0c2e78d031a0e3d9c800887b10e6443c49e904905123f0429592fb1f56015494591e503923bec0d7916f06a23afa295cf671f86173c7de81590e3e17b4616420789f618743478206896f173c2b4927b22de089c11191cb0f5221aa24ec05d007a02e42b481b5209e3dfc01685c7205e037445e8cc9290613443cf861b093a4f1c1798bab07d9127697d8407080646d43b88d670f4e1f84a3b86f110ad045601e80b9209e080c08a8b40875701740a381af0b9e4cdc66a8041044601e411b8e3b28ba1a1ca3880dd166e460c774437586e62d041148bb486e7072471d945d06ea42ac5e185a306e50dd62e78bb486e740bc5d9435185f20c7c0d18aee866b15a402381b324f623d2194c2cd28ed0ac65d588c90756119c7bf83350b8e2c8213dd09b24f64fe410441c5812214aa0b7c203038a2d5a0b6c1af0082051ca6094b929560ea4774402f82b20c7c5de40038056000c0178c048233450c959933c805f3f247df84e7094e3ecc08c8e7d09fa05b479d816f1fae02b497d88bd1c4a3f746ef819f0e324e34879802f06e63dba0b7c4b31f7d05b67df88c70233129c7d98fc909ce156408c8f3b03a603447ee92fb09f63f5c395850711f21bb49ba4119894e3ecc7e484b31fae4bec7ee933d11f621d481090f881a30ac499e407780024172001c02b000601dc06881191e6a05b417f84e70e4a385c47c904902de39dc6af8fcb11fe443c63e85e922520a846f2416fab16074c7e58fa7014105b679a87251c2e23fc8878f6905f605b46d582a91bc905b679a816d015a39da0b6cf691c2e23e482488fb115e129c7d6958b2abe3f2c006800125f63f1c3a7892e823302e408c40d180ee000c01580d104f605b43928e1711f643c427380c91abe1c9417f870927e23cf20b6c0ad09ce1a6427386e516e2017412183110e4a385c47c855909ce1bbc34784fb097e0f8c0e9816f12d605b475582ff034e2bca176c4a7059509ee068802b00ee000c05c80af0e4a385c47c8311209209ec0078a41139e08ec5098351109e127213dc49d04860c443928e1711f24124022855916fe19e417684bf06424734427804b009a00b46c2816d01ae0bfc57981a71af9034601580770e4a000c25b86cf1c2e23e4194827b0d7219bc06883748cdf1564392866e8d73129c12f427b8d961c9470b88f911e2412447f910f11f643c42ac84e70d7209ec37743298e4a1b3c16d83292436174c5bd46cf8d9e1c9470b88fb21e223e42ac84e70d964bec37793f10b6d1bbe1ed93791e791bb633c83e28d9f02b427386cf0dcb4de472e46cf8e4a385c47d88af11f205642ac84e707b61b2c329868f09f60f8c0e985d32aee30b2329c7251e7a3dc47ec955f05f6194a365c4e70d334de4a6a432985b6056419444b7805601dc39280031c2e23ec47f90f1221e12dc05c86490d3202bc35cc7251aee398c17d82a906ca0c8486a86b31cfd1a6625380af1ce5192616d81590652486c5c180af14f116de05692fb1cfd12de03b84a7000602e4a74802b0e4a385c47c855909ce0f6c4789049096e0dd413dc55909ce1a3c867861d09f60c8437c884f0fe6012c13d44b78e4a385c47c855909ce0f6c82482db05be05643478b0b09f60ca490d804d17062dec4dc809f16fe0c8434c86ff07fa20d45c643fd896e3f6a194cd9707fa36ba145c4fb281509161bf91aa80ef000c0158fb900ee09140578f331abe3f049aa82ff0b6d091603b86cb1b52000c01586b9015e3ee479984af1f56018c0689355048903463478345219d01de36580c90056000c36580771cea36a47dc804d09ea156419480d105163f041ed8573925a4fc2145d481062239d427a8d051a12471c347861d09f60c841a186f9013e1fcc44289130b5216940e48aa30a5a3bec252828b035a00841d3857280ef1ae473a8da91f7201347b382fb0552313c7e0868f09ea156403b861d09f6433c37c83210fe6027c44289130c911b2e001802b01721b2c4db424583420bfc499855905fe377489089030cf623c412246cb9f72163479945b78cf64482227c85f089e2152001c5b7000600aca6d86bf8602129c2238fac8c1302240c98ef88b6f00ac7dc8e1d0602111e2ac85d4848b4e647e0407781a236a2001c24500ee1c9401584e70006387c2ac8e1711f623fc47c90f1115e443c2db8e0b088e375c1ed8e2725f60f7c71144478e4a387c70b88f911e2156402e84e709fa4e6471388bd088e377a2dbc7251c3e385c47c855900ba139c35f8dd707b6389c12184fb0d1e0f8c0ec8df712d637a42db86088d7f1c9470f80b302e6389c33d85d3148228fc45b46bd939e27349084003848a01dc392802b09ce000c35e90f31ed1000e02e872509ce1af400180b31cee2dc470b8f8511f2000401b90491d82479406b8efc80071c942738f351c2e3e1447d8003006e225ca288ec112d23bf235ec7251c2e192e47d88752041091612280770056031439284e70692382c70f8d7105f60aa470b88ff11f2443c4788365064218921a4c4e70e4a43cc7c280311b2d0916062807710a600ac03b84e709c209141a483010e4a139c9ad8f850062363a122c4e7048a0d2631f8daa848b01f427385591f0a) (q (ReplayFast.packedGroup 6 0xbfc0dd84dd232a3d9c1548c4f1f820d7c0694021805e008406540e1833a5352010c1d5038a00ac0178291004236d471484a700623edc0318427123e144c7f04021804207540e2802b0006173c07080691c4e37dc2b080810e4a07ce520921081c3000c01081d5038a00ac01782910e4a03840c09393011103862e7872501c20e3c59240e1894e173c1a48243008e03841418063005a40bc5f240e18e4a2c92010c1d5038a00ac273802f000600846da863f1c510086a1380210ad206bc74193ad03ca24ec66a82910e4a173c5da82e32126129c70d816703ca101c201894701c2204c0f984fd1aae11e46b1823c83e7068c75e41d5805e03120e8d10f127a412414441c5805e00ac0018fc3019603140e28efb00d238740c885611b520c048a58873208a21ec2e2807d1f824d54279867b26462354009899302ca20a42088a12838b173c06281af12760794a138ebf004238740d180e1928e4d545924069868a50ac49b402f81c202b401780e1017201a439281c5040605ec17f83111681071600180e127ae00ba0b3d3af1a01053618092a881c70ae40a640e1805e01a401584e700060a44071816701c24c9c47d890110ea22b40b98df727de38120b9cc3d0111038602b814f0522129c02084e70ad24c9c47d88ff120221d488788ad01c24ebc0b981b322de035c93d81f319f244ca0b9c4a701c213f439281731c0a37a4375819917e505ce95491df1d55059e07180c681c30384a6a40e380d200bc001802b01660a4407184e7264e23e482488fb112e21d425381730e4a2dc40e28dd71bee487c2b081d906420c940b38e26838b129c0b9808903020e3c0e285cf051d0716020814706522dc4558902f1852151c2a68c25185e4d2429087b108f22f1a0b9ce1b1ce619bc77c40e385221c941ba8569035e0a44253872509ce3dfc0b98e29190e386c2e783bd16e22c946f4902f075630a455880e30a9a2fac5af8c2e82e74c9c47c904911f621d425380411f0a4aa4000811500ba261c726827320ba3b2208ace7324923af2017c115015a04540348003005602cc17f8725063e273c017817303a2381479e8ee5038a022433d940310e5074617f87251c2e23ec43a91df1c4e37dc2b086bc838b30f4702417385fe1c9427381c515e606cca69932702e64e3448088331bd107160a784a705fe015c39284e7264e05cc47d88ff10ea43c4457910f01c24ebc27e81c503e607dc8ef8e0b07be0664711929f1bd107160558b4106420842017c4e7094e0bfc392932711f621d40b980e125f600bc8ef953482e738140b4d0f31e51045603484a70006045405c84dd0e4a00ac17f8169040605ec5a08091158e05cc0e281d11cba061c72941d18172139c99388f91202412445692851e7a4f8c78241c58d1e4bec27d8aa702b2155c5ab8a791c2e0f8c47c4173a9aa061c77c416980d2129c08a803d000602e4392802b0ad206d48278f7f0b8e045c0b48f3f1d0203447f04169807a413c2b481b51efe171c05c814f02d2232410483c908b6114c22b92bf05e603746dc87e118761e0c42b41698e4a02e4253803d209e15a40da8f7f0b8e045c0a784dd09ce4f1c17384d90a0a4c9c24e88fb11fe23e487888af221e24f40b48e6307be39ea0b4d04909ce1684329411786b606d43478b21270253547398ebd03a60664563411580d2000c01580c70e4a0bfc18f89cf022e05a408a8df71bae389c2b081d90585045617f8725022905a617f8725035e0dcc5798b410452089c1118ba708422e6c8e286af1a563a047f084290dd1045e17f84a70e4a045c7058e1b25f631e401741178e4a0c7c17f811589ce43cc5da85cf1ee501a60348e75015a045401580691cea02cc70e830100823ccc02b8467033a022443d88730b8a443c471904502e63f049aa932320a61bac27687cd0bd20c841508243193a00b41ce80cd08660fec89884d128a202ac77d816903ee161c1e1411580d239d4056802b000601a473a80b3022e3d9c70e900110f622d488785c5063e0fa413a8114822f00ac00180691cea3eac7b38e1d0166400443988f110f600e417d8f33063e119c0ce81152b2a045c0e2839f1d7e06cc1da8efa838b238c45a82fb08761a6c12c823f11b9045e79984671f562ba434e853f213d045670e8f33033a119c800887b11c6443c2e282fb1a06341c84084ed174e2bcc1908287022a33045a08fc103aa07440e6905304a20a6208ac69d170a08840d983e7297e3afa034c003005601a408a8041022e3eac0b782ff038a1c7c13ac6992b2905be04c80c6822f3ccc0e980992516220444288751152244c08b816e838b137404c81c5232905be79980991c3a441c98d8ebf1df6090c19a916e822b3ccc0e984f51ece0bec1a88275022a4bec7e09355064a119c7714115807a3d9c17d8f3303a613d404c8fbd02b21c7c2f682ab038a04540b78b57254e15a41ad8325056109d617d8d031a0e3874800930b10e6443c49e904911a20a240068fc104ea1a6697d8fbc86a33d9c79981d301323eac9458881110a21d4454891325c2387408bcf330eee0ed475f835b1df501a60158fc300060d44365806925f64d5434c4069859a090c0208fab0cae14bc3679595214a01a405c8e1d06023414684866f1df606bc0b68ebf2552068c4398ad72092045a367cfab0b9e14bc02082430cae) (ReplayFast.packedGroup 6 0xc0405982691cae09ce2ad85d484d320042e684f1038a02240e4887312de2532117c3250e1a0bf4440888721e2443c991842906cd081e11983c083c71a3c1178dfc804b02e4012418b80721c02012c0251c26081c0128021002e1a540c58d6f03c638a46438e271c423b9c0c081b9035e37a46fb80cf01664d646eb41e3804a008400b818b040e389c710871903c654bc6f48e1f034e11620f1ce210166051c01f8719190e375c25383251c364734a3b8df70582078a103c0250bca062e0128e1c814b4c047b240258166008434a80251ade09cc26d80a51f2e173c3f1937b0ea220640dc8f8f04d23bc40c58eb4814b09cc01280210d2a35bc00b82751c22081c38c8287004a008400b86951ade09cc13a82070e320292103c4db1fc234a42e787e31dce4dec0dc82fd040d09d6012802104e6005c0f3896d014b005c70886951ade385c87988fb11f221d414c80a5030209d214cc0191ee5029626d86951ade173c3f182bb16624dec0528eeb1926398a139c02504e60a647c78f8d1cce33c425392771f123ad401f814728ee0ca41608f5b0072078c5ce8ef083c7051c01f81e2853309cc3a8802484e70094010801704e625b47088fd30e320a1e980840a84e70094010801709ce0a1c14c82731d9249dc7e5429989ce0a64139c719267a43cc47d8875260209ca14cc147007e129c6948e7f1f6a3f2c19494771ee20b048008873297a078c7824287802e079c70b88fb10ea4084403427585fa0222139d0211ed1079e38c872b1fb1078ea8d94ab03ce078cab442298bd20dea012c0b300423f0c7c58025045239d41b78fbb064a173c26d87e326f62cc434a8def1df63b9c0c082fd165508a61b78e7526023eec7dc8f6724ee400475f8873209252f49428efb0392546a012c01704523f0473a8fbb0b9e136c3f1937b1f7a0094389832509ee3d9c77d82f904b30aac0ec92a6845339d47dd80171f823ee4114832504a31aec046839105fa2cac77d4229864a08a48028f7b0e2644aa114c3250452149c389912b1ecd08a67b38147007e40044399049297a4a140e48eed1df5088625682ca84230c94aaa42079cfe3f4c76483e51e0908160d481911df907de2278cc283ab3e2c83f8e74838b4a6c044402ba79a3bdc48840218042000c7c94021800600847c581f7038a000c7c6802b004207547cb8f8b1e5a26043dc8e67022e01fc0e9820504063bc42b0875125f656547ca89a32421081608b849d0ea107160108003038a3e2c0fbc0ad022d0716015800303aa26042bb85d30ab23e2c733807f038a3e543a892fb022d07ce27a85591bba07cc481867b26e907ce0e985591bba0684481890d209223c49ba88ad2472073c05085a90cfa086402992fd088a43d20eac0031f16045c05c8020838b1c2c0f941199f224bec7ca402180063e5c0158f8b0042045c2538e131e5a3e248ef887511f6385caca871d25f63e42010c0211f16045e25a8d9e805f1e7c25140218166384c1848f8b094e3e2401085cf1cce19bc77884b31f224becaca8bb5063e2b2c01740219c2600847c64081845a2b92034c479242d00be1d5832880430c2422340038056000c0108fdf005e3efc27380691e76119c2538fb301023c0c2b081cd27de061c48c88a5114639f444b88f100c649f49cc8ec71fba06f438c811881033efc2538fb30aee00bc2a4856901021c645f88fdc810330140da85770a9246547b782f70ad23cec253846709ce02b401e8e7d1a1a074c7718f7f064a171c08b8fdc80d3129c7d98fdf0aee1524034871906be3f72034c0af1cfa02e46d881bb0aee15248ca835f1ede10547ee402f9f7e38942538fb3052200bc79d8467033a022443c8875115223ec9dc8e17267a074c3958fdd1cfa0b3c7eb402f85223efc712802f1e060644044887317de39f404080691fb9020671281910522022443a88fb0e32385a017cfbf180a129c7d9802f00b71c643958fdd25f63f5a017c1af0b9e38942538fb309ce34948798b251ede0ef40d18ec68043016c0178081005600840e287251c2e240445684b527de36120e2c4b51b1d0086040805b004200bc001802b019212d42b484a70e4a13746c78da71c2e13f447f890109b2443c45686eb0642424c0e48deb033235f491182e724b502060158003005e008402d8f331b52032426e846701023bec0e681870bf23afc0de91950232565428188cd126e0d14347889f040a351ca5783bb0d3a0b5c1aa411996322c5c5634081836a15a4799846705fe36a426e91951ece0aa43da808126aa0da2040c5691e66119c6d488c5115204f49e8821b2a9e3afa02dc021015e071401784a7000600840dd84dd03ee07540e2802f0056000c01085cf094e1c9426e82070422016c08c8e53010215840f9405baaba016a108c35f29d1081e2e784a70e4a35dc6d38d8500fe0d7c2b081f31b6507560e2802f094e000c01081bb09ba07540fbcdb51d023edc17f91951ee60ff41548207189e3f820eac003004213742e7937b0fc21f34969856903763a0c66a81c5005e129c392919505fe075435c835f03ee0ec410892ed0a521434ab68e3b080646d45928725044e21743d483d1197a091c016808f174e10845cd42118e4a192416f921b189d07de0dd8043096e52820eacc591aee369c374835f1b6507160018021005e3f0c0578da91cea)))) (q (q (ReplayFast.packedGroup 6 0x3afc0d18b1904762c92088c0250e4600fc0a381b901ce3bec33781911f76172c59240e7902a427492d94ab215647ec073811106e107ae01288150fda07ac5e0831f03ae02341c841eb8fda15d40ebc399166501662538e68804b02e40eb8059004a38a400b80b31d023e5c0f587191fc107ae5bc930100d30f647b9402580d2075c02c86951ade009435681eb0ea101a6012805903ae1a546b7806903d617940348059002e075c0128229051d07ae02e84f905ba17340f5428f80ba13e416e85cd0d2a35bc896849f0a6e14c419a82750e3212cc76280d50bce3f1a13ac4b31fb108a60348147007e017401284f905ba075c02c86951ade44b403d849f052614dc298911f04524a7c30d866305e508a6012805d09f2127c29b82dd03ae016434a8d6f225a00fc0a3807b0526447c2988017213a17340598edd1ffa4bdc3ab88052012455442f929109c501a60eb84a71c36075c02c802500d20bb425380171f6a1c642538ebd1b82035434493011f5a3d9466691d90a2a08a2034c1d700b202cc01f814700d2129c00b8fb51ce6129c103c0a502ab0c9438c900120f621cc150904900f6012c82e406985da075a02cc0691f2601a402c81d7004a384c7cb81550d5a017427c82dd0b9a33b475a8751117a44b429b8621223e12043e68309255221eca448f9482ab1ab497d875081ab147416a406983ae009403480d51aaa129c7e48fb31fbe017427c8563229e172c69284b3093e12847eb85370a62055206ac1d70166035401285cd03ae1c9403480b3094e081c70f8e1b1bae158c02e84f9229e12cc71192fb0942389c8aa832517a5081e0eb84a7004a17340348059016609d42b1828f00ba13e48a782af1c9a327c0a6887b0b8a12cc73d88bd25f6128429b82071cfd0abe2b184f9229e017416e85cd055e22f497d842b094214dc2988d2702ab188430d8154855f0c0439281e309663b12147c3010e4a02cc75e81e31ce509d62538ec11f5a343c6858e77029a21ec43984b3221e24f48248fc705124bec7e542078c42188a0aad11f0a220554792406980b2075c01280691fbe15dc54b8525094e17347d9805b184901a602c81d7016601a4714872506023b2c74081e3806e44fa034c0250b9a01640eb872500d215dc2928de90a3a3092034c5cd0aee149439281a9164a3094116806880b3078c012805903ae3e5c356805d09f20b746768f8d0ac6453c25982af1f21078e02c8f9300b2009484e8cf71c260c24044887920da254c77840d59c52129c7db8e8116f210ac97d8fe080b301647ef80591c52016417f81d70e4a0094059909d051e21d447d8e8109d6141a034c5511561016602c81d7004a01a471284a71f66051c01f80d506523ae206ac2fd094e3ecc84e831f1e063f2402d819103722bca034c059004a075c034805d09f20b7417f87250b9a051c01f8bb5063e0ca48a988070ac6453c164807a80d3075c2538e1b004a075c84e84a70e4a3be402f8f631b110166034857709c2075c0a3803f004a02cc13a855b01aa0ca402c8eb905fe1f5c2ea8dd71c4e320437440d5804a075c2bb84e100d2129c05980591f6646943eb820680b315dc27f803f0486078c2f1805901aa566213ad09d028e00fc161832904ea40947818df721323c1213ad09d058615dc5b880d503c5081e67d8e730dd23ed20f1c5cd213a13fc336820703c60f0434b884680d30c7c2bb84e103ae129c01285cd028e00fc0598c5500d20d2402e84f905ba0b0445e827528ed0b0618f90250582082c5da43499f661c9416040698b9a160c10383c1004e01a213ad12d12a214dc13a90388587129c77c42c185fe2ed20ebc0b903ad09d640284730cc621720ebc1d71f1507ae45e83492259075e70e81eb004a075c0c082750ac60aec161427583ae0b7c01241d783d600940eb8fc30166136c3f185cb26f6158c15d81b926fa3bec75f8037237a005c13a428784ea40047b341d783d6075c0598287058239d21a4c5370a620cd630d83348583005c7e082fd011221cc43b90491b864174000800b1f72005c05982c11d7e03c41ce839f1ece0c4c7f78b7101be1ada19ac621223e0f4c24042c18a3a3afa143c2fd002e3afc13a92a883af00940f5909d028e00fc17e807d002e02cc1438fb91cea3f046818efb1a0e156c19284f7011221ec4398879221e4124822906d20ba4a14005800f00a601440eb904711aa0fec1ff867f092e3d9c1538863129e15fc1608334854f118c1534335864a41741b0800b0822411a153c2a706c10bce40288ba850f0bf414341eb9f1607ac70e42df872242742ba42c38322068c78f909d1dc107ae7e18fbf056200940f582c285af00fc0a3947685870c04161819103460b5c386867b064a13dc117809f00023674893887b0852501216bcf1d213a3b7a161c3010b9a022443d85c5221e24f47e0870d064a4c8c37183bf06cd0abe15788bc85830a84a3b42b1816639d214cc56303d24e749bd925d28c90a1e059808904eb21cc8248fc103aa3eaa134d125098217520f5cfbf04ea009413492fb004a17343368fb91a0a14ac47581f103d6038e02080e284d302cc73a8301220a3eac77d819104d109d67df82fd0aee00948828391011221ec887827525f6173427f81e3064213847de83c10e3e46ca13acfbf0602441413a82731e1109d62bb91050722) (q (ReplayFast.packedGroup 6 0x39c012870500d2387c73b815502ae12cc7e3930105bd055e7e58d0b1a1e039c2538fad004a03fc098892b029a0a8416b8ec082ab039c03484a712fa3eb2034c0e7094e009438280691bae386c27581551c4e0c940ab82050e7a38a443288fb11fe0ebc8d1893d1c4213e489686110cc21b8416b84c11bd2069c877420581ce01a42f241579c4e0c9427584a71c361c1471281571c4213e48968611050a141a0abc4eb1c2e15641ed88f882ab039c034808d894e199c70d406981ce0094382825100d239fc13984e9094e39cc0128705007e051c615832900ef43cc731406984a2039c0128287011a055498080250e0a039c1288287011a055439e84eb02ae01dc0344157894e0b020aac70504c205541028325040e017427c82dd05461a247f7831316e2037c8fc86b102ad081e06a8cb31d863fbc189849716e2473406f91f912c23a8a102c0d51d91055613782752a860354758408d850e094407380250e0a00fc0a3808d0e7a081419480771fc205547b9407789d6219413b829300ed081625382071f6902360a3803f01ce0094151870505320174112808d040a09d417e91131d3d0a660a3803f094e3ed468081551eca3fbc189824301be17d49e7932e850f039c2758251004a1c1407f874506020a1c14c803704d63b2214cc301227d0a1e382803f028e0a1c16b8329054224ac147c3d91ee10a1e18084a71f6a33ec67f86bf1f5e04c484e860884a3039c253825107e639ca139c0d51c990946012801701fe138407384a709d6094497d87370d7e3ebc7db85dd0fa221944248ef884a30094073870504a212cc137c0d51d89098625380d51d790946012801701fe039c1808251011a12cc1398f0084a31c14112c4b307b23db20ead21d0a160432073c0b90166387401280e7102a058c3828e7503aa005c7e08325260217820eace1d1f72009438282991f7d074627c912c8327089490f41638e96005c3a440e7804a1c147e18fb901ce1cf439b8fbf1f8219ec8928e1c826321ec0e8887281cf02cc7de8e1d1f72342401287051cea039c00b8fc1064a12b4aa18fab1ece090c7f7849706261a245b8804101be09f430285fd0d620ce426c84f904a23eea073ce1d004a3efc1808fb90e0a09a2012c1d501ce00940b184f90bce02e407380250166005c09882611c2609bc073802504c2005c0c987151f29064e130802501ce058c13780171f2a3e347ad84e901aa00e49c68eb5032618ca137cf8b04c30754073802502c613e42f380b9004a0a1c0ea80e702c602cc00b828f0263010440a8fef092e090c189930101be115413c813104de09841b8428f85920a3c3c3872d064a382c47b854511fd0a3e059828f0e5a167c03b82df87b23da203bc4e90e5a0e4c47b8e2b11f623e44928875209201dc90242c9816609dc71380410e5a3f2c06a8ec9028e0ca413a428783aa039c012816309f2179c05c80e7004a058c16482871c3a039c8c580250e2e0b7c23482d585fa30540444287816639d470e82c9004a039c0b18717050d0b261b780e683ab075435681d51f150ac617e8037034641d2143c32505be0bf415888c3118221d48248077011507560738017004a058c0ea82c90166129c73984a701720a1c16a8e1b064a129c39682f308d20bf41b38b591d790bce26d909d0b290b5625380b91c360c9427584a70e5a197494342c9816639d401280e708d202e41b787171f560c9483f8887221e0d9c17e8e1c856311a467a836705fa383a0eac1d50166129c73980e7002e00940b181d5094e02e470d84a705623eb427584a70e5a0b067158ebc85630a1c253909d1f5a129c47b88fb11f221d4824905d0002481477c4287894e3ed20eac0e701720a1c70e80b306de3ee47d581d51d123afa143c0b91c3a039c0128163213a0a1c059836f1f723eac0ea8efb1102064c24b8875112e0fec491428781ce005c05980b9050e3872157c54307450a661848268822300e418392e1228e4c32073c0b901ce3e4c0738111004a384c3a882990e4213ac25385071f1223ec97d90f12a163e5214cc0b31ccd039e08880250e5a039c14c80411c4a129c7d98eb9059a02cc19492fb1cfa08e411b8fdd16f63034192933d06b2331214cc0e702220094712872d1ede00e44bd88c685270c941d7428f8e5a398c73f84e921e508ee253872d07b23d920ebc3af0a0d039e088802505220a3c07384a71c364bec7138c4d2811039e088828f052200943968469047601040738329047208dc60640e7804a04443968291051e08ec02087d308d2129c40a805f03ae3e14283803711f63af443a814701ce362477c423b8fa6205418f823b0fda2f02147c1110bca04441488025051e12cc0598e7a851f1f4c234872d09d63e142838001006e23ec47f88f910ea43c4887890f2092362481086ab06d220bc04e864d03923b14780916f1f8d075e3f6838903ad08ee3e98469102a0c7c1478bc1174e07ac98385b904762a2a147c31f17822e9c99692f321c60992088cf8b017204447df42298b960a62088c2b1022238720f5c5cb0ad206bc0f493c503d64bec27c8ff683d706bc0f493c5273a15a42e5829924ba1f04a6285be822300943e982ff08d21c8c0f5811104521864044887b0b8a443c47186ab06d210ec2f482a116960e7464e8f668453009439187d308d20bfc0f58111035e) (ReplayFast.packedGroup 6 0xa1e3a185c9212e1202017c7a1005d0a163888f6c85071f8c13140db81b6045a13bc8f70e2a0a5a139c7050e420082128c321280107ce0d0825103e50986824826084df07e43b1915a84c3074c13081fc84d71f34131c689296d098625e8b0e84b31f7c36142518fa21c8441c423989ce21cc4788624840b139c9b8411b861a046c42281710bc505b60cd847d057d036e0b687b9040a12d405e80b11b1e13a46bb830d01b6156c0c488cf0e0a1c2c6d884df0d121b1c3e6857d2532240a06dc30d18b231746c281a101b636b42ac936f091a468c6da81f30afa36c43e684df0d1249a206dc30d094e369c62f84e90ade13e43168db10e1637cc38488fb060a468c8788d970d42011412185e91ae6036c894422f8ade18b2091ce5d060a1c2206dc2b703ea036c0919196840b05b405884b51b6602f400b8db11aee13ac6c784a71b4e4bd46cb83050e121c7419d41fd8ab24dd20f5c68926ad05b642981eb0f7212d46cb81fd018600e41028db302da36c40d4891710ea23ec0fe88f71b6a0c3c1818577045e36b42e68aef045a2a4c2a885550a962ebc5db93ab176108be01c816d1b6206a448b887511f623dc6da8741061e13a443c906d10e623c42ac863d098615ec3e686c3276217a44cd85431afa21449b841fd807208146d9816d1b6206a448b887511f621cc478833309d2317c25388f71b4e36d43a095851b5e377c5f286210c4a424c6d681fd0b76497c2d88460840b06a448b887920da00e418180171b621f5c9728dad040a35dc32084bb1b6908961879218840f012405b8d8e840b129c6d380171b6208141678dae840b4b8443a88fb10f6171438e85ed1b36141a0f5c1eb10a612d402392f51b6608146d884b3295236ba102c67b0e1644920f5c1eb10a5074639f81d083d707ac25a8d7d260a00dc43a88fb11ee36d4571874302da07446d841f188f6518a0f5c4b512e107461638b2d16be34d20b6c70b1c01055e29281b12aa1051e38693f1064a24d43a686ea828b205439b80208253015c0fc894112d5045627c959280531c3401441098486125c02084070b8e0e6c15c91f681f30c7491680411fde090c42180df0bea070407c883e81c70aac2f693de80ef13e42d9406982620532012c0b3017201a4012807701c63e2c73384eb0e0a384c28388fb10ea3a949808f5a81c702e40348f9300ee038c97d8f950cf63e2c73380250e0a384c18491251f1a04240f18eb4821300fc0a3832903a1038e034898080ef01a43a88f8a80d302cc03480b90212129c03b80e3059a010401281151c360ca416b8145047204a208ac02500d201dc07193010212129c1668041022a1d1c2e7815703e239ca094c22d0252196499b8dbe82af173c98080ff059a01040f88301094e33ec67f8fb5064a04c4044822f12a904560848069094e038c97d8e7309d6009439b8fb700ee4c0407f83010c824c9c000803711f623e443a904901120454141410981c602e403b80251cea04247e08d071a06387498080ff060204c46ce8089000208bc82e410980d202e470e8e7501c64bec7d58025002e03fc34784f106021cdc7e180770e0a11a499f8321065a042477d8d470cde36247dd88730b96098a084c0690172387473a80e325f63eac012801701fe01dc38283010e6e3f0c234933f06420cb412190a51a1201041518569035e07ac0b68fbb0cae42ac75f852f03460e1458a40e380d2009403b804102120094034807701c60bb4034802500ee01040848157004a01a4071807683e32dc419482d7028a08b499b81290cb21a1a094c05d225a520c4af8ed481c72dc402e82a3211204a407181f1205d038e02e84fb05ba038a084c2430546058c3a285cf021107ae012873703d5042626d868906263fbc3f1848f246217d41a586050bfa46fc1e683b91b2204249064077816601da0abc9911f5501de03480b9004a055c112820500ee081c7058dd71c4e09449be873d1c421064714425182ae02e41038e271bae089464080250e8e03fc1598815083a02e444d8f12840f055c1128069004a02e4102820726fa384403b870526ba0744a69944c84770e7c0d180ea840f009403480b902ae0894102807701720acc07f82071cc639fc01c84e91f09081e05c870503a2534c89f4077804a01a405c8157044a081438281630e8a173c3f184db26fa4dec708935d00ee382c6eb8e271bee388c710832504b101de7088b0d00ee38441358274840b129c3828e1b1ce63ed47b28cfb19fe4004192820705f2550c43d8fb1221e1cf41b384691f6d074616b82050cc20742112c069004a02e47b38d031a0e387473a81571f82081c38282f9044a1cf47e1823b26fa0c9423482b1040a3afa11dce751f820c9464d8faa844b136c73a832509ee1c140b18fbd0b9e1f8c155937b0e724a9c77d805515464df47d5420781fe04c4800420580ba00fc0a381b912a20b5c90b8661205e520a0abc0b9004a055c253820525f61cdc70d8e7304763eda102c0b902ae17940ab8c2b085e009438283d882af02e400b8025056603fc3828f671c3a00e46ce887b0b8a443c45a81571f564bec1ef8fbc82af387401c801701fe3674439904910f6238c88785c51cea1c14826832113221cdc7e180171bfa1f4c23483fb0d5610d41b440f581ea1a1a034c0b900d105562538fac81cf129c75e40698166))) (q (ReplayFast.packedGroup 6 0x90c1908365054209f42f4942c875b13e425a8db30d1e006c06d932711fe243c88788fb21e21c942598daf0c3a0cb4128c2511b690eae00d837301b50a9625a8dab054a006c06d8725015e09a66b8830104d10a9625a801b01b6363c1528d77074713ac9bc42a581b612d46c7801b054a36b42739378854b12d41d18db300c6422425a84fd096636bc30e82a48747036c25a8d8f00360e6e27493788733036c253801b06021c941b290df0c6e1fba1c9ce17071f23fc47c893d06df41242d04363a8121072153c2ff054d0cd61cc8b9085b70114188824305b50846154821085b70e3c01642a7a6f2068449942a58d1e0d1423a894684230a94108425f869a32aa108c3630c2d077685c8fae831f385c7e94023826242ba00dc4a704be12d46d88335096a063c011801b01b60d34ab2401b9aee4df46d680db1b2e006c6d782ab069a0b6c34483152a4e123c6be8d9701b6484c1eb401b81b6005c6d98719064a13ac34483150abe36d40c98d85209e06d417b846900361fc40e48ee2831f005c19a84b501b60d34011818f245a266406481ad03ba036c6bb8db31b5636b46be82111b09077606d834d019248b40d6831d09be13e42b6956e831f0cd400b8d6f096a008c0c780db1aee317462c8db31b56365c6d6807f064a1c640688e17239a363c47d88ff11f23614457910f209206b4587905d2a1207740ed800d0002003c02982f7054e35f4932839110c60e7c0d38a810cfe0aac48a877b0931063e6d58ae31aee13ac06d834d18be13e426f8689062a045c9ab884b0e7a36146be8db5031e3d1c4324023866a12d41b7802301b6005c6bb8d711b6636b419287191c2e0bf4662402389f2005c06d834d00450dbe00b8335096a0dba1b8c0db0a0e4cf42758d7a86df036c6bb8d711b66365c38c83d8866b12d46d883931ade0cd400b84fd275e036c1a683150c5a0dbc6a785650c0e0dc219ac4b507264ebc05183351b5a005c6d98315015e09dc6da8d970ba6528406d80171b661c6439e82f717690cd619a937d1b550cd69d783350146365a19ac0db015e005c6d9871909d2363c2838901115a23fc88782f706690e4e25a83931b610e665b18ba4872713f46b883930732046c6d5439981b6005c6d9864b26790e4e06d80171b661c642748d7121e6365a1c8c71927f64cf21c7d223209e46ba1c6c68324190e2617b8f2880470c4c24b8fef004611448aa84a0870b03349ed437b88d23fd212cc73d04b10d9e27d84dd0d1e178c121831127021222196c4ff065909463e984690d4e0d9c416867904a10dd626e85e286e70bfc3eb8c4d28d90dc68d68dde86b30c54011c6890046019c178922f26810ae67f7835905710aee34492d883c7136c27c856309b21a142b681bb0b960aec221914103c50dbe27e93af09b61a2418a848f0d9251fc28743598c02401c6ef43558aae546219ac46727d1082647883548403158c27f83cf0b920fd4475873b100214dc29882011c0e0cd2090c04301ae06c493784c9258a49ec5d5820902424a3431843558ab2512c932435184c2514a00cc73f27421f8c00c43498322361219dc1b928b64b34aa043398d12136c2b181b926ce48d469d851f0fba247219ac44d10b50cce2a092d2865b200439b86f88573011c7f7894b074a184a10cc4dd037634ec97c85cb0ac613fc8a0863504320fe2159c4db04c50a0e27c811789be15b432784910c59036e06d8116843313742da868b09f606ec97c85cb1a76103c31a853107e9078e298840e8237090c18984970a9e122420191f481b7078c05884b501b636ac0f182191b5e0a0c00b8db10e3a02f46c784a71b4e13ec1598dad1c2e23ec44b84dd061a046c911878c8567129c6d384fb0f290a0e25a82191b5e35dc0f180db1b5636cc15c8dad050636c418d881b1afa0cb4022904f05663612196cd971afa36bc6d982831b620c6c05e8d8f0e221a241598d850ad206d4827839f0332166c00e838d16110ace6d78db3050636c418d80bd1b1e129c6d384eb0306033ca6789430fee0c846da8c6324163b72141c0bd1b1e1c4426e867b1be6557c47d88f9001e43c4a018d85036a0acc8c28d96843312d410c84a720e6369a10cc62f096a036c6d581e309ba36cc15c82191b621cfc09782831b6908666bb80bd1b1e36b40e984eb09ba316462e870b0cf637ccaaf88fb11f224040068001001e01444579049115a500c0508d85036a0d6c8c28d7d1b2e0664182839f04320d4c12942b9896a35dc06d8dab03c636cc2538da705724df46d842b9817a363c26e8df3120222b415c8d97008a0c5c8c2904f244606046c2954b1af90ae605e8df3120222b46c7830d244635f40a8813905ae36140da82b883c712d40f182f3894e369a0f1c1e32941081eaaf8001227d078e25a80db1b5641cca5081e3065a36c20f1cdb3040e0cb46b882f31aee36c4184870b03c635f2179cd7105e60cb639f937d061e1a241d6855f1b690bce6bb8c5f1b620bcc6cb82c7008e3d442f48309294e06740c88d8f06330ef46c242f38e1600e4183913e85bf19ec3858df318fa23ec48090f1115a1a8a16bc1cb18dd0b2618492a88583072c922927085730c140cc8a6c856f0c1463e42b3860a131a0bac4fd21064e7c0ba854e85331cfc18c42638fc61d0413142979ea24da48df42938e7e173c773847b28e1) (q (ReplayFast.packedGroup 6 0xee40f9c3bf12da12cc68b8d1b1cf607cc7e343bf80360d341df43b9803602b41dc43c5915e19921dcc96d0e4a385c1dc87251c2e240445688ff221e006c1a6802527de37943bb83c505563c041ad8ec4878b3bac1ad8eb0877323fc88788fb115e43c400d834d004a1c9479c83df1e510eb62f283630ea10e8e27384eb1cf10e6e17983670e890a9e39282a6856f0684499870880cb0eb415b8065003600941e283a307720f0c05684a70036386c97d839b1c4d0f0e00d80ad1c090ee61e283a3003602b470943a3803600941dc83cd07860bac1d1839b0b6d0f0e00d94d51cba017427c92fb09d6128479e93270c220f0a1e6c01b018f009406343b9803600947968e131cce00f42538f8900ba4bec7ca95951be6233c47d8ef1234643c435983b91eb50f1600d8e1f1f1a129c7d6805d09f24bec05684a11f9639dc30883c887874d8421642eb85d64de21dfc02511b50ee618c89651d690eb615b80650bca201c00d8025015a1d4446d84b3074639ea1bac13908610b0e46782c2856f0adc1b1c0bb00350c6628e94ea85d713948ba42df877e0eb215bc08d094e019470d85e5056e006c2538e1b25f6389c70f8df311f643c43598e0a856f0b7c97a8e26811b02fc00d40658ac6019427f837500ca023400d4065876a0ee415b806509ba006c2b195951e7a3e542538fb509f202b426c8e7f0cf213ac28388fb120243c445682ff0eee1a9c76487cd0fa606f49508fe085b70c4401e904f244613e402e84dd0ac6090c03b869105b636ec25287bf0c520bac1e288e0825700f4188904f0d210196032801b025613e402e82db11790b5e7968e671be624044568311003600f4911904f1d6a0b5c778412b894e04ac1b142a5836a1662032c4dd00360c6427c80ad117a44b4308806505fe0f0c1e48467267a23ec48090f1115a51b4a0493d10f9a3a041528e4c879313a4216893d11fe4c9a1e1c2ff09d2334c72e8c4d28121074993406589f21c2c33d84e909ba158c7ad83051be623ec47f90f1127a5024a3686dd1f2e1f343f985c9254201dc8c48065036a4bac904898e8633129c18c8363894e33ec7c4801b015a39cc99e8c4d06c50ade1dc83b500360adc02094db0bca0ca40998e051c4e384c99e8901115a1ddc3348b711bd2035c6fb42b7a9b60adc71384e909f2006c8968611117a14dc02e82dd029e3814709932711fe240449e88ad085a1ddc6eb81d91bd10ade15b8e268773006c05d83b91c4d0f063e68286877f0b14020830b06fe46fa1dcc3b507720efc16fc01b058a01047028ecf061646fc2f482df1bd20dfc08243bf9c4e0ee41da801b00ba13e416e814f1c160adc6f98305117a23ec896853721e21884a3694090f9a0a1c71442b79c1654d415b43b9803602eca6d43b580360ec605f8024875f02e42f243ad858a0104767830b290e46fa1d5c01b0172536a1ccc19f08ce3a34810437184860c442c1435f90f222a443988f1033e074c8ac926104090d2635284eb0b8a23fc28343418fc6173c2c942f3803600941794319860a0bfc7ae42f388fe0082145c18927aa4f340e692608513066c09c851d0db509a6412905c84bf1c647c4425188be11c423b890883ff121c91091ac83b34a7c06dc1ff0682424a00dc4b505e612d412f8d8f0036036c1288d7709d607646b8830104d2317c39283d9069244fa12fc4b50036036c1288d7709d607646b892c9264d076625a825f1b5a0c6413484dd04a235dc27580db069a0a2427d801b0e4a4c9c47c868f06be178c82493810aae36148f281d90096329c1f1852d0516058a18cc25101b60d34064425f84d213747cc828884a312d412f8dad09ce0c6406d82511ae2006c180826918be1c947c290f306934c9c01b8d9711f635f443a83bd0692022212fc0db04a2097c144431981b645ac128c4b50036036c1b88d9705f612d400d80db0e4a0c646d68e1711f643c41b88d9711fe243c88788af051209441f48dae84a313ec1a6869504a10dc66af8288863309a426e87bd051312d400d80db0e4a36cc27482891b5a0c641c98d76863312d41b88d8f015e35c425a82891b5a36cc274801b0cf609a462f80db0e4a37cc7c290f311f2001c01b8d9728060c646be437180c613f4144801b01b60d3425a8dad1b66127c29684e90cf61c9470b88fb11fe23e4878910f127a23c49e68d8506e235c43cb830121e64c8c19083991b910dc613484b5051236b403184fd0036036c6d9849f0a5a13a43928e1711f223c49e68d850ad223ec87888ff221e13740da82ff0dd651b419087cd29fa424a144c4f9096a36cc1348c5918ba006c06d8725075635dc1b8832511fe23e4887893d20920a24371842d20ba4a146b887f30c22012c0e484a522fe462416d8db50b96365c6c782fb0d010eae25a8db309d2006c06d8725069a37cc47d88ff21e2443c49e83ab1ae2556c18090f326460c84a3583998ef20e621d5c0db003609a405782ff096a36cc00d8df3120222b447d90f101b651b43e68d8f09ba36cca0487771b6a35f4152c1bd254109a625a8dab0036036c39282a51aee0eb4134801b01b60bfc00d80db09d64c9c47d84b511fe443c1d58db309f6243c45790f10e4a0d3434a83af1b2e0fa46d782518c3a051412843ad896a36ac1528d770036036c17f84eb07560eb21d7c01b01b61c940228311238e) (ReplayFast.packedGroup 6 0x14dc1e8814b00f60a841fb83ef20f60da4190846d21263f6c2d8811c82330394004805300b2017c27e807f01ab0c04392910710ea23ec70b910710f222a443d910f032e006c02b80d51e3212cc4c681c916f209d47e388eb1f9d039627480530e4a187c00440e189d200dc7c2405f8012014c25387251eca017c87940c78036015c25381970272035485b898d02aa07244758fb680ff006c1a680251e52535446d900125f621d479e88fb2679016602c801a80a7006c03f800900a602d40128f2d018e4beca398f94818f1bf400d4053803601fc06380531cce12cc10b8e7a80ff014c253807e818f014c00d86f30012129c970887511f601fc06380b51be612cc08c40c7803630ac97d8df31cfd01fe00d80e51ce5019600d8f2d016a3972029c00900a6006c04c805981060d34063405380a6002400d80250132258a029c01b00b2014c10b801b00b20b14020805300ba0c2c7679183052d016600d805900a600247ad830900721d4497d9595227d0166029800901c20164032807f02464b8443a88fb10f222a400d92fb05a637cc7e981d300364bec0ce83e1042a3b24099803f28ed048e2538f6b02f21c2c103406580b20384029800900ca07cc01c92e110f222a443988f1041a006c02e80990966048c7e784fb0c8e074c1af819d1e023c647e394a31d8907ce2758f6b1eda06740e9871d157e141a070c01b00a6176c004805901c207cc253821b007251cc0bc421b8036017427c84a10c4222f429b92fb05a60b7425380870c8244fc43d887710f21c1438588b51b8622a40bc8fe1033a086c764803f022a51dc78281332a49086e0ce801b05a619441ba8139216e3f2c2f481c9050e19dc418917e83e70164004842f0072190409184bb16f1048e89f870b04e9038602c80530012019403fc01b25f602347948f3d00721c2c89f4065803602fc46d405986120022029c6ad00a60024253801b25ea3b3c7da85e90cf61c2c184834880a7129c7c480590012006c25384eb1eca3ebc67d8cff25c221cc43c90491152019405f94d503a6073c91c80a100a603849dc8215087a0f741954065894e3d94970887511f63ebc3858e1680b3002425384eb1eca4b8443a88fb11423edc25d8df31f69002600d81f30012086c012807f05ae019403f801b0436009400481f305ae048c10d8009003602b402c4065801201fc03282ea8247006c0f9807f0436009403282730012048c12282b705be0a9c16b81d31c2e23e48248b0f0642129c8e3829e854f0b7c153801a85bf006c16b94d4856f006c01282b701a20a9e15382d7807a0ca4166824323560dfc0a9c3eb02a50a9e25382a71fd50ade27583930036009479b42458246026403f8065043609cc00d800903e6091416b82b703a6385c47c9049161e0c8418891c7244604aa15bc2d7094e026400d82cd007a0bfc23382b71ff20c4489491ab079a488c30190bb174d0b5e04c801b004a0adca6a4245801201fc091801b03e60b34032821b04e60c9412282ff0dd6230c8788c56848b1b34004807f0132086c00d802503e60914a6a42a589ba0a9215bd2fb048b0b34122812a82470adc2538099003607cc03f8065043609cc01280091f1e3e2470b92fb1f2a0b5c16f407f80ca086c139800900fe0bcc197832709ce006c01280ad024639da179c01b00ca002410d802504e601fc179830500360c9c70b8901115a02b423393ef1ca64f441ad8e4c865f006c0568e62864f006c0568e78860b002410d807f003602b473342f3803600940568e5c82f3006c7b292fb1ee101fe0f980650012086c139807f02f10ade00d821b004a3cb214fc01b004a53547f882a71f3501fe275801b00da0adc97d807f053e141c16f8f950b1a3f2a16fc8f909d60e3c1308f8c853f006c0128f2d1e7a0dcc79a407f80360adc97d84eb0132009401e82df03a6557c283800f120222b403f8f9527de37ac9f68f0503020a7c764407f8132006c0e988f9120222b4275807f004a00f433d838f2422500c2ab8ef1036a413c15a83e11d690b7e275801b004a3cb41c98f3c854b15a415242b789d6026400d8025007a53540e98507094e0adc4808f8902aa22b49f793ed1bd63be475e8181053f15a415a904e82f3019410d81f3001209cc2758099003600947c78f3700da0a9c23384a71f8a3ebc02e92fb1fa60c941e48ee30c2207240bd84a30ad206d4817817884370d8c004413f8c420cbc14f400983e6019400d8c831c42139c1da8e05001209cc7098e17094e23fc47c89011c3624f447888ad00ba4bec713867b06de375c5f28ddf0a5a184431093cd0dc237dc19090930b5e07244a893ed1bd100261da8e05003602d46eb94db00fe074c97d8e270e1637ccaaf88f9001e014402980090702157409f8e0b042f010416f8328827f006c05a94db25f6389c6eb8df311f241245878327120222b46408c85060a31f42f785eb042e218c232813f04350bae00d834d004a53542538faf05e6055405682ea85e71c9400d834d004a535470b8901115a23fc88784a70dd64fbc1908ef9036a1fea0f9c06500360eb42f280ad03e6006c05683b9003600f4392834d07460e6c1b382f30e8a0f3626e83110486471c347904f0de90d9e00d834d004a1c94a6a8e5d1c2e0e3c1b38f3c87370ee4253801b069a00943928f3707363eba1dcc01b015a))))) (q (q (q (ReplayFast.packedGroup 6 0x34401c83d911723e32068c07703ae10ba03bc15501ca014c068807701ce0c94275850711fe443c84040e789d63e341a88f8e80ef014c072815501ce006c02e84f905ba002434a8d6f022200f426f8315245618b403b856b03b222f408b825b219612842d6865f057646043358775180d076600484f90c5a137c3449357062a005c76e84888223014c072815501a2076419281111c460aac9ae839081cf129c27580091f5a386c1618507192e0a2407341d9894e00247c68e131f12233c26f81eb1de103460728053094e00247058f651ed23d6c26f88cf01a23bac0f58f6a82ab07640aa803901ca2c3489f41d981ca014c04c815503b2077402f81e102f700241068689062a09b42af817b0406237a0f0ce1301a238820eec1dd09663e447e783250efa562a0eec05f03b3129c27580091c363e24192846705ee0e1c7718ebd0396325c77c415581ca014c25380091eca3d6c068937d1ed504fe00d82d300ba048c004830f0e7e047409f40e58012005c0aa8f710012005c00d80bb01ca389a0aac15503b203940ebc053094e13ac00486951ade006c6708f650a0e23ec47c8875220e3ac40eb8f69119e098477581151ed507660aa805309d610bc01c88b9100e0554029842f0072031c2598fdb033a0a720ebc05309d60edc0e481cb22de3baa0aac009003602ec03f873f29b604440638e2926fa04ba088c053041a321c70594db09d6002434a8d6f0036387c28388cf11f623e46fb888d04c2388408a859d0ca237a203fc07f0035014e1da811100a602360048017011a3cf2029c053076a0444382801b29aa017400480171e7a335c38887151e723cfc1698689061e048c2af811d1e6a04fc79b8559029e4cac755414f8036017400486951ade00fc4a8923f28ed04fe00d82d300ba002434a8d6f09f222f425085370a62186c84b83d10f5219dc34f88ba8247091c09f411d88e20cc41c54111876a014c0728f2881ff0ed446d40e580720e52070c2631fc103560048017050a3dc2063c2b30011014e00483b5002e3cf40638053076a006c05d808d8e323cb202dc009002e389c3888e2280a7023402d83b5018e03542e994d511b613ac00480171e7a3cdc796832500a63cfc39e8389062a2ed206ac0c700b60ed40468f370012005c79e8f2d064a006c01e8315245609b491181811dca32fc75540c7876a3812046c3b5003602ec702405b8036016c02e84f905ba023445e8531076a031c00486951ade005c00d8f3d1c0a3cd401e84df062a48ac316825b0302155c2468f3e811b023446d40c780be016a046c3af003501fe05d85e480bf4df4004405b8756535202cd04f05ce4f1a029c01b0e2a075a004c009003601641a680251e76014c71284a71f66016c02f8e7d05fa067423382d501120c8443c9093115238ca02fc01b00b20d34012805302dd016600d80091f2601642538fb30966085c7eb40598012017c79d80531c4a006c03586d3094e3ecc2758d251ade3dbc01c80591f924b04259887306be3f5c82490451fa221847818115134e3b1a02cc00900a6389401c805f1e76006c03586d3094e3ecc02e84eb1f2634946b7819d1d4a4e34439887900b212cc82488f111523f7c7eb92fb1fba01847e881d3161e085436b854b0b55018627c84a1066e127a02fc009011a3e4a02cc01b03c24bec0ef40538012006c02f80090036014c2538fb300b613ac28380090036014c1a680251e76129c7d9805b01fe23ec47c8901111a41244568059119e3c0c0308fdd09f601fc7e881d30ab21bb40fe407f8012006c029834d004a3cec736877703924b1c76340618012014c00d834d004a3cec2538fb300b6233c78180d1250a41747e881c90002002c9638e311d8d0166004801b00a60d340128f3b00b2152421f87771e064d4476340598012006c02c805f815a39f202cc0091ede014c00d834d004a3cec2538fb300b613ac28388ff221e01641558fd725f63f74192908080b30024029801b069a009479d84a71f66016c7f240538036002405d8f928013006c029834d004a053c00484a70e4a01640b3805f008201fc06a80e100c213f497d8329117a04940638ec9253e477c43a88fb1c2e036c7e940c7a20e21e4454877680c3038400d82cd00fe0104253816700ae0d34012814f0e4a3ed403080c71d7a477c43a88fb1c2e3ebc9e9807b1c3248fa063c503094e0c043928037220e077443d8879221e22a406340d58012014c02c805f01ca006c02b84a702ce0bb406a834d004a053c392811110ea23ec70b84b304ea3b147e78be5095638649e9946682230024029805900be477c03f40d580fe0bb427e80d481cb0024029805900be0386a39807f803601042538167069a00940a794d509fa0efc97d8329117a3cf46ef81250486189c06d929f1d56535c164405f8012014c253805902ce006c1a68025029e1c9403f805f09fa039497d88bd01c205e4800887921e622a470885370eee076476440e181ca017c004805300b2377c310807f01c2044208cc53703b10446004805306021c94274935b094e059c00d8057069a00940a78df321e623ec7588f6910ea254498d93eb1dd5039602f800900a6016403f80e50232002402984a702ce006c02b834d004a053c180872509663db47628fd9200243cc088803f10f6139c3e6910f1f9e4f4c5f28ddf0956) (q (ReplayFast.packedGroup 6 0x14c007800900ca02349808168810f1c64879405f810e017c004801b00a64c0402d84e9001e328473b8e6300720ed472e819f094e22e414e8e730e0a1c64740805d1cce0b4c187811d0246053c93b8e4c810f016c04384a700be002400d8053260213a40078ca11cee39e47318e73033e00e414e938d1d021c6409f8e66810f006c00783b11cb9017e02f805b0012136c00d8053260213a40078e630072067414e938d1d021c641318e6680bf017c2cf800909b6014c007801b1cba009439f8263025e3a0202fc4a7001e002473c937d1ce5016e00d805b015a017c02d8053003602d401283c309d200246438e131c3e1c6428384a711fe23e44808e1b221e23c445693011c16021c0508e210c4a0c8484040a180a6006c27e88bd00121a546b78118810f1ddc6f4405f8036016c056805f010e006c02d80b5094e386c27e80530036384c2538e1b117a321c710802500121a546b786890a9e15942b48d370a32119c29d8df7090a2d440e68654810f002430a805a80bf006c02d80b5004a0f0a02dc4e9001e002400d8dd700b602ec38c80251cba017c73b850711f623e448091a311e222b40438e790516394c3bb8c971c99021e274800f0036002438c850711f6468c02984a71ce6137c01e8ca10d2a35bc27c856d117a14c4865922b0c5a0aec0c0835480bf014c007801b0176009472e817b001e129c02f8e7280a7002400b805304e901fe00d80b5004a00247b58e170a9e23ec2b48b0d10ea05ca02dc00f0036399c05d8dd680a7016c02980ff010e01fc47d4087a67a016a03fc87505fa2d1a029c01b0bca02b4029405b80b61d4203bc243020646fa02dc01b016a014e0078c2a80970d3c19a400f8036003c00493010095014633887e70ce5012e04c8051009608344b180530966388c004800f00a2012c106801b0132005c07c405380a2003c00484b31c460c74911801b001e010404c8009002e3fbc12180df0bea0e32028c01b001e00249808051009612cc68e84a71f62003c27580090d2a35bc00d84971fde0cc45b883fb064204244ad8f0080a30024007801b260201fa025c01b001e002498080fe801f014402d8053094e003c028808701ce012c03b8009002e3dc43e5900110e621e482488a900be3f4c0e98b0f06ae4ee2043c04b001e0342028c00f0012005c713800f0012005c0438fcb00a601dc382804b1f2a079c0288fd303a613ac73681a1114623f447885430409021e0298009002e003c04c80770e0a012c7ca81e702f601460048017094e3ed469486951ade0a0a025c04b00a2016e029800f094e13ac00486951ade005c00d8fb51ee234a401c92c110e60d7c13a9049208a3f4c4308f05022a269c7644051801e01dc3828009002e3f2c26d8051025e0382028c009002e003c253937d1f69012e00d80090176003c00b8e26801f02640078053041a258c025805100a608342e9800f00ee1c6404c8009002e1f2c7c78e1303a6040413080070026267c4458e310406325c75a404b8096014c0078099041a258a025c0770e32003c3888705094e002434a8d6f19e2097c7c882831c25003e025800f00a2021c050801b00a600e402d805d005e0b4c00480770e0a0c3c09180c7029e0cc411284490715031e029803900b608342e980770e0a0024292959b010a21e445480c703da3b0c09c851d1d522ddc1268bae818f3f14ab88ec080b7129c7d7805b1f590286025800f00a201dc0298f691ed604041af80072581021e025800f00a201dc388805301aa3f1c7e7803900b70d7c960404b801e016c01c805300a2006c00484eb00ee1c5438884a70d2a35bc043804b1f6e3f3469792c110e6412482288611e0e04544d38eca8097014c03b871100a2003c02d808700360b4c025805d09f20b7409f404b80120c3c01c80770e0a014c25384eb0d2a35bc00d8fad1a02067c960887310f2412482288a910c23be44d38ebd007e09441c583210142213c0e4804b132d021e01c84a709d6002400b801b1f623f1c02e84f9258221cc82490451dba2184780896b134e3b1202dc0770e2a1c442538f6d1eca3dcc670813e801f006c05d8053041a014403b87150132387c6438e2900b6536c16980870ba638840e9810104c2001c0078013133e222c4818ebb1c62080c29685431bd222f4664919301ae053c267818102f9021e00d80bb190e04fa028c00900ee1c6438a81111f2e1f8c06380e509b61c44382805309d6006c0358f5b1f1e33bc675803903a62c349cd8087261606742f4887310f222d48259049115200340288b0f27720d4c12b411180a60394063800909b601dc38a8705041a13ac187826323fa3dcc2eb8fd50bd200e40e98ab3033a0c0c8258f0715de00340d9844b1d95031e06380e500ee1c64388805301323e440bd8e12818f006c05d80770e2a031a072c11100ee129c0728008822300249be856300ee1c54253800907063eda072d37d04bd031e0638e2880ef014c03b811102aa03940688009002e3f2c7e9818f03a624044568e6c82ab0554088807700a6129c00480171f96389c7da88cf09f208bc78241118222055603b80e502aa0342088c05301ca01dc08880d1041a002400b8e271fa6074c48c837d1e09055603b8009002e0a3a088c07700124df425380e78012005c7da40d18012005c7ca407780ee0554072805309d6) (ReplayFast.packedGroup 6 0x21dca7188e31b8602040c680f1027636140668db1048a15bc3eb81e929f210e2149c065003508f616180250189052625c82cc8013002448b40818012196a032c07f0556020403281b902920b2402680d504c632c417c82a9043637bc0ee87391dce1c5c0f941498556020403284f7069a1ee416680d503ba0a4c10d8307188a21ec43980d30b8a412485a81c922de04fc1458149281207ca0a4c4f90b96158c0dc847b229e018411e814919790a4e0dc873f05260b2c16bc12f03e50b3605f805e85970774187909d06710b26012805e858702fc039424f932a0b2a040c081054e03540f3805f0276093c13142b78276093a040c2a70556079c032807f01aa3d0c15b84db0e7e017c09d830f23fa484c18181a3073e020454642b789ee017c10d8c4510e621dc8248dc3216a072415b82bb819a033c71d813e856f068c1cf823b0aa203c2155c2a700e508ee01c823a854f0a9c012807e854f02fc03f418381ca014c0148182849f00d402682a910d1088609e82c0830708340c1822124e6488a110c20d01920a7c106815101aa06d418681e704420664737921314da29ac1278a7683070834064956109ee0a7c0f3805f027e060c160429f827a04e40eb422182721332014c0bb007a00a4015405991c63a3a015c21b04c648ac0da81bd027e079c09c829e805300f405d84f709ba1b34aca826300da0c9423380291dc6081c0e481d30396081409f8059005504460e981108003000411081ea853f119c0e58187054d088603981ed0176098c233832504420a7c9168181036a06f4155813901363a8a155c1b50302119c05d86cd054e074c0e582db02210a9e44a9284853f02ec131822108ce1c4c19284f70d9a086c17f8ee303a60b6c102400183d60a7c00081ed09ee083413183250e26035415582f7254e072c1be813e80030a7c0f680d504c6000410d429f817601ca0f1c3cb0c52333a02dd2250c1e46fa000c2ab0e260bec02d80010e71016e15583250e260bec02d41bb8806496a072c065003502e620080f880cb01fc0328053053e07ac05c90ff017a13dc072804d04c60c948a188871106221449e886d122606ec91686cd03ba078406a8ee703c600d415481f3040a01bc38b87f71d36152c3fa40e5837602f405c84dd0d9a0a2462d80df1dce078c19280e5048a0c54915868906b2443400e8c6305e2064c2288d85069645542b48e830666257c664429f817230140f5800f0376137405e82631962465406a429d895e386a004c0090ae90a5e00493b4851f00247a6428b80122a8a144c00918cd0a1e0048d44850b002471f4283801238f213cc0091c1109de0048dfa84eb002480a427380123f9a136c009201d098e0048f8a84c300247ce425f8012401212dc009201509460049002849b002471c42458012371a11cc0091a0508be0048d06843700247df420780123eaa102c0091f7507ce0048fc283db00247de41eb801239d20f3c0091d7d07860048d0483bb002468441d980123b5a0ebc0091b01063e0048dec82fb0024770417b80123aba0bcc0091d6d05ce0048fc082d300246e6415580123e7a0a7c0091e5d04fe0048efa8233002478d411180123c5a084c0091de5041e0048fa0820300247f440ff80123dd207cc0091fc5039e0048dc481cb00246e740e18012364a06fc0091b4103560048f6681a300247af40c780123662052c0091ef502860048eb2811b002474c4087808e0b1c84e85cb03720c2c12180871ea209e4a6086030bf60e946dc877128724284aa092210f8e0ecc1f68c42810f011c84e85cb0616090c19d810704f10196032807f80123cca032c053017230e405c8a9880bf00246d4405b8e720d9400683c51185014e0048e1c805713e42b184d8803700247dc400f801202e46d440098036014c004801700b6003c02f84a71f6a01946ef80871d9200fc5f2807f0c4e02d4012802b0ba63f4c02b89511f963e5420986951ade4c040bc82f92002124c11c855118160b840a18a9280ff0194004801700b6129c7da808700fe3b22043c009002e016c007805f003601940158fcb016a3e5409c839880ff104c050402b80ca006c0298009002e016c00784a71f6a2f942968ddf0c42104c02b805f0d2a35bc03f8e111fa6021c764895127d63c140c2802a810f0194004801700b6129c7da807f1fa6017c27e8ca507e101fe004861500c9017e02f801b069a009402d83230011003e253805b00a6003c00480170036389c2db8fb480cb016c0048017001e39fa02fc05b001e002400b801b1cfe02d47ca405b80be006c029807f016a016c274800900ca021c38c90f326023da4586935a810f016c032807f0036017c05a8f8d033e014c0438be50a5a015c017802500fa13a400780090d2a35bc98086f3007222e4960887310f241b404680a112a23e3c2e99193041208e42a88c0b028625ca046c07f0036017c05a8f8d00ca016c4d38eb4810f006c253805300120234052407f80ca021c02f805b094e059c02980090d2a35bc00d8689260201fc01c8ab3011a13f413b854f0ad234dc2428f06811b006c02f80b500b613a47c4825f21e501fe043859f00b6129c02f800f00361bcc7b2871909fa01fa043c05f0012023430a801b00be02d402d84e9010e3e3a046c05f00a6002400d861526023daa032c01b00be02d4012805b09d2))) (q (ReplayFast.packedGroup 6 0x81c02a80c1060608140fd856f01a215bc1a687b903ba086c10381f30d120c3c39f904d251603c40a48321039208948f9827101ce101c12485330ee101960308051013a035401c834d0f7203b427b867b25c221cc43c904911da41b407f811d210e07f409f81dd040a04541038055209a0194700411d80c2006a07fc05125c221e4836801b0632079a032c065057d03ae8368318813b02740f64061813a014407681ed03ba035401c80610436136c344830f05661cfc0f486c50d8e07cc2f487cd025e13e40ce830308d6081c045887b10e621dc45a88e32092370c21b930906ea0fec09f925b03cd018602f81ed05a607741a687b901da014400c84f725c221e445480bf040e0174033806103ce00fc4a894770266050c1e880eb037604fa075c1852a49018602880ed02724b8443b8dc310e641240ee834d0f72047c11d81f30016018491c8204817f4b844399049039e21e445488771b8621ec45a8307007208bc11c92372516413409f81c922de0a5c0f3839f027203ac008825306a64f4204ec0ff00a2027407480ed0032017c00d808500ba014407680d500724b04439904909ee4114430813f12d6092431786cd090e08fc06b887920da22a443d88e3033e077418786890292548418180bf0e8204842f483d5207e050c0a582a1023a0f42090c1dd23521b0c25287cd0fbe1f6497287710a62081205fc0ed03e602fc2b780d0810b035400d819f010614940f381390a3a021207fc09d01d24df415980bf8032175c31780ed01321b3410281f303a61e8c3fb818d06ee08948da8c3716aa2eac3d9409d80a2086c61380d480a3014c05f809d008a014403594a900e5027e28e81e6813b02fc02984df06360144076813d00d6006427b809902da15dc04e80d5027e348c0a8852503ce147455585d90e8209ac09e804d0a3a066c9f0858108be240c483904910da027c3af8254817f01440358c0500a6014400c84f701da04f407f8189013a04fc04c812103424b1c0e480be831303fc029816d062e488c00d416d8132060c00d40ff80a203b409e805300d600640a880ff0aee14940f3851d033629cc0488a910fae05b420f93e081ff0144076805309ee026400d84dd0306011418b9185209e0604110813e81db006403f40c3895e03fa05fd245216902760c482c0810f02640614085838e0e7c5398ef515fd019636a82ae804735448c94019810e0a04018820d0132020c0328019004613dc8c590a3110221d40d48084810f021c0118099004a027402980451332008c04c86cd017d0276076808700a6008ca4d809d04c503b61648087817a014a028c0530176017a00cc3b1041a0264072808300ca008c043801b040a07740f0805f231612bc103801904c612e40f6805103ce06e41de8ee7027e064c0f94051841a02640418065004600c425c81ed0c02021c102918b23fe220c4368887127a01340f081dd0276410c037813f054206bc77381f308ba184402884168033083404c8083010e008c03281e1003201ca05fc6890626125c7f78243246211441c640a189723f3a011c099041a008c04180e5010e02fc102821b04c615640508572817f02f4011c0bf069a009410d8053045e08e4011805e817f098c05f805f041a02640298031009a086c11c822f010e081403284f7061219bc8a58a89027e21ec439887706421714824886d2a1645cc1858f7903e607240ed84d708f644f40f392770276068c00d806f035e11bc574409d83ce0adc06a408783a2021ca4d809d0502074404c820d010e020c072827d2286220444680ec85030ec402f427da92a04fa0f8c0bd04c5077e9f887d72909074604e8099041a021c04180e50762017c10d9143110243c49f8409d84c602f4043c3b1010e02641a680c4810f1ee4106809900ca0ec40398263010e1cfc30081d1213a1102043c20d0132014c1d8805f00ca0b1c10d8087013a006a076c0ed03cd027610d867b09ee1b3489283090e0a077c54481f103e5021e2e5805f009a0b1c0ee84f70612452c544887b10e60c842e2904921fe502404e84f9010e2e2c7bc81f3039245fc26591010e8601846a392d309362d7433a40e78566039a071c2fb01c509860d882b484b300cc95b4077808e01da11ecb95165d07a6a908298834b005c0a240a58b9e0292091c4db0681019e033812280070d34001418d8b3e04ba0a4c247244103c62ff825881cf31c417740d1834218aa052c73d1031028627b83da810309f48e7828080cb01fc06a805300ca0094131900110e641248a1805e80cb03540298065069a1ee41498149010202fc0f6873f007213dc0d483032a7621cc824805f009a428c82581dd0642072418791f3044a007412380a1080642b477640a187f604fc6a390e10db21b445e14081817e017c10d867b045e08e4026803909ee06a4181953b10f621cc43b88790b8a238c824886d20da428c82587d72916254c0f486a9027e2d2c237909d03b60812032c07f00ca014c0c68025010202840bc81d72aae450a040c0251e8602940d2851d260a21cc43b90491b860344040839f027603c424a80de81a303448a180c6814b029413082b701cd06360c681e683d3013403785510b0106360298f43047a019406a8293017e063439f851d034a266c181839f0bd20c3c2928b9729ce1b0a0c6c51d034a0024181839f10f6) (q (ReplayFast.packedGroup 6 0x13602a800f009a012c017800303e201d406a81e704320aa409d839f003609540d3851d0edd0156025802f00060154038909d036e0bfc03b805d0fae01a409f405d800606dc0228d6d213a0a1c34791c7097e0d0c19f805d230d01de10c81350446344a038c00f00aa012c017800300ea086400d852505fe079c28e81a706220dc40498aea80d3065434783112a822bd2030c7050e46008202ed08b1019012e02e804b001e0264102813f051613d42b08ac1110a12bc48982070c86169a02ec04b005e01740d28003035a01842e887ed00ce2c9c131801b03e60bfc0d384691772079c608808f044e08dc77640678fa61f5c12d4061805e003c347938101a5017605e800280a307b42f680d4809701cc0018025017a00ba01ec2050a5e081a007c02f001e000a017c099007a01ac062803d00d612e401781ec807b000c16482cd000500a62b484d8800701fc02880170002000c0b9401f8e3e038a001c03d069a0264064803d003e000c10d801b027e254c482843e803f019c01f8003007a0d3404c80d7003e13fc2b7806103624b1c0bb927b03ea017403480710bb245040148d670bba025403b814b2a0e4874085957b1c5a120c30691fb0b7a1bdc0254077869a431c14a804a80e34b1c0fa856f036249ec27f80d7007e200439b85dd09961be437f88ef053600a46b3814b0f5248742ef4069836205dc127805da58e07d42b781b124f613fc06b803f00ba4bec16e896b048e0f440a59507243a16242914061803e000c3fc401f8006019c01e834d0132174c03481b1003e01845ff846d049e01c4264909b04f649ec5d5926b218e41849bf8c09181e153455440718132018400f81b10ba6035c01f809704c2133c26b857103aa14e40a5807112d601dc863812725fe03cc13f86fe80c306c40bb80d7007e069403080970992426c13d927b17561d4c0ab937f1c820a3403d4061803e06c406b803f04c2133c26b81d500e225ac133806100ef0b949df4061a5fe4dfc4018702803f06c406b803f003e426c13d927b1756055c9bf9216803f017406b803f0ae2259c0ea4003807a0d3404c80c900d21374001878100ce488c01e809906b60184101801f0bae02145ff401f869a0694127400380d2137427d87930132019c034807725f6488c01e834d00c2080c00f85d702c6000c042c46d16922d3200fc06700d200f440a8003037a00fc04294c101322a0c02e80770406018497d84dd2446021c204902f0a76007c1dd9216810f13ec16e84a5168a1b9c5538d910a42043c912840d030e04fa042c05d09f613740a1912d21121b9c29d8565154d01de26e85dd06b5019e0f3821b00ce04e401e801b0336147403b4069810a00f2033c03d010a13743c0803d010a019c01e834d040a081c07484f50a5e07b444e81a5027e175c0344067827213ec1028067223204fa042c34d02dd01de233941c80d306d41528cb70f1243ecab6852880cf13743cc403d84c6019c05d803d00a5019e028802f00e5016e97a80d480a300040b9403d8436000402d805103ce441c43b8dc310f622d406a8307007a019c00d806903da17b41ba4069800205cc035862f25f6081c27880be80cf441c075887880cb1c6c08340518436000402d8051007a1ee4000809902e6098c0ee80d502b207b418392e10bda21cc43c90491152019400d8067027e06140e5930917de081c10284fb276e07cc39d820107ea23ac40084cb0a6e43ac44f91e307a1019e01f81b322de15a40e4928b040e01744c38f7f033a2bc2032c1ed0bda067c884405184360004028805b82e6015697a826280a300f4000808302e6035497d803925c2081c91b887300aa04fc824928b24720724102916f0ff100f60398263000205cc017c05f003312bc839820680030064000807e80570b9c26c402981ae06c40ab8cf905b20d1c1e88e410482040a000c051005e017c0008077007a00a4015801a8053016c0f3802f04c61ddc45288a3111a41241344001845e08e402d81e7005e098c04c806900a6019c00d800100ce006c017826300b6079c11c822f00d2014c028805f0d9a0264095802880b7019404c80770106016c00d8c610305016e02d806500ee119c19281a10136325c09f4077805e00640b7406581320194041821b00ce006c26e93dd0305019e0a3805a80cb016c10d8239045e014c1808131168d01860e5811080b700bc131405180d600bc04c8019019100be017805101060064043402f80d600bc02d80612602086a030c05101da01840cf8ecf0bd24422030c05b2602085c10d80b9042e081c33d8041058a0c2c8df839d01da01440ce806103e63b3c02082c5061646fc3c785e9048607741a685db00820c2404481c502ba21ec0e481d3027e17148b782050b8e1aa455783c080c30c24472950a80b70104162830b237e090c02880830032026402d8ab900ba490403b815280b73b3c185804100b60b1412186cd00c2086c34491f303fe0ddc56d40619d9e17a407680510d2a19ec383810503ce065c1848958805f017c04e834d0f72018402880ed003213dc16980d500720194042803f0036067c960887310f2412482288a910c2030402e802f00ce51dc4a881330286085410e83d103a6117c19880d10232045413640d1861e1cfc1c540c180724b044399049208a218443c88a910f6238c041813f01ae) (ReplayFast.packedGroup 6 0x14c04c80b5004a01fc05d813f030a02e40b981dd017a0364066802700ae00fc2e193f905fa119c0428059021e04cc0a58c0b00f202fc06a818b10e621e482288a924ae084c3978204817f04fc029817303ba026405a84d301ea086c03b85e92b2a19ec8814059813202d4012807f08ce027402982fd030a077402b803f0b860e7405f80d509a60ea41d280771b72184c43d8059226102fe04c80b5004a01fc233809d00a60bf40c2824b031621ec43988e3208a10ec21992570f9a0fec1028c3b0c2a097205ec001007e043401e81130266541c04c8057005a02ec2e193f90172027405a802500fe0774029813f1816090c0c280d5031621e498e88a9098a49e405540bb8002026402b803f0b864fe44b580d72a0e00f42b4927b03ba493a05cc099016a098a04ec0ad0131026e394871b1f25026600081ea812f15dc049c001002e00f2047c05f040a079c447813e80f70c0403d4087800200f2042c0010d9a00f203ec20d01c901ee0449041264501de6c4821a80eb1d1401040738eaa1d94203842480ab01540ee84d301a901560128039237a21e4454807f27de0812027cdc304b1010e15f890b27e100f60f5801b000b00140588005016e00f403980550086013c2578101009209ca039c279050601241424055800a00f4039819f00ea02d46d8804902d100f601e80d3009d00f6029803d016e01dc6ac80b501c2067c2e980b5061e466c9cf908300aa031a03bcf4500e501d609e9493258501ce05b807e80ab05ac03d404f816a013a01ec053016a00f4069804fa9e6369a021d4f3080900f605b803d016a361402a919b273e420c06383fb039200e44d090d9225d00f605b803100aa4e7c84183fb039226844398879208a22a48978f4b1dc90016002801a806b34cc009943c800b00141318035007a086c02181e701d624c201ec035007a01fc02780ad00e501a603a806880e700f401a807f009e01cc03ac1a1043605cc17f807680e700d403f80698436017c17f80d502e60aa403a404f83420a0c142829127e219ec38689312242469c836824d0096254c1fd94ed04ed00d6131803d00fe00d402780ad08ce06840e3818f0a3a04e42928a730d6a2c4a027c03500fe068414f80cb02a2119c034829f08ce068410e88a710da013c0ee80a2809f013c02f4069862a2cec27e93af0c5a01a42b785d314ea2aa454990e702e2120c3ef8aa108362ad2034c3150382234c2444035807a00d4032c0ad00a500d603f803d00a6017c23387e9114a22ac457910f00ca00d417a82f70c8a137c3448817018500d609e87e9114e21b4455910f114a22bc23384df0d120c5464b881701860aa412a800d0069013e06a82070552013c12a4065a75e019417b806781460352032d3af09fa137c34480a3062a325c3168489047e035401ac0350552095c8cf8368807b0a3c01e826305fa022443d85c50087086c9f88172807b020c01e81c70086053c0bc8037220e49dc995887702aa156c6e1826f0211010e14782fd011221e4454803d00fe1ddc0f3403d84c631cc021828f00fe0bf4044887311e221ec887807d02e6077410384d3091613bc06a8065027e04a4102803d0ab24d0c10485a50db24202032c2fd011221e44548467043a41b42a892bc808731cca8893af09fa018c14782fd011221e4454887b221e134c0b9807f01aa01a43f281f30392010c849896b01ae0c8412482e105d242040bf94690e0a1f7c9d8404380fe0a3c17e808910f222a43f281c908ce4ebc8368083038604fc33492bd27de04cc28a8553040a043c98882bd01b6471419e9445163500260218052800b0014004801a804706440b281610822072489a82d4801300540b98263004a00246d8867b0e1a4492004c2fd229621ec2e293f104350016002801500360094004802301be075c17e851d29c6091401280df05fa316c14481a9015e149487f807317ca377caad85310a6e186c189849718162bac1d3918e80471494131831303520bf40f3813b0a3a2a441168aea801300240238ce3275e018c15c400582e6001400ac0af00a500160028009804a43fa002c0d50106001400488771b86006c16481e7027614744734005860613f4041807d004a0014131801b059204fc154914b035207943cb895d213a0f1c0d5840310e60c84409820505c63a5457b84f313062af42d18208800b009403993a510f241b443d910f06061a249d784fd00c61a543178239045e0784131801b05920aa440481f30e7a001410281ef286a1734190833d06c2117c0324005a74a21e4836887b116a21cc0c88039060613cc01193b30a2e146c3e78005287a438400a876c800b22d4887867f00ce219c211891b0be2001203dc30315dd01de9f887d708ce01d449882a1234e26248d540758e1a4fc423393ca80e31c5c1bd40698e2e2632033c3610da20da2032c0670b6613642b590cb00ca1b02033c4c9188616fc3ff85310a6e432c2408065a8fe477202ec0170435003e007802080ab067c29e401f88ce1f5c00f404d85fe459a025c4670fae10da017c7ed0906019c58e400f80c20192001d06f0af100060008173002e086c007806b009600bc0018055009a42740db805d00d20d3417f807300361f5c06a813f0552065434780d30c3a0cb43f681f315ea2b84234953f06f22c72034c00303e200ba02ec0750d19)))) (q (q (ReplayFast.packedGroup 6 0x22a40149417027d00362bb80930016007c09f855b00fe06840038515043600340ef805502e5007e005800903ce02649a58c97001b01fc0d0857700160bdc233834d000e145410d801f005e010c0f681a502e5002e00481e705ee001c28a807f0132014c01c819d011621ec43c88e320da002c00d9193040a003409f94ed07f6012c049821a801b006c17b8039000e1454107400b85ee014c0ce8039011621e4454887b221e119c1a68099001604fc9f78205001a087409e805f26220c84840861527ee0046aca821a801b014c0ce8e32801738cc8b7400980fe001c28a81390012017c1cf8199007603bc448887901320bdc045806480130e7c0cc803b05ee0aa409b800b01de094c448800d10de01ba003c07f000e006402f8053005600240f38033026e01ec1318035009a0354154839f0016094c006801100de3b4ca6e400b826e22cc45a889110e253740058254809b0064029800700be04dc102826308ce0d7409f804503ba02641888d5f0146413c034801a806b098c0ee809905fe0bdc033821a801300ac03f807b009a098c0118205006a04fc0e6800700be0064004805305fe119c9dd801b037a488c028836905520c4406a4051830e07342b088c3118a225c454816123ae505a026c01900a6086c18a9223012500d600c8053036200d4a84821a806b0064029834702664d3c00d826309aa0812015c01900a6026403880890032014c03d82630056013404c85010ade098c17f862d043500ae03d81e700fe0664003805f026e00ac00c805304c6016c0268a6d036a0142015c0990032014c038801900a600ac048803480570264280801900a607e42b7809123aa0254015405b80b6022600c805301324d2c026407b813202c403cc01900a501c6058826280b7001c0a8405180fe001c02f81e7026e006c0a8809f1521013601a807f027e061c1a6801900a6001c02f846700aa014410d806926aa0bfc00d84dd037a158c0f38137009a03540a88311152a2a3ca7f8746809b119c154836d06d2443c449403580fe04fc0c3801900a600d4026805580ba0bfc00b807f08ce0d3404c8785068a357c00d802f1686035400f81ec809b01fc2338187069a0064029800700be013402a80d505520bdc1b488c3111a0db40f3950900d21d1c00d84dd28210156022922d062201a4686801a809b0134916831104360bfc579404d80fe119c58c834d00be03546a182a915b900d61a680990a0207740f08705006a05ccaca87130436045c0f64035803a07cc382916301310076391871700ba05ca00cc00701060064065801904c6001c02f8031003a21ec02a401d8032098c0268173003a1c5c01a910f12e9007600c8263000e017c01881f300aa007443d405585fa022c8de8079027d007649e910f0b8a006413182fd009a05cc01a801d040a001c02f809900aa04fc0c8805b0c2a2b4410d87f32b2a414c33d807b117e46c41b286df0ef213bc108405b809a021a02ac01d040a17340268079010e01340b9801d040a006413180990c2a06bc10d85970f9a01ea026c035003a081400c8263000e017c04c804d03e6200449b805d06021c1439b907903d9013600c8263000e017c02e90af10f6443c01a8723009900d600c80070106007410280990642556c87f40238d2a018200ec59f0032098c041800700be026402a821b215e018443d88730b8a12bc10384fd00c6016c00e81730cf64c8c24f902f0046004c09f40238032098c04c9427006a01fa009d0450ac250f40098022803b001c04c808300320154131805f043612bc103805b00c613f4180859f068a42244a38797025a032c0e4821f044604fc29d90c903ce530400e8047063e237202dc063010e138431d87b480ab005c038813f010e0064131805500fe0bf4003805f006201e4045887b221e06bc02d4079813206a40d1801b1276079a038c0170ac2021c00c805500fe0644131800700be00c48de887b10e621dc88790451b86016c0dc81e7019e436c1fd849701aa04ec11d405b8032098c02a807f002e05cc003805f0132541403c81f300e2035202ac019006a098a00cc0830132006401e807f29e60124103821b012e05d400d40518132025c30a801a807b02dc04c401982e60174003805f007a452c43b886d10f622d401892f500aa006406a81ed00a20ab49a340558132001c02f80b7027a01fa01ec05d060e016a01ac083041a001c8b54025a316086a003c025000d0006000808c804b027404c8053016a00940ce807e800f026400393f70392027400b8053016a098c10d8301004a02ec03f4027819a057a003c001007a02740298027030202e415382fd0bee009c05c809d013202d401280bd000e00d413c817b03663b9404c80b500a900d6013803503ce06cc09f40358132027405a8025004e056c0df80b9017a001c0c081dd00a6081426980d52626062a003c181013202d4012821b052201fc0b9805303ce081433d81b309e6022409f88732746001c01a40bd804e060405c809d013202d40128615043601fc029959508ce0b541909311039202e404e809900a602d4012807f004e060414880bb811221e445487e4810b02740294027813a009c02940799fde02a408d4059a60207b201fc2fd05620da419082a11fde36fc9a2821a804f02e404c80b5004a01fc17e8027052e17dc0f34027813a) (q (ReplayFast.packedGroup 5 0x248200ac03d000d00465f28098801b185404c400b8ed61d5c29440058132003400585770009002e00a800b016e098a005c0b300be006c018800b001a18540f981730436007433d830115a5002e0f0800b03de17342e0800d0a02007c0438563015e453c05b85e7063e00940088027238a00a48b6822b03722f2a014c12507d6355a013c011001614040f7800d010e02bc05b85e7004a0c7c2b1914f0b9a46242e080271a8e509c0d780dd047a1f8431c858f00f1009e01380868023002c28081ef001a021c05780b70bce009418f8563229e17348c4801f0b8211e441e88410952355c29b8125046608a41158d47242a004413240278742050411682310b2208aa012c06d0415002e00580250a2a003405981ef016e02bc0438027008e185402f821b04c6014c0f390af0576068c0278876804f17340f78501003e003405b808723121ffc2b1914f21260c8429b80af004a14242e080b319c6009c3b8836b0f22179c02f821b02e6098c0298301236250940f6402799c6140400f800d010e158c8a781ef0a6e018c01285cd0b821d5ca2a905101f603dc94e84791aad00960578078803f07bc2e6800d255a021a006d13900c6002e05990fe8003000405780068003002c00b800080171b34005808300fa001a005c577010d002610680078016021c00480d5001a014c188807f001a014c00480d501321374058826308ce0114003851503c2488c686904f015a079c0c0858b0b0a04fc047805f026e00cc91d85010ee6370c6dd86930486229c040821306d60724880400d8012035403f8083001605cc04c800d04c601248cd821a801b31b4005817300120354003809900fe077405a80570082098c00681e705fa090c269896b005a086c09f80fd2b2a19ec03b84ed10f60a8495a8dbe801b01fc04c80b504c6002406a800b02e6003434a802508ce0ac43898058801b01fc04c80b504c6002406a800b02e6001c28a821b2b2a053443d88770b8a443c6e18037032e026405a82630082015c2338243007e0e14016400b8132002c9fb807f0132002c05a8263001a079c04e805300ba119c0a688791152065c0e48e86801b002c0428099001602d400b808304c6002406a804100ae017403f800d10e64114121834527ee37f44b5802d03920fec0ce8027027d00361808b468017002406a80991abe4bd406540098132002413180b500be01fc0058053060606746ea8879115212bc103908303923d2a005c09900e20026003807f01320bdc00481e70016003400d80ad0a3e148402f82a9013202b402f813d037a1374233834d03ba0784a848db904361dcc1028061095e0da410388c509fa) (ReplayFast.packedGroup 4 0x173c0fb87670eaa159c2948122803b00342e4801c801b003416b401d8fc62154967844f0012000400b84db001a07dc00e87690ace00a4012859905a2010c0df403980d600e2024c2bb000d011683c803280871d74039403d804e078a01dc0170089005600a803280630a04003402380123b12010c00903cd006e00481d8803300240c7401382fa00260188007001200f404383b100be0014010802d0076006c10d8033040a05cc029813f060219ec8578019002621ca00dc1b9005a0024002801f004e006c01180430546127c02485350c0e51fc2a78d910a4201e2024c4db234214ec6db860a804300cc00380210e0a010e0048005025e005c0f081f3010e06e40524021800e086c0028014801f1c1400782750e0a0124010400980120aaa018c2070037012c003400380660814001805280330ec402f8031000a010c89340038436006400d81f3215e1454001404b876253c2011c1670131005600a80228027004c04c4049802a026a023c01500e9003e00a800e808b00540a24043802a0182010c015004101068f88098807f424c04c403d859e026201dc93b013100e600a80ca806f02ac04c40358a060262019c01504c500be1a28098805b02bc04c402b83ca0262014c0a70131009e27e8098804b02a404c401f80c6026200ec8130f86))) (q (ReplayFast.packedGroup 3 0xbf4019400da9c612e4011400b8076021a001c0010126205400580830002001c01880050005002e029802d000d00260438001800e0024aa480050002086c01080310066014c03c804b215e145410388771b8600446c6804903460962004c001043600b40188033000a03540298079002a0aa4025820720f6007c0138321006e363400840018062000401c80210062034c018800d002e002409d873d000a000402984db004e00441cb807903e605cc10288e90fee068c55b823514f900260028001002e07b4004807901d200448d0800b007900360068009000201e40188b5d0022034a006c009002e00343f1801d000e) (q (ReplayFast.packedGroup 2 0x17cc13b400b8002000c0028087007607ca004c0010006001c00280090016021c01d801324ee3f52005c00300020014005825a8013000400380050012005c0078011001a097c00a801b01f212c4140401b807e0c840228280802b000400d800504a2072401590c91df900360038281000e0014050800d0023) (ReplayFast.packedGroup 1 0x1c00480010016024c0018005008e00b4140802f053a000470f8019006a007c01f80410392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40892 : (runProg 6 (evenMask 217) (s40892,get4 s40892 0) p40892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h36 h38 h44 h48 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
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
  have good : Claims4 f s40892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3245,Z7796,(R u1 Z3 1)⟩,⟨Z771,(R Z4488 u48 48),Z771,Z771⟩,⟨(R Z1473 u21 21),(R Z5689 u48 48),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2580,Z6929,Z2580,Z2580⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3384,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z934,Z4924,Z934,Z934⟩,⟨(R Z1655 u94 94),(R (R Z6061 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u37 Z2714 37),(R (R Z7136 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z498,Z3696,Z498,Z498⟩,⟨Z1111,Z5119,Z1111,Z1111⟩,⟨(R u101 Z1999 101),(R (R Z6536 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,(R (R Z7358 u34 34) u98 98),Z2857,Z2857⟩⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,⟨(R u72 Z1243 72),Z5403,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z6756 u104 104),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z2974 121),(R Z7544 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3273,Z7843,(R u65 Z25 65)⟩,⟨Z806,Z4600,Z806,Z806⟩,⟨(R u30 Z1512 30),Z5752,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2630,(R (R Z6996 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R Z324 u8 8),Z3465,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z989,(R Z4995 u48 48),Z989,Z989⟩,⟨(R Z1814 u100 100),(R (R Z6132 u34 34) u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2771,Z7169,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3780,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1148,(R Z5172 u48 48),Z1148,Z1148⟩,⟨Z2162,(R (R Z6558 u34 34) u98 98),Z2162,Z2162⟩,⟨Z2873,Z7387,Z2873,Z2873⟩⟩,⟨⟨(R u30 Z687 30),Z4232,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1325 30),Z5450,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2398,(R Z6821 u104 104),Z2398,Z2398⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7663 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3299,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z859 65),(R Z4659 u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5859,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2656,(R Z7015 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z400 72),Z3545,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1025,Z5061,Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z6226,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2800,(R (R Z7251 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨Z592,Z3829,Z592,Z592⟩,⟨(R u85 Z1188 85),Z5218,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2222,(R Z6606 u104 104),Z2222,Z2222⟩,⟨Z2900,(R Z7453 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R Z720 u94 94),Z4312,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1384 91),Z5504,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,Z6854,Z2431,Z2431⟩,⟨(R u121 Z3138 121),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z913,Z4720,Z913,Z913⟩,⟨(R u30 Z1608 30),Z5994,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2680,(R Z7074 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z459,Z3602,Z459,Z459⟩,⟨(R u85 Z1069 85),Z5086,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6364 u34 34) u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2829,(R Z7271 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z640,Z3890,Z640,Z640⟩,⟨(R Z1222 u8 8),Z5316,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2291 37),(R Z6624 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2937 121),Z7507,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z749,Z4404,Z749,Z749⟩,⟨(R u27 Z1402 27),Z5599,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2519 121),Z6899,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3196,(R (R Z7768 u34 34) u98 98),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3257,(R Z7806 u104 104),(R u1 Z8 1)⟩,⟨Z775,Z4520,Z775,Z775⟩,⟨(R Z1496 u94 94),(R Z5725 u48 48),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2590 u98 98),(R Z6938 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3390,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z945 27),Z4937,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z6066,Z1659,Z1659⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7141,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,⟨(R u30 Z1115 30),Z5123,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2093 121),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2861,(R Z7362 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z675,Z4144,Z675,Z675⟩,⟨(R u72 Z1247 72),Z5409,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2367,(R Z6771 u104 104),Z2367,Z2367⟩,⟨(R u121 Z2978 121),(R (R Z7643 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3282,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z812 72),Z4616,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u30 Z1516 30),(R Z5819 u48 48),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2642,(R (R Z7000 u34 34) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u72 Z336 72),Z3472,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1001,(R Z5005 u48 48),Z1001,Z1001⟩,⟨(R u36 Z1824 36),(R Z6140 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2778 u38 38),Z7182,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3789,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1169 u21 21),(R Z5177 u48 48),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6564 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2877,(R (R Z7401 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u30 Z691 30),Z4264,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1353,Z5461,Z1353,Z1353⟩,⟨(R Z2406 u48 48),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3096,Z7680,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3304,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4672 u48 48),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),Z5871,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2660,Z7029,Z2660,Z2660⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3551,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1029,Z5070,Z1029,Z1029⟩,⟨(R u101 Z1891 101),Z6258,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,(R (R Z7255 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z603,Z3854,Z603,Z603⟩,⟨Z1194,Z5245,Z1194,Z1194⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6610 u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R Z2910 u104 104),Z7459,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨(R u91 Z1389 91),Z5508,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2464,(R Z6859 u104 104),Z2464,Z2464⟩,⟨(R u121 Z3150 121),(R (R Z7756 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z139,Z3351,Z139,Z139⟩,⟨Z921,Z4904,Z921,Z921⟩,⟨(R u30 Z1621 30),Z6006,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2688,Z7109,Z2688,Z2688⟩⟩,⟨⟨Z478,Z3614,Z478,Z478⟩,⟨(R u85 Z1079 85),Z5091,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1961 37),Z6394,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,(R Z7299 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z645,Z4068,Z645,Z645⟩,⟨(R Z1227 u8 8),Z5341,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2311 101),Z6666,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2941 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z754,Z4424,Z754,Z754⟩,⟨(R u91 Z1422 91),Z5606,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,(R (R Z6907 u34 34) u98 98),Z2541,Z2541⟩,⟨(R Z3206 u94 94),(R Z7774 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3262,(R Z7810 u104 104),(R u1 Z15 1)⟩,⟨Z780,Z4536,Z780,Z780⟩,⟨(R u30 Z1504 30),(R Z5736 u48 48),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2594,Z6956,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z287 72),Z3417,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z970 91),Z4957,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6078,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7146 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z509,Z3752,Z509,Z509⟩,⟨(R u85 Z1127 85),Z5134,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2106 121),(R (R Z6549 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2865,Z7368,Z2865,Z2865⟩⟩,⟨⟨(R u30 Z679 30),(R Z4164 u48 48),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5424 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,Z6784,Z2374,Z2374⟩,⟨(R u121 Z2982 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z816,Z4632,Z816,Z816⟩,⟨(R u30 Z1520 30),(R Z5848 u48 48),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2648,Z7006,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z382 72),Z3491,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1011,(R Z5038 u48 48),Z1011,Z1011⟩,⟨(R u36 Z1828 36),(R (R Z6194 u34 34) u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2791,(R (R Z7205 u34 34) u98 98),Z2791,Z2791⟩⟩,⟨⟨Z560,Z3814,Z560,Z560⟩,⟨(R u85 Z1176 85),Z5187,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2207,(R Z6570 u104 104),Z2207,Z2207⟩,⟨Z2886,(R (R Z7444 u34 34) u98 98),Z2886,Z2886⟩⟩,⟨⟨Z702,Z4284,Z702,Z702⟩,⟨(R Z1358 u94 94),(R Z5481 u48 48),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2415,(R (R Z6845 u34 34) u98 98),Z2415,Z2415⟩,⟨(R Z3102 u108 108),(R (R Z7737 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3309,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z898,Z4688,Z898,Z898⟩,⟨(R u91 Z1590 91),Z5962,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u36 Z2664 36),(R Z7045 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z417 1),Z3574,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1033,Z5075,Z1033,Z1033⟩,⟨(R u101 Z1896 101),Z6282,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2810,Z7262,Z2810,Z2810⟩⟩,⟨⟨(R Z613 u108 108),Z3866,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1203,(R Z5293 u48 48),Z1203,Z1203⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6616 u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2929 57),(R Z7465 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z731,Z4356,Z731,Z731⟩,⟨(R u91 Z1393 91),(R Z5567 u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6874,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3172,(R (R Z7760 u34 34) u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3357,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z926,Z4910,Z926,Z926⟩,⟨Z1641,Z6018,Z1641,Z1641⟩,⟨(R Z2696 u100 100),Z7116,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5096,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R (R Z6456 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,(R (R Z7333 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z654,Z4092,Z654,Z654⟩,⟨Z1234,Z5361,Z1234,Z1234⟩,⟨(R u101 Z2320 101),(R (R Z6721 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2945 121),(R (R Z7529 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z760,Z4448,Z760,Z760⟩,⟨(R u91 Z1426 91),Z5641,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2562 u34 34),Z6913,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R Z3210 u94 94),Z7785,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,(R Z7815 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z801 u8 8) u48 48),Z4548,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u30 Z1508 30),Z5748,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2621,Z6979,Z2621,Z2621⟩⟩,⟨⟨Z300,Z3445,Z300,Z300⟩,⟨(R u91 Z979 91),(R Z4984 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,Z6102,Z1791,Z1791⟩,⟨Z2758,(R Z7150 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1134,Z5144,Z1134,Z1134⟩,⟨Z2124,(R (R Z6554 u34 34) u98 98),Z2124,Z2124⟩,⟨Z2869,(R Z7373 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u30 Z683 30),Z4184,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5436 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2379,(R Z6798 u104 104),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7657,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3295,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z821 72),Z4648,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u30 Z1525 30),Z5853,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2652,(R Z7011 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z390 72),Z3512,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1018,Z5043,Z1018,Z1018⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6210,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2795,Z7234,Z2795,Z2795⟩⟩,⟨⟨(R u44 Z578 44),Z3820,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1183,Z5193,Z1183,Z1183⟩,⟨(R Z2217 u108 108),Z6596,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2892,(R (R Z7449 u34 34) u98 98),Z2892,Z2892⟩⟩,⟨⟨Z710,Z4299,Z710,Z710⟩,⟨(R u91 Z1380 91),(R Z5492 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2424,Z6850,Z2424,Z2424⟩,⟨(R u57 Z3117 57),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3313,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,Z4704,Z908,Z908⟩,⟨(R u91 Z1597 91),(R (R Z5989 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,Z7064,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z441 65),Z3579,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1037,(R Z5081 u48 48),Z1037,Z1037⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6318 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2821,(R Z7267 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z617 u108 108),Z3881,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1212,Z5308,Z1212,Z1212⟩,⟨(R u37 Z2278 37),(R Z6620 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2933 121),Z7479,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z739,Z4372,Z739,Z739⟩,⟨(R u27 Z1398 27),(R Z5591 u48 48),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6892,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3186,(R (R Z7764 u34 34) u98 98),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3376,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z930,Z4917,Z930,Z930⟩,⟨Z1651,Z6035,Z1651,Z1651⟩,⟨Z2700,(R (R Z7132 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z491,Z3689,Z491,Z491⟩,⟨Z1107,Z5104,Z1107,Z1107⟩,⟨(R u101 Z1995 101),Z6478,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,(R (R Z7353 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R Z666 u69 69),Z4104,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1238,(R Z5398 u48 48),Z1238,Z1238⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6740 u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u57 Z2951 57),Z7536,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,Z4464,Z765,Z765⟩,⟨(R u91 Z1430 91),(R Z5656 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2568,Z6923,Z2568,Z2568⟩,⟨Z3233,Z7789,Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,(R Z7803 u104 104),(R u1 Z5 1)⟩,⟨Z772,Z4504,Z772,Z772⟩,⟨(R u85 Z1487 85),(R Z5690 u48 48),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2582,Z6931,Z2582,Z2582⟩⟩,⟨⟨Z247,Z3385,Z247,Z247⟩,⟨Z935,Z4925,Z935,Z935⟩,⟨(R Z1656 u94 94),(R (R Z6062 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 Z2729 101),(R Z7137 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z499,Z3742,Z499,Z499⟩,⟨(R u30 Z1112 30),(R Z5120 u48 48),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z2000 101),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,(R (R Z7359 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z672,Z4131,Z672,Z672⟩,⟨(R u72 Z1244 72),Z5404,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2361,Z6765,Z2361,Z2361⟩,⟨(R u121 Z2975 121),(R Z7545 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3275,Z7845,(R u65 Z26 65)⟩,⟨(R u72 Z808 72),Z4604,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u30 Z1513 30),(R Z5789 u48 48),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2632,(R (R Z6997 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z332 72),Z3469,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z990,Z4996,Z990,Z990⟩,⟨(R Z1815 u100 100),Z6134,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),(R (R Z7178 u34 34) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),Z3783,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1155,(R Z5173 u48 48),Z1155,Z1155⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6559 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2874,Z7388,Z2874,Z2874⟩⟩,⟨⟨(R u30 Z688 30),Z4239,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1331,Z5452,Z1331,Z1331⟩,⟨Z2401,Z6824,Z2401,Z2401⟩,⟨(R u44 Z3069 44),(R Z7664 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3300,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4660 u48 48),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1565 27),Z5863,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u36 Z2657 36),Z7026,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3546,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1026,Z5064,Z1026,Z1026⟩,⟨(R (R u37 Z1888 37) u38 38),Z6238,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2801,(R (R Z7252 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨Z593,Z3830,Z593,Z593⟩,⟨(R u85 Z1189 85),(R Z5240 u48 48),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6607 u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2903,Z7455,Z2903,Z2903⟩⟩,⟨⟨(R Z721 u94 94),Z4316,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1385 91),Z5505,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,Z6855,Z2432,Z2432⟩,⟨(R u121 Z3142 121),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z914,Z4724,Z914,Z914⟩,⟨(R u30 Z1617 30),(R Z5998 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2682,(R (R Z7085 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z471,Z3603,Z471,Z471⟩,⟨(R u85 Z1070 85),Z5088,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1958,Z6366,Z1958,Z1958⟩,⟨Z2830,Z7287,Z2830,Z2830⟩⟩,⟨⟨Z642,Z3891,Z642,Z642⟩,⟨Z1223,(R Z5320 u48 48),Z1223,Z1223⟩,⟨(R u101 Z2304 101),(R Z6625 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2938 121),Z7509,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z751,Z4408,Z751,Z751⟩,⟨(R u27 Z1403 27),(R Z5601 u48 48),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2523 121),Z6901,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3198,(R Z7770 u104 104),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3258,(R Z7807 u104 104),(R u1 Z9 1)⟩,⟨Z776,Z4524,Z776,Z776⟩,⟨(R u30 Z1501 30),Z5730,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2591 u98 98),(R (R Z6949 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z272 u38 38),Z3412,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z954 27),(R Z4945 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6068,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2738 101),Z7142,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z506,Z3747,Z506,Z506⟩,⟨(R u85 Z1122 85),Z5125,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2096 121),(R (R Z6545 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2862,Z7365,Z2862,Z2862⟩⟩,⟨⟨Z676,Z4148,Z676,Z676⟩,⟨Z1249,Z5412,Z1249,Z1249⟩,⟨Z2368,Z6774,Z2368,Z2368⟩,⟨(R u121 Z2979 121),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3285 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z813,Z4620,Z813,Z813⟩,⟨(R u30 Z1517 30),(R Z5820 u48 48),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2644,(R Z7001 u104 104),Z2644,Z2644⟩⟩,⟨⟨(R Z352 u69 69),Z3473,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1002,(R Z5022 u48 48),Z1002,Z1002⟩,⟨(R u36 Z1825 36),Z6154,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2779 u38 38),(R (R Z7192 u34 34) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3792,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1170 u21 21),Z5179,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6565 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2878,(R Z7403 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z698,Z4268,Z698,Z698⟩,⟨(R Z1354 u94 94),Z5462,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2407 u48 48),(R (R Z6842 u34 34) u98 98),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R Z3099 u108 108),(R (R (R Z7733 u34 34) u98 98) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3305,Z88,Z88⟩,⟨Z883,Z4676,Z883,Z883⟩,⟨(R u91 Z1584 91),Z5872,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2661 36),Z7033,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3566,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1030,Z5071,Z1030,Z1030⟩,⟨(R u101 Z1892 101),Z6260,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2805,(R (R Z7256 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨Z605,Z3858,Z605,Z605⟩,⟨Z1199,Z5254,Z1199,Z1199⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6611 u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z2911 u104 104),Z7460,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z726,Z4352,Z726,Z726⟩,⟨(R u91 Z1390 91),Z5516,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,(R Z6860 u104 104),Z2465,Z2465⟩,⟨Z3155,(R (R Z7757 u34 34) u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z922,Z4905,Z922,Z922⟩,⟨(R u30 Z1622 30),Z6010,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2691,(R Z7110 u104 104),Z2691,Z2691⟩⟩,⟨⟨Z480,Z3620,Z480,Z480⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5093,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R (R Z6453 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2836,(R (R Z7310 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z647,Z4076,Z647,Z647⟩,⟨(R u72 Z1230 72),(R Z5345 u48 48),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z2313 101),Z6674,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z757,Z4428,Z757,Z757⟩,⟨(R u91 Z1423 91),(R Z5634 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2548,Z6908,Z2548,Z2548⟩,⟨(R Z3207 u94 94),Z7782,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R Z7811 u104 104),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4539,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1505 30),(R Z5737 u48 48),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2600,(R (R Z6972 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u72 Z288 72),Z3418,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u91 Z971 91),(R Z4959 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7147 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z510,Z3754,Z510,Z510⟩,⟨(R u85 Z1128 85),Z5139,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2109 121),(R (R Z6550 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2866,Z7369,Z2866,Z2866⟩⟩,⟨⟨Z680,Z4175,Z680,Z680⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5431,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2376,(R Z6785 u104 104),Z2376,Z2376⟩,⟨Z2998,(R (R Z7649 u34 34) u98 98),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3292,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z817 72),Z4636,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u30 Z1521 30),(R Z5849 u48 48),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2649,Z7007,Z2649,Z2649⟩⟩,⟨⟨(R u72 Z384 72),Z3493,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1013,(R Z5039 u48 48),Z1013,Z1013⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z6196 u34 34) u98 98),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2792,(R Z7207 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨(R u85 Z1177 85),Z5188,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2209,(R Z6572 u104 104),Z2209,Z2209⟩,⟨Z2887,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z704,(R Z4288 u48 48),Z704,Z704⟩,⟨(R u27 Z1377 27),Z5484,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R (R Z6846 u34 34) u98 98),Z2418,Z2418⟩,⟨(R Z3103 u108 108),(R (R Z7738 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3310,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z904,Z4692,Z904,Z904⟩,⟨(R u91 Z1591 91),Z5966,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2665,(R (R Z7058 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z424 1),Z3575,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1034,Z5076,Z1034,Z1034⟩,⟨(R u101 Z1898 101),(R (R Z6309 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2811,Z7263,Z2811,Z2811⟩⟩,⟨⟨(R Z614 u108 108),Z3868,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1206,(R Z5294 u48 48),Z1206,Z1206⟩,⟨(R u44 Z2239 44),(R Z6617 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2930 121),(R Z7466 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z733,Z4360,Z733,Z733⟩,⟨Z1394,(R Z5568 u48 48),Z1394,Z1394⟩,⟨(R (R Z2483 u104 104) u108 108),Z6887,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u30 Z3173 30),(R (R Z7761 u34 34) u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3372,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z927,Z4912,Z927,Z927⟩,⟨Z1642,Z6022,Z1642,Z1642⟩,⟨(R Z2697 u100 100),(R (R Z7128 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z485,Z3663,Z485,Z485⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5098,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6458,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R Z7335 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z656,(R Z4095 u48 48),Z656,Z656⟩,⟨(R u72 Z1235 72),(R Z5366 u48 48),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z2322 101),Z6722,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2947 57),(R (R Z7530 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4452,Z761,Z761⟩,⟨(R u91 Z1427 91),Z5644,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2564 u34 34),Z6914,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3211,Z7786,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,(R Z7816 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z802 u8 8) u48 48),Z4552,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u30 Z1509 30),Z5749,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2623,(R (R Z6992 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R Z321 u8 8),Z3446,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z980 91),Z4985,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z6122,Z1811,Z1811⟩,⟨Z2764,(R Z7151 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u27 Z524 27),Z3775,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1137,Z5145,Z1137,Z1137⟩,⟨(R u44 Z2129 44),(R (R Z6555 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2870,(R Z7374 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z684,Z4188,Z684,Z684⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5439,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,Z6801,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7658,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3296,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u72 Z823 72),(R Z4652 u48 48),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u30 Z1526 30),Z5854,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u36 Z2653 36),(R Z7012 u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u72 Z391 72),Z3515,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1019,Z5053,Z1019,Z1019⟩,⟨(R u37 Z1879 37),Z6214,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2796,Z7235,Z2796,Z2796⟩⟩,⟨⟨(R u44 Z580 44),Z3823,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1184,Z5209,Z1184,Z1184⟩,⟨(R Z2219 u108 108),Z6598,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2894,(R (R Z7450 u34 34) u98 98),Z2894,Z2894⟩⟩,⟨⟨Z712,Z4300,Z712,Z712⟩,⟨(R u91 Z1381 91),(R Z5493 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,Z6851,Z2427,Z2427⟩,⟨(R u121 Z3132 121),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z909,Z4708,Z909,Z909⟩,⟨(R u91 Z1598 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z7065,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z443 65),Z3593,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1038,Z5083,Z1038,Z1038⟩,⟨(R u101 Z1939 101),(R Z6320 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2824,(R Z7268 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1214,Z5309,Z1214,Z1214⟩,⟨(R u37 Z2285 37),(R Z6621 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2934 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z742,Z4380,Z742,Z742⟩,⟨(R u27 Z1399 27),Z5592,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2488,(R Z6893 u104 104),Z2488,Z2488⟩,⟨Z3187,(R (R Z7765 u34 34) u98 98),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3378,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z931,Z4919,Z931,Z931⟩,⟨Z1652,Z6038,Z1652,Z1652⟩,⟨(R u37 Z2703 37),(R (R Z7133 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z492,Z3690,Z492,Z492⟩,⟨Z1108,Z5115,Z1108,Z1108⟩,⟨(R u101 Z1996 101),(R (R Z6533 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z668 u69 69),Z4108,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u72 Z1239 72),(R Z5399 u48 48),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6746,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u57 Z2954 57),(R Z7540 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z766,Z4468,Z766,Z766⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨Z2571,(R Z6924 u104 104),Z2571,Z2571⟩,⟨Z3234,Z7791,Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,(R Z7804 u104 104),(R u1 Z6 1)⟩,⟨Z773,Z4508,Z773,Z773⟩,⟨Z1489,Z5694,Z1489,Z1489⟩,⟨Z2585,(R (R Z6936 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3386,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z936,Z4931,Z936,Z936⟩,⟨Z1657,(R (R Z6063 u34 34) u98 98),Z1657,Z1657⟩,⟨(R u101 Z2732 101),Z7139,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z500,Z3743,Z500,Z500⟩,⟨(R u30 Z1113 30),Z5121,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2009 u104 104),(R (R (R Z6538 u34 34) u98 98) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2859,(R (R Z7360 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z673,Z4136,Z673,Z673⟩,⟨Z1245,Z5405,Z1245,Z1245⟩,⟨Z2362,(R (R Z6769 u34 34) u98 98),Z2362,Z2362⟩,⟨(R u121 Z2976 121),Z7557,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3277,Z7849,(R u65 Z27 65)⟩,⟨Z810,Z4608,Z810,Z810⟩,⟨(R u30 Z1514 30),(R Z5798 u48 48),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2639,(R (R Z6998 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z334 72),Z3470,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z995,Z5000,Z995,Z995⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z7179,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3784,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1158,(R Z5174 u48 48),Z1158,Z1158⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6560 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2875,Z7392,Z2875,Z2875⟩⟩,⟨⟨Z689,Z4244,Z689,Z689⟩,⟨Z1347,(R Z5457 u48 48),Z1347,Z1347⟩,⟨(R Z2403 u48 48),Z6825,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3074,Z7678,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3302,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z866 65),(R Z4664 u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5869,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2658,Z7027,Z2658,Z2658⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3548,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1027,(R Z5066 u48 48),Z1027,Z1027⟩,⟨(R u101 Z1889 101),Z6248,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2802,(R (R Z7253 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨Z596,Z3833,Z596,Z596⟩,⟨(R u85 Z1190 85),Z5241,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2226 44),(R Z6608 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2908 u104 104),Z7456,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z722 u94 94),Z4328,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1387 91),Z5506,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2433,(R Z6857 u104 104),Z2433,Z2433⟩,⟨(R u121 Z3143 121),(R (R Z7754 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z918,Z4728,Z918,Z918⟩,⟨(R u30 Z1618 30),(R Z5999 u104 104),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2684,(R Z7087 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z472,Z3604,Z472,Z472⟩,⟨(R u85 Z1073 85),Z5089,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1959 37),(R Z6370 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2831,(R (R Z7297 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z643,Z4052,Z643,Z643⟩,⟨(R Z1224 u8 8),(R Z5333 u48 48),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2307 101),(R Z6626 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2939 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z752,Z4412,Z752,Z752⟩,⟨(R u27 Z1404 27),Z5602,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),Z6903,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3201,(R Z7771 u104 104),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3259,(R Z7808 u104 104),(R u1 Z10 1)⟩,⟨Z777,(R Z4528 u48 48),Z777,Z777⟩,⟨(R u30 Z1502 30),(R Z5734 u48 48),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2592 u98 98),Z6950,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u72 Z284 72),Z3413,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z964 91),Z4953,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6070 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),Z7143,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z507,Z3749,Z507,Z507⟩,⟨(R u85 Z1124 85),Z5127,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2100 121),(R (R Z6546 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2863,Z7366,Z2863,Z2863⟩⟩,⟨⟨(R u30 Z677 30),Z4156,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1254,Z5413,Z1254,Z1254⟩,⟨Z2371,Z6775,Z2371,Z2371⟩,⟨(R u121 Z2980 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3288 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u72 Z814 72),(R Z4624 u48 48),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u30 Z1518 30),(R Z5839 u48 48),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2646,Z7003,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z380 72),Z3475,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1005,(R Z5029 u48 48),Z1005,Z1005⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6158,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2781,Z7193,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z557 91),Z3810,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1174 u21 21),Z5183,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2170,(R (R Z6566 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2879,(R (R Z7424 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨Z699,Z4272,Z699,Z699⟩,⟨(R Z1355 u94 94),Z5463,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2409,(R (R Z6843 u34 34) u98 98),Z2409,Z2409⟩,⟨Z3100,(R (R Z7735 u34 34) u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3307,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,Z4680,Z894,Z894⟩,⟨(R u91 Z1585 91),Z5954,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2662,(R (R Z7043 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z406,Z3570,Z406,Z406⟩,⟨Z1031,Z5073,Z1031,Z1031⟩,⟨(R u101 Z1894 101),(R Z6262 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,(R Z7257 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z608,Z3861,Z608,Z608⟩,⟨Z1201,(R Z5261 u48 48),Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R Z6612 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2914 57),(R Z7462 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z728,Z4353,Z728,Z728⟩,⟨(R u91 Z1391 91),(R Z5535 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2471,(R Z6861 u104 104),Z2471,Z2471⟩,⟨Z3158,(R (R Z7758 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3353,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z924,Z4906,Z924,Z924⟩,⟨Z1626,Z6014,Z1626,Z1626⟩,⟨(R Z2694 u100 100),Z7114,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z481,Z3642,Z481,Z481⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5094,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R Z6454 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,Z7311,Z2837,Z2837⟩⟩,⟨⟨Z650,Z4080,Z650,Z650⟩,⟨Z1232,Z5350,Z1232,Z1232⟩,⟨(R u101 Z2316 101),Z6678,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2943 121),(R (R Z7527 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4440,Z758,Z758⟩,⟨(R u91 Z1424 91),(R Z5636 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2554,(R Z6909 u104 104),Z2554,Z2554⟩,⟨(R Z3208 u94 94),Z7783,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3264,(R Z7812 u104 104),(R u1 Z17 1)⟩,⟨(R (R Z799 u8 8) u48 48),Z4540,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u30 Z1506 30),Z5745,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2616,(R Z6974 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u72 Z289 72),Z3441,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z973 91),Z4962,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1773 36),Z6086,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2753,(R Z7148 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z511,Z3756,Z511,Z511⟩,⟨(R u85 Z1131 85),Z5140,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2117,(R (R Z6552 u34 34) u98 98),Z2117,Z2117⟩,⟨Z2867,(R Z7371 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u30 Z681 30),Z4176,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5432,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2377,Z6789,Z2377,Z2377⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7650 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3293,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z818 72),Z4640,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u30 Z1522 30),(R Z5850 u48 48),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u36 Z2650 36),Z7008,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u72 Z385 72),Z3495,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1014,(R Z5040 u48 48),Z1014,Z1014⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6198,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2793,(R (R Z7228 u34 34) u98 98),Z2793,Z2793⟩⟩,⟨⟨Z570,Z3817,Z570,Z570⟩,⟨(R u85 Z1178 85),Z5189,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2211,Z6582,Z2211,Z2211⟩,⟨Z2889,(R (R Z7447 u34 34) u98 98),Z2889,Z2889⟩⟩,⟨⟨Z706,Z4292,Z706,Z706⟩,⟨(R u91 Z1378 91),(R Z5490 u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2420,(R (R Z6847 u34 34) u98 98),Z2420,Z2420⟩,⟨(R u57 Z3106 57),(R (R Z7739 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3311,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z905,Z4696,Z905,Z905⟩,⟨(R u91 Z1592 91),Z5974,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u36 Z2666 36),Z7059,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3577,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1035,Z5077,Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R (R Z6310 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2813,Z7264,Z2813,Z2813⟩⟩,⟨⟨(R Z615 u108 108),Z3875,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1208,(R Z5297 u48 48),Z1208,Z1208⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6618 u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2931 121),(R Z7467 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z734,Z4364,Z734,Z734⟩,⟨(R u27 Z1395 27),Z5583,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2485 u104 104),Z6889,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u30 Z3174 30),(R (R Z7762 u34 34) u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨Z175,Z3373,Z175,Z175⟩,⟨Z928,(R Z4914 u48 48),Z928,Z928⟩,⟨Z1649,Z6030,Z1649,Z1649⟩,⟨(R Z2698 u100 100),(R (R (R Z7129 u34 34) u98 98) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z488,Z3666,Z488,Z488⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨(R u37 Z1973 37),(R Z6462 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2842,Z7339,Z2842,Z2842⟩⟩,⟨⟨Z660,(R Z4096 u48 48),Z660,Z660⟩,⟨Z1236,Z5371,Z1236,Z1236⟩,⟨Z2325,(R Z6723 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2948 57),(R Z7531 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z763,Z4456,Z763,Z763⟩,⟨(R u91 Z1428 91),Z5647,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2565 u34 34),Z6920,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3213,Z7787,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3269,(R Z7817 u104 104),(R u65 Z22 65)⟩,⟨(R (R Z803 u8 8) u48 48),Z4592,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u30 Z1510 30),Z5750,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2626,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z322 u8 8),Z3449,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z982 91),Z4986,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u100 100),Z6124,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2766,Z7165,Z2766,Z2766⟩⟩,⟨⟨(R u27 Z531 27),Z3776,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨(R u44 Z2130 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2871,(R Z7375 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u30 Z685 30),Z4212,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨Z2381,Z6802,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7661 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3297,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z826,(R Z4656 u48 48),Z826,Z826⟩,⟨(R u27 Z1558 27),Z5857,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2654,(R Z7013 u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u72 Z393 72),Z3536,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1021,Z5058,Z1021,Z1021⟩,⟨(R u37 Z1880 37),Z6218,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,(R (R Z7248 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u44 Z583 44),Z3824,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 Z1186 85),Z5211,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2220 u108 108),Z6600,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2896,(R (R Z7451 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨Z715,Z4304,Z715,Z715⟩,⟨(R u91 Z1382 91),Z5495,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2429,Z6852,Z2429,Z2429⟩,⟨(R u121 Z3136 121),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3315,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z910,Z4712,Z910,Z910⟩,⟨Z1603,(R (R Z5991 u34 34) u98 98),Z1603,Z1603⟩,⟨Z2677,(R (R Z7072 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z450 65),Z3598,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1040,Z5084,Z1040,Z1040⟩,⟨(R u101 Z1940 101),(R (R Z6361 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2827,(R Z7269 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z621,Z3884,Z621,Z621⟩,⟨Z1216,Z5314,Z1216,Z1216⟩,⟨(R u37 Z2287 37),(R Z6622 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2935 121),Z7503,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z744,Z4388,Z744,Z744⟩,⟨(R u27 Z1400 27),Z5594,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),Z6897,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3192,(R (R Z7766 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3380,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z932,Z4920,Z932,Z932⟩,⟨(R Z1653 u94 94),Z6040,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2708 37),(R (R Z7134 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z495,Z3692,Z495,Z495⟩,⟨(R u30 Z1109 30),Z5116,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1997 101),(R (R Z6534 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2855,(R (R Z7356 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R Z669 u69 69),Z4112,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u72 Z1241 72),(R Z5400 u48 48),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6754 u34 34) u98 98),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u57 Z2955 57),(R Z7541 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨(R u30 Z1450 30),Z5661,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2574,Z6926,Z2574,Z2574⟩,⟨Z3239,Z7794,Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3251,(R Z7805 u104 104),(R u1 Z7 1)⟩,⟨Z774,Z4512,Z774,Z774⟩,⟨(R u85 Z1493 85),(R Z5718 u48 48),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2588 u98 98),Z6937,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3388,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z941 27),Z4935,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1658 u94 94),(R (R Z6064 u34 34) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 Z2734 101),Z7140,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z501,Z3745,Z501,Z501⟩,⟨Z1114,Z5122,Z1114,Z1114⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z6539 u34 34) u98 98) u104 104),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z2860,(R (R Z7361 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u30 Z674 30),Z4140,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u72 Z1246 72),Z5408,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2365,Z6770,Z2365,Z2365⟩,⟨(R u121 Z2977 121),Z7559,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3279,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z811 72),Z4612,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u30 Z1515 30),(R Z5799 u48 48),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2641,(R (R Z6999 u34 34) u98 98),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z335 72),Z3471,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1000,Z5003,Z1000,Z1000⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6138 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2777 u38 38),(R Z7180 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3786,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1168,(R Z5176 u48 48),Z1168,Z1168⟩,⟨(R Z2166 u108 108),(R (R Z6562 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2876,Z7394,Z2876,Z2876⟩⟩,⟨⟨(R u30 Z690 30),Z4256,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1348,Z5460,Z1348,Z1348⟩,⟨(R Z2404 u48 48),(R (R Z6839 u34 34) u98 98),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3089,Z7679,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4668 u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),Z5870,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2659 36),Z7028,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3550,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1028,Z5069,Z1028,Z1028⟩,⟨(R u101 Z1890 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2803,(R (R Z7254 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z602,Z3835,Z602,Z602⟩,⟨Z1193,Z5243,Z1193,Z1193⟩,⟨(R u44 Z2227 44),(R Z6609 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2909 u104 104),Z7458,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4344 u48 48),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1388 91),Z5507,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,(R Z6858 u104 104),Z2434,Z2434⟩,⟨(R u121 Z3144 121),(R (R Z7755 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3341,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4732,Z920,Z920⟩,⟨(R u30 Z1620 30),(R Z6000 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2686,(R (R Z7108 u34 34) u98 98),Z2686,Z2686⟩⟩,⟨⟨Z475,Z3613,Z475,Z475⟩,⟨(R u85 Z1077 85),Z5090,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1960 37),Z6378,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2833,Z7298,Z2833,Z2833⟩⟩,⟨⟨Z644,Z4060,Z644,Z644⟩,⟨(R Z1225 u8 8),Z5340,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2310 101),(R Z6627 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2940 121),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z753,Z4420,Z753,Z753⟩,⟨(R u91 Z1421 91),Z5604,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,Z6905,Z2537,Z2537⟩,⟨Z3205,(R Z7773 u104 104),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3260,(R Z7809 u104 104),(R u1 Z11 1)⟩,⟨Z778,Z4532,Z778,Z778⟩,⟨(R u30 Z1503 30),(R Z5735 u48 48),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2593 u98 98),(R Z6951 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u72 Z285 72),Z3415,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z967 91),Z4955,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6071 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7144,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z508,Z3750,Z508,Z508⟩,⟨(R u85 Z1125 85),(R Z5131 u48 48),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2102 121),(R (R Z6547 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2864,Z7367,Z2864,Z2864⟩⟩,⟨⟨Z678,Z4160,Z678,Z678⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5414,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2372,(R (R Z6783 u34 34) u98 98),Z2372,Z2372⟩,⟨(R u121 Z2981 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z3290 u48 48),Z35,Z35⟩,⟨Z815,Z4628,Z815,Z815⟩,⟨(R u30 Z1519 30),(R Z5847 u48 48),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2647,Z7004,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z381 72),Z3489,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1008,(R Z5037 u48 48),Z1008,Z1008⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6178,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2790,(R Z7194 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z558 91),Z3811,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1175 85),Z5184,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2175 44),(R (R Z6568 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2884,(R Z7426 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z701,Z4280,Z701,Z701⟩,⟨(R Z1356 u94 94),(R Z5474 u48 48),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2414,(R (R Z6844 u34 34) u98 98),Z2414,Z2414⟩,⟨(R Z3101 u108 108),(R (R Z7736 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z896,Z4684,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u36 Z2663 36),Z7044,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u1 Z411 1),Z3572,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1032,Z5074,Z1032,Z1032⟩,⟨(R u101 Z1895 101),Z6278,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2808,Z7261,Z2808,Z2808⟩⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,⟨Z1202,Z5264,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6614 u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2916 57),(R Z7463 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z729,Z4355,Z729,Z729⟩,⟨(R u91 Z1392 91),Z5538,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2477,(R Z6862 u104 104),Z2477,Z2477⟩,⟨(R u30 Z3168 30),(R (R Z7759 u34 34) u98 98),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3355,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z925,Z4908,Z925,Z925⟩,⟨Z1631,Z6016,Z1631,Z1631⟩,⟨Z2695,Z7115,Z2695,Z2695⟩⟩,⟨⟨Z482,Z3645,Z482,Z482⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5095 u48 48),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R (R Z6455 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R Z7312 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z651,Z4088,Z651,Z651⟩,⟨(R u72 Z1233 72),Z5352,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z2317 101),Z6682,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2944 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z759,(R Z4444 u48 48),Z759,Z759⟩,⟨(R u91 Z1425 91),Z5639,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2559,Z6911,Z2559,Z2559⟩,⟨(R Z3209 u94 94),Z7784,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3265,(R Z7814 u104 104),(R u1 Z18 1)⟩,⟨(R Z800 u48 48),Z4544,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨(R u30 Z1507 30),Z5747,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2618,Z6977,Z2618,Z2618⟩⟩,⟨⟨(R Z298 u69 69),Z3443,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z977 91),Z4980,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨Z2755,(R Z7149 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,⟨Z1133,Z5143,Z1133,Z1133⟩,⟨(R u44 Z2118 44),(R (R Z6553 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2868,(R Z7372 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z682,Z4180,Z682,Z682⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5434,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2378,(R (R Z6796 u34 34) u98 98),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7651 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z820 72),Z4644,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u30 Z1524 30),(R Z5851 u48 48),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2651,(R Z7010 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z387 72),Z3508,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1016,(R Z5041 u48 48),Z1016,Z1016⟩,⟨(R u36 Z1837 36),(R Z6202 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2794,(R Z7230 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z576,Z3818,Z576,Z576⟩,⟨Z1182,Z5190,Z1182,Z1182⟩,⟨Z2214,Z6588,Z2214,Z2214⟩,⟨Z2890,(R (R Z7448 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z708,Z4296,Z708,Z708⟩,⟨(R u91 Z1379 91),(R Z5491 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2421,(R Z6848 u104 104),Z2421,Z2421⟩,⟨(R u57 Z3112 57),(R (R Z7740 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,Z4700,Z906,Z906⟩,⟨(R u91 Z1596 91),Z5982,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u36 Z2667 36),(R Z7060 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3578,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1036,Z5080,Z1036,Z1036⟩,⟨(R u101 Z1901 101),(R (R Z6312 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2815,(R Z7266 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z616 u108 108),Z3880,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1210,Z5299,Z1210,Z1210⟩,⟨Z2276,(R Z6619 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2932 121),Z7477,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z738,Z4368,Z738,Z738⟩,⟨(R u27 Z1396 27),Z5587,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6891 u34 34) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u30 Z3178 30),(R (R Z7763 u34 34) u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3375,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z929,Z4915,Z929,Z929⟩,⟨Z1650,Z6034,Z1650,Z1650⟩,⟨(R Z2699 u100 100),(R (R Z7131 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z489,Z3670,Z489,Z489⟩,⟨(R u30 Z1106 30),Z5101,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1974 37),Z6476,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,Z7340,Z2850,Z2850⟩⟩,⟨⟨(R Z665 u69 69),Z4100,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u72 Z1237 72),(R Z5383 u48 48),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2329,(R (R Z6738 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u57 Z2950 57),Z7534,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,Z4460,Z764,Z764⟩,⟨(R u91 Z1429 91),Z5649,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2567 u34 34),(R (R Z6922 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3219,Z7788,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3271,Z7839,(R u65 Z23 65)⟩,⟨(R u72 Z805 72),(R Z4596 u48 48),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u30 Z1511 30),Z5751,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2627,(R (R Z6995 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨(R Z323 u8 8),Z3463,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z985,Z4987,Z985,Z985⟩,⟨(R Z1813 u100 100),(R (R Z6130 u34 34) u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2768,Z7167,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z541 91),Z3778,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1147 u94 94),(R Z5165 u48 48),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2150,(R (R Z6557 u34 34) u98 98),Z2150,Z2150⟩,⟨Z2872,(R Z7376 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z686,(R Z4227 u48 48),Z686,Z686⟩,⟨(R u30 Z1324 30),Z5443,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2382,(R (R Z6819 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7662 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3298,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z830,(R Z4657 u48 48),Z830,Z830⟩,⟨(R u27 Z1560 27),Z5858,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u36 Z2655 36),(R Z7014 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u72 Z396 72),Z3539,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1022,Z5060,Z1022,Z1022⟩,⟨(R u37 Z1881 37),Z6222,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2798,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2798,Z2798⟩⟩,⟨⟨(R u44 Z584 44),Z3825,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u85 Z1187 85),(R Z5215 u48 48),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2221 u108 108),(R Z6605 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2898,(R (R Z7452 u34 34) u98 98),Z2898,Z2898⟩⟩,⟨⟨(R Z718 u94 94),Z4308,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1383 91),Z5503,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2430,Z6853,Z2430,Z2430⟩,⟨(R u121 Z3137 121),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3316,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z911,Z4716,Z911,Z911⟩,⟨Z1606,(R (R Z5992 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2678,Z7073,Z2678,Z2678⟩⟩,⟨⟨Z455,Z3599,Z455,Z455⟩,⟨Z1041,Z5085,Z1041,Z1041⟩,⟨(R u101 Z1941 101),(R (R Z6362 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2828,(R Z7270 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z639,Z3888,Z639,Z639⟩,⟨Z1219,Z5315,Z1219,Z1219⟩,⟨(R u37 Z2290 37),(R Z6623 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2936 121),(R Z7504 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z747,Z4400,Z747,Z747⟩,⟨(R u27 Z1401 27),Z5596,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2516 121),Z6898,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3195,(R (R Z7767 u34 34) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3382,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z933,Z4922,Z933,Z933⟩,⟨(R Z1654 u94 94),Z6056,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 Z2712 37),(R (R Z7135 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z497,Z3694,Z497,Z497⟩,⟨(R u30 Z1110 30),Z5118,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1998 101),(R (R Z6535 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,(R (R Z7357 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨(R Z670 u69 69),Z4116,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1242,(R Z5401 u48 48),Z1242,Z1242⟩,⟨(R Z2354 u38 38),Z6755,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2973 121),(R Z7543 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z770,Z4480,Z770,Z770⟩,⟨(R u30 Z1457 30),(R Z5688 u48 48),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2578,Z6928,Z2578,Z2578⟩,⟨Z3240,Z7795,Z3240,Z3240⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40892 ok40892)
