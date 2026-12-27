import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s26737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 7084333434206809341976) (lf 1433647) (lf 1433647)) (node (lf 6376054867) (lf 10737680398) (lf 6376054867) (lf 6376054867)) (node (lf 2056437) (lf 8191345248612301635616) (lf 2056437) (lf 2056437))) (node (node (lf 97317584773261) (lf 86871888715806) (lf 97317584773261) (lf 97317584773261)) (node (lf 2023609) (lf 1026926279700283456) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 15838576682) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658288700) (lf 8707863122861712195676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618172539877081226) (lf 1135043454868357240) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905906333) (lf 2023466) (lf 139100905906333) (lf 139100905906333)) (node (lf 1603345246266892324) (lf 936830091722391566) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 141304358969537)) (node (node (lf 106113677893785) (lf 1008905282241953844) (lf 106113677893785) (lf 106113677893785)) (node (lf 126458200121478) (lf 936847139119169562) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135039063399416036) (lf 8191291198819703324692) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309867))) (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1071961176731410598) (lf 1134993977985957918) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 712729) (lf 96766955749396) (lf 712729) (lf 712729)) (node (lf 8389566565) (lf 8707854084876131860516) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 783713205909569566) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 8855401024664405458996) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 130854501072956) (lf 1843297) (lf 1843297)) (lf 9445872513900345131196)) (node (node (lf 121508719763613) (lf 86871888756766) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114341567) (lf 14898937907) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 990879885126008846) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9482770504547611443392)) (node (node (lf 55528894308389) (lf 1026926277821235264) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925259) (lf 1071955128611618852) (lf 1925259) (lf 1925259)) (node (lf 140203907735787) (lf 936833390257455130) (lf 140203907735787) (lf 140203907735787)) (lf 3522871))) (node (node (node (lf 1220741) (lf 10470162571) (lf 1220741) (lf 1220741)) (node (lf 132504104607917) (lf 963869286773473332) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255135771) (lf 120956614574106) (lf 8255135771) (lf 8255135771)) (node (lf 974951) (lf 1062963868517138474) (lf 974951) (lf 974951))) (node (node (lf 7822230220957683957892) (lf 810743599766863918) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665770) (lf 9372026971011221946454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010313249) (lf 140752253354076) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943)) (node (node (lf 52229017165839) (lf 1008893187614048286) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288241712) (lf 98415686270988) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136355549855972) (lf 936845484885409806) (lf 136355549855972) (lf 136355549855972)) (lf 3326221)) (node (node (lf 15503515811) (lf 1135039057157390448) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 1071960077420576828) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202545) (lf 8707800036183045177370) (lf 70926084202545) (lf 70926084202545)) (lf 3162443))) (node (node (node (lf 147335430619140) (lf 131951059927107) (lf 147335430619140) (lf 147335430619140)) (node (lf 93089501971846011145191444) (lf 837764099294576670) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1567320846489067610) (lf 11006197796) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17114833147) (lf 8117459208518689669180) (lf 17114833147) (lf 17114833147))) (node (node (lf 101715631349909) (lf 1135012668542779456) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423205656064114740) (lf 2023438) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1153045214564941984) (lf 1071933684510441484) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023611969)) (node (node (lf 1318945) (lf 123156846215264) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 108863664209934) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846282987) (lf 1153052355081388046) (lf 16846282987) (lf 16846282987)) (lf 3326235)) (node (node (lf 103915728511141) (lf 1116978479696379928) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 81373255860236) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 792721498568998944) (lf 141303419363505) (lf 141303419363505)) (lf 3162463)))) (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 25841409253391) (lf 8855301930079440338968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 12616957966) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 8781650066171335786528) (lf 2056439) (lf 2056439))) (node (node (lf 96767761850508) (lf 98966516031540) (lf 96767761850508) (lf 96767761850508)) (node (lf 1564839) (lf 1008923975818674262) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 108863462883376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180253) (lf 9445795936206219739228) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682651) (lf 711652313672171544) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 16577331248) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 738675003700232206) (lf 15906676963) (lf 15906676963)) (lf 141304224751841)) (node (node (lf 106113677861009) (lf 1135006071808557108) (lf 106113677861009) (lf 106113677861009)) (node (lf 745551) (lf 806234503990509600) (lf 745551) (lf 745551)) (node (lf 1135039063399366828) (lf 8781650059574266019860) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 1080956280015552552) (lf 62125695688745) (lf 62125695688745)) (node (lf 991317) (lf 120956211920916) (lf 991317) (lf 991317)) (node (lf 16980582645) (lf 8781650068370359042084) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836929063844724740) (lf 954849991749959710) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526453) (lf 9298167925027583557696) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 122059079008326) (lf 53332690051105) (lf 53332690051105)) (lf 9445872510601273245884)) (node (node (lf 121508719730829) (lf 98966516662324) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 15839158380) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 846766893925957646) (lf 16040911047) (lf 16040911047)) (lf 3227907)) (node (node (lf 99517413499043) (lf 1135012668878323776) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 114361222430762) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 7674638252865355120666) (lf 140203773485231) (lf 140203773485231)) (lf 3178813))) (node (node (node (lf 2617368583) (lf 95667176431662) (lf 2617368583) (lf 2617368583)) (node (lf 8855301943827363070096) (lf 1008908581582143546) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853147) (lf 140747824168986) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 1071978764487606314) (lf 2023655) (lf 2023655))) (node (node (lf 10671562903) (lf 1135002772938129454) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 9372081019704308629600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010214945) (lf 130857722298476) (lf 70925010214945) (lf 70925010214945)) (lf 9445881518900173848766)) (node (node (lf 86441664369572064459407374) (lf 1144001176435408926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691323553) (lf 1112497969007476748) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355549839528) (lf 990895278289027086) (lf 136355549839528) (lf 136355549839528)) (lf 3293455)) (node (node (lf 1333096279248805924) (lf 1144052853481914492) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 6510223439) (lf 1062963873282097232) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 8707854079378573721626) (lf 62129722499121) (lf 62129722499121)) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 85772108652568) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916265447573) (lf 1008901985586118702) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218709) (lf 114360215797796) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 8191345269503022563398) (lf 17114816747) (lf 17114816747))) (node (node (lf 101165808427158) (lf 1135023663659057236) (lf 101165808427158) (lf 101165808427158)) (node (lf 103916399665325) (lf 16577101844) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 8191246158425383026700) (lf 7181475939) (lf 7181475939)) (lf 70926889525313)) (node (node (lf 53330676293657) (lf 837765197866680366) (lf 53330676293657) (lf 53330676293657)) (node (lf 1867988) (lf 130853897093134) (lf 1867988) (lf 1867988)) (node (lf 68727060930661) (lf 7674566191972782178324) (lf 68727060930661) (lf 68727060930661)) (lf 3244321)) (node (node (lf 130304812916909) (lf 7084261376612771282968) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 9395585036) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 1062937480237760544) (lf 16175177905) (lf 16175177905)) (lf 3391845)))) (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 61026049777679) (lf 8855446045267516456984) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272597) (lf 14898937870) (lf 6510272597) (lf 6510272597)) (node (lf 2056371) (lf 7305703376888051138596) (lf 2056371) (lf 2056371))) (node (node (lf 114361021759633) (lf 123155772432480) (lf 114361021759633) (lf 114361021759633)) (node (lf 2023591) (lf 1135030262943416416) (lf 2023591) (lf 2023591)) (node (lf 140202833862863) (lf 129754184122416) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224653533) (lf 9445804944504986124382) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186381) (lf 837753103238774808) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358271) (lf 13288529990) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 936833390257324046) (lf 15906676901) (lf 15906676901)) (lf 141303956250849)) (node (node (lf 8265006124671624773776) (lf 1026922979286351930) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 876611) (lf 990890335050367008) (lf 876611) (lf 876611)) (node (lf 69826572574823) (lf 8117288053041151606810) (lf 69826572574823) (lf 69826572574823)) (lf 3391797))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1369155863667154990) (lf 117659288174678) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8120967193) (lf 140747421515796) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 990888681219162154) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981059645284720644) (lf 1080950779504255006) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953526441) (lf 9372026958916594040896) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 120960238452816) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711704186634616894)) (node (node (lf 8117414157133615939724) (lf 136349912006776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 15972884590) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 1062939679260966926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 1080987065535823968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731143) (lf 140749501890602) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 7305757414586021543962) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3350935))) (node (node (node (lf 108862792450183) (lf 105562781081664) (lf 108862792450183) (lf 108862792450183)) (node (lf 417811) (lf 1026926278626541632) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 103364830920736) (lf 14698569883) (lf 14698569883)) (node (lf 17249018101) (lf 8191246178216592326704) (lf 17249018101) (lf 17249018101))) (node (node (lf 10671546503) (lf 1080966174479351866) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 9372081032898448162936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 1071933684510212108) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841393)) (node (node (lf 122606352326807) (lf 864783497096069160) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557105825) (lf 1071955127001006092) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742763) (lf 999913472794427406) (lf 7315742763) (lf 7315742763)) (lf 3227925)) (node (node (lf 11879653541) (lf 783712107270357016) (lf 11879653541) (lf 11879653541)) (node (lf 131956429430990) (lf 1112518865231642718) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194349) (lf 8781650062872800903194) (lf 16175194349) (lf 16175194349)) (lf 3293521))) (node (node (node (lf 774698310208405636) (lf 864774700667502616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 864790096044884020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232520916) (lf 130852890460196) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 8707863110767084290118) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404368998033136959498) (lf 1135024763170685014) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557138605) (lf 10737836064) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 8707800028486463782924) (lf 15772442787) (lf 15772442787)) (lf 70926620958785)) (node (node (lf 1297089473536073752) (lf 1035923581471342638) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 15302557828) (lf 806234503185203220) (lf 15302557828) (lf 15302557828)) (node (lf 1639378441399517284) (lf 792714901499232276) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309861)) (node (node (lf 130303739076749) (lf 783720903363379224) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 114358605185036) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248952497) (lf 8191147090228696973344) (lf 17248952497) (lf 17248952497)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458762415) (lf 783713207050420254) (lf 131404458762415) (lf 131404458762415)) (node (lf 794711) (lf 84672327663636) (lf 794711) (lf 794711)) (node (lf 2007157) (lf 8707755005684329529380) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 138548935221372) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 1144050656337707128) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 114361826410556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527037)) (node (node (lf 103914654638229) (lf 1080947483117223960) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341855) (lf 14764703795) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 1153006175592333326) (lf 15906676901) (lf 15906676901)) (lf 9482770506747171700960)) (node (node (lf 11208532131) (lf 1144016569598197818) (lf 11208532131) (lf 11208532131)) (node (lf 1925327) (lf 98417296883748) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567834702) (lf 8117306067439661121562) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849709) (lf 864786796436258862) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 96767358402586) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 936857579513495594) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136348821) (lf 95669055479854) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 9371909876321398472788) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 140751448047696) (lf 8657838173) (lf 8657838173)) (lf 141304358887647)) (node (node (lf 18144022454287) (lf 783713206245113886) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862567457) (lf 98415686041612) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711999657) (lf 114354578341902) (lf 16711999657) (lf 16711999657)) (lf 3195149)) (node (node (lf 3154452519) (lf 1135032460087623780) (lf 3154452519) (lf 3154452519)) (node (lf 7449731087) (lf 1071955129416925232) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202605) (lf 8117459189826991996954) (lf 70926084202605) (lf 70926084202605)) (lf 3547567))) (node (node (node (lf 352267) (lf 125353990381668) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 1080987066341130336) (lf 1466515) (lf 1466515)) (node (lf 68725987057749) (lf 122056528871456) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 8707854091473201627184) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214797335) (lf 1008911878976176192) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 16577036300) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890896033) (lf 8781343810401557757964) (lf 123709890896033) (lf 123709890896033)) (lf 70927023808609)) (node (node (lf 999887088878043286) (lf 95669055520814) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197695649) (lf 98417296834574) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 1153042459476590606) (lf 16040960235) (lf 16040960235)) (lf 3195163)) (node (node (lf 10994736874783047434250) (lf 963856092365504536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429430928) (lf 1071986465699643500) (lf 131956429430928) (lf 131956429430928)) (node (lf 17248952559) (lf 9445804907121590779930) (lf 17248952559) (lf 17248952559)) (lf 3244381))) (node (node (node (lf 9961593097067773902854) (lf 1080947480969371672) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515699) (lf 1008908582655885370) (lf 1515699) (lf 1515699)) (node (lf 1135030266232471708) (lf 13288128554) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889361469) (lf 8707854109065387671632) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6862900449933387776138) (lf 1144037459983581280) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472877) (lf 11006271524) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328745918501) (lf 9445804899425009385484) (lf 64328745918501) (lf 64328745918501)) (lf 141304359002337)) (node (node (lf 106113677910169) (lf 1144009972528431150) (lf 106113677910169) (lf 106113677910169)) (node (lf 127008023044231) (lf 936847138716516372) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 8117360107336654782484) (lf 139104127639725) (lf 139104127639725)) (lf 3162411)) (node (node (lf 1062946280693858444) (lf 1080958478770372632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206549) (lf 130851279847436) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007733) (lf 8191201133424225517600) (lf 1007733) (lf 1007733)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3211631) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 8855220865286147522584) (lf 26941189349391) (lf 26941189349391)) (node (lf 6376054855) (lf 11006148622) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 8707854082677108604960) (lf 2007267) (lf 2007267))) (node (node (lf 114909770817677) (lf 11544002699) (lf 114909770817677) (lf 114909770817677)) (node (lf 1564851) (lf 1080969475228827712) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 15972810794) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852565098911132447113276) (lf 8781650099156684619868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521223397525) (lf 1144050654123114616) (lf 88521223397525) (lf 88521223397525)) (node (lf 7084401006900703232156) (lf 11811577904) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 990873288056143886) (lf 15906676963) (lf 15906676963)) (lf 141304358904033)) (node (node (lf 106113677893777) (lf 1035926880006225972) (lf 106113677893777) (lf 106113677893777)) (node (lf 663623) (lf 1112503467505221658) (lf 663623) (lf 663623)) (node (lf 1080994218402152620) (lf 8707800032884510294036) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3326251))) (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 130854635823270) (lf 783718704608559144) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120885273) (lf 103364025614356) (lf 8120885273) (lf 8120885273)) (node (lf 8389566517) (lf 8781641061171104284708) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 810734803673841694) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 9298122882434240004148) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 140750105870396) (lf 6510338141) (lf 6510338141)) (lf 9445872513900345000124)) (node (node (lf 103914386137229) (lf 92369446895656) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 14899634270) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012120989734) (lf 1062937480237678606) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 9482761497348356702400)) (node (node (lf 10773132748219717271556) (lf 1035933477075992640) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128657491869834) (lf 1153019921904435236) (lf 128657491869834) (lf 128657491869834)) (node (lf 132507192090799) (lf 990876586591207450) (lf 132507192090799) (lf 132507192090799)) (lf 3359035))) (node (node (node (lf 1351813) (lf 86871083409438) (lf 1351813) (lf 1351813)) (node (lf 132503030833297) (lf 1008905283047260212) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967087323) (lf 122056126218266) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 1062970465587003434) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 837765197531136046) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9372026976508780085344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 129757271130206) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106334)) (node (node (lf 17044242358287) (lf 1080950781652107294) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788228421268288241696) (lf 135799081615372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131956832239784) (lf 990888681219162126) (lf 131956832239784) (lf 131956832239784)) (lf 3162383)) (node (node (lf 15503581351) (lf 1144046256412147824) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 1062958370958917683) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 8781587012478017601562) (lf 62129856716849) (lf 62129856716849)) (lf 3195211))) (node (node (node (lf 147335430619140) (lf 136349106659448) (lf 147335430619140) (lf 147335430619140)) (node (lf 93091568025198314593337380) (lf 1008900885134966814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1567320846287716436) (lf 96768029491236) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599019) (lf 8781641074365243818044) (lf 16980599019) (lf 16980599019))) (node (node (lf 87971199107220) (lf 1144019867797536832) (lf 87971199107220) (lf 87971199107220)) (node (lf 1423205656265465908) (lf 9932529684) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1153045214564843680) (lf 7674638245168773726220) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926889590897)) (node (node (lf 35736342749209) (lf 131952939237488) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933327044768) (lf 114361222430734) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1126030764565946594) (lf 6493947549655459119124) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440927)) (node (node (lf 97318390243469) (lf 1134992878205894680) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 84671790792716) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 846764694902751264) (lf 132507191877809) (lf 132507191877809)) (lf 3211615)))) (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 8265105198911463276568) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951382) (lf 13288128526) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 8781713116566119088160) (lf 2023635) (lf 2023635))) (node (node (lf 114359947894924) (lf 102265051504698) (lf 114359947894924) (lf 114359947894924)) (node (lf 1564823) (lf 1080981569856733270) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 114361021104176) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067049149) (lf 9445804943405474496604) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 94568201715736) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 12617932860) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 84665214124046) (lf 15369789605) (lf 15369789605)) (lf 141304224751809)) (node (node (lf 123705863905425) (lf 1144013271063314484) (lf 123705863905425) (lf 123705863905425)) (node (lf 876623) (lf 98417028448288) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 8781713109969049321492) (lf 1957999) (lf 1957999)) (lf 3309873))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 1134999475544096808) (lf 62126769446959) (lf 62126769446959)) (node (lf 696345) (lf 122055723565076) (lf 696345) (lf 696345)) (node (lf 16712114405) (lf 8781713118765142343716) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981044251920580612) (lf 963857191004717086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622761) (lf 9371954901322555981888) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 129755660517446) (lf 6510338129) (lf 6510338129)) (lf 2089087)) (node (node (lf 6936696433977169445004) (lf 105563586428992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325167) (lf 16577822828) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 936838887815544846) (lf 16040911015) (lf 16040911015)) (lf 3293443)) (node (node (lf 125906229502117) (lf 1144019868133081152) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 129754385449002) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 8191147086930162090010) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3277117))) (node (node (node (lf 4764852231) (lf 95667175841838) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 1116994972639232058) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 90170691190816) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 1071986461069115434) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 1008905281906409524) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 9298276037806919712880) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212113) (lf 140753327095916) (lf 123710025212113) (lf 123710025212113)) (lf 9408965512754617893054)) (node (node (lf 88521357615255) (lf 94569275457576) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197744817) (lf 936847138179645452) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 1071960072789655566) (lf 1925227) (lf 1925227)) (lf 3326223)) (node (node (lf 97318121824421) (lf 711654513232298008) (lf 97318121824421) (lf 97318121824421)) (node (lf 7584096337) (lf 999920069864292403) (lf 7584096337) (lf 7584096337)) (node (lf 70926083956785) (lf 8781641055673546145818) (lf 70926083956785) (lf 70926083956785)) (lf 3178833))) (node (node (node (lf 95118293049477) (lf 85772108062744) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 1080959579624177710) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890928797) (lf 120957285662756) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 8707854103567829532742) (lf 17114816731) (lf 17114816731))) (node (node (lf 101165808427156) (lf 1008923973604081750) (lf 101165808427156) (lf 101165808427156)) (node (lf 139100906021045) (lf 10335182874) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 9445624755439914237964) (lf 15772459235) (lf 15772459235)) (lf 70926889394241)) (node (node (lf 1297071879269629976) (lf 864786795630952494) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1736836) (lf 140749501890574) (lf 1736836) (lf 1736836)) (node (lf 13429788193594314408036) (lf 738671705568083988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277089)) (node (node (lf 130304007577741) (lf 7895918115857467949080) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820755) (lf 96766418878476) (lf 6241820755) (lf 6241820755)) (node (lf 141303419347121) (lf 6936768493214165762080) (lf 141303419347121) (lf 141303419347121)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 61027123585039) (lf 9150593950447406153752) (lf 61027123585039) (lf 61027123585039)) (node (lf 712789) (lf 15838576654) (lf 712789) (lf 712789)) (node (lf 1859795) (lf 8117360116132747804708) (lf 1859795) (lf 1859795))) (node (node (lf 936845490254913676) (lf 131951865454704) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 2023575) (lf 1144037462198173792) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 130853695766576) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653501) (lf 9445804952201567518828) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572230797) (lf 864774701003046936) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 16577511494) (lf 4228341807) (lf 4228341807)) (node (lf 2007269) (lf 990876586591076366) (lf 2007269) (lf 2007269)) (lf 141303956250817)) (node (node (lf 1335331) (lf 1080966174814896186) (lf 1335331) (lf 1335331)) (node (lf 876635) (lf 999897534305124384) (lf 876635) (lf 876635)) (node (lf 62129856897071) (lf 8191075029336124031002) (lf 62129856897071) (lf 62129856897071)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 97318524526761) (lf 138550009102460) (lf 97318524526761) (lf 97318524526761)) (node (lf 991257) (lf 87971265249306) (lf 991257) (lf 991257)) (node (lf 16980549845) (lf 999895880608120874) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 1116979578335592478) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 9298276011418640646208) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 122059750096976) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711701987074490430)) (node (node (lf 8117414155484147122316) (lf 138548935262332) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222010401) (lf 16577839214) (lf 35738222010401) (lf 35738222010401)) (node (lf 16175128805) (lf 1153011673150554126) (lf 16175128805) (lf 16175128805)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 1117015862554853472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181903) (lf 936845484885434416) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762097385646) (lf 8117414153830718210074) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3375425))) (node (node (node (lf 106507) (lf 116557897359444) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 1080969474155085888) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 108862389141536) (lf 16846119067) (lf 16846119067)) (node (lf 17249018041) (lf 8117504237917893689392) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429708439) (lf 1135009370007896122) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 1466487) (lf 1548349) (lf 1548349)) (node (lf 123710025113761) (lf 7674512144379207122956) (lf 123710025113761) (lf 123710025113761)) (lf 70927023841377)) (node (node (lf 122608365609119) (lf 1080956279210246184) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728433) (lf 1153019920293822476) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449960491) (lf 999920069864292366) (lf 7449960491) (lf 7449960491)) (lf 3277077)) (node (node (lf 12416589993) (lf 810733705034629144) (lf 12416589993) (lf 12416589993)) (node (lf 123159329751184) (lf 1071978769118249054) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303419363565) (lf 9445732849527552720922) (lf 141303419363565) (lf 141303419363565)) (lf 3342673))) (node (node (node (lf 774704907479523466) (lf 963853892469833752) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9002839869819446395028) (lf 1008905284121002036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008927827197329564) (lf 140748495257636) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 8781650087062056714310) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501148682) (lf 1080987063388209219) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115557138589) (lf 12013797408) (lf 106115557138589) (lf 106115557138589)) (node (lf 1053968771944571042) (lf 9445669791436188024844) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926084087873)) (node (node (lf 88521357631633) (lf 1080959577745129518) (lf 88521357631633) (lf 88521357631633)) (node (lf 1630279) (lf 98416223141908) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 936830091722571796) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3326245)) (node (node (lf 130304812884109) (lf 810742501127651352) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916693) (lf 120955675049996) (lf 14295916693) (lf 14295916693)) (node (lf 16174948529) (lf 8781442900588476366880) (lf 16174948529) (lf 16174948529)) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 104465417232550) (lf 810734804814692382) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120967255) (lf 87970862596116) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 8191291207615796346916) (lf 8389599349) (lf 8389599349))) (node (node (lf 82814444134824463330082835) (lf 138548935098435) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825639465) (lf 7084387489496965791790) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 120958896275516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664395965)) (node (node (lf 121506840682645) (lf 1116976280136253464) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575611) (lf 14765416540) (lf 12953575611) (lf 12953575611)) (node (lf 16443547813) (lf 792721498568917006) (lf 16443547813) (lf 16443547813)) (lf 9482770506747171700928)) (node (node (lf 15235063971) (lf 954868683783176256) (lf 15235063971) (lf 15235063971)) (node (lf 1695883) (lf 891811143516471332) (lf 1695883) (lf 1695883)) (node (lf 110620845065368920025317422) (lf 8707601877799440515098) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766697) (lf 1008901984512376878) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 103364428267546) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 990900775847247914) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 102266125246522) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 9150593984532266614870) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 122060555403356) (lf 6510321697) (lf 6510321697)) (lf 141304358887615)) (node (node (lf 52229017165851) (lf 810734804009386014) (lf 52229017165851) (lf 52229017165851)) (node (lf 35737953509409) (lf 806225706555179020) (lf 35737953509409) (lf 35737953509409)) (node (lf 16712081637) (lf 130849266024462) (lf 16712081637) (lf 16712081637)) (lf 3244301)) (node (node (lf 6912548903) (lf 1135033559599251558) (lf 6912548903) (lf 6912548903)) (node (lf 14027448519) (lf 1112519961656279088) (lf 14027448519) (lf 14027448519)) (node (lf 62129856946257) (lf 8707755000186771390490) (lf 62129856946257) (lf 62129856946257)) (lf 3162439))) (node (node (node (lf 1155211) (lf 126453502009446) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 1144046257217454192) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 129753110380576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 8707863098672456384560) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214797333) (lf 1080969473014235200) (lf 2214797333) (lf 2214797333)) (node (lf 68723839311925) (lf 417806) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 7674584201973245181964) (lf 141302345474209) (lf 141302345474209)) (lf 70927023808577)) (node (node (lf 999903581619609754) (lf 98967590404148) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197630113) (lf 12012830734) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 1062971565098647566) (lf 15906726115) (lf 15906726115)) (lf 3244315)) (node (node (lf 10994736881380318601226) (lf 1008892088639291416) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6107586579) (lf 1153051258992459884) (lf 6107586579) (lf 6107586579)) (node (lf 16175194321) (lf 7674584212968361459744) (lf 16175194321) (lf 16175194321)) (lf 3277149))) (node (node (node (lf 9961593105863866925062) (lf 1116976279800709144) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564857) (lf 1080966176693944378) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 13959299114) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 8781641085360360095824) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043492070650799079562) (lf 1117024658312331376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472861) (lf 12013830180) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603345246266892386) (lf 693635708220506126) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 141304359002305)) (node (node (lf 106113677910161) (lf 837768496401563700) (lf 106113677910161) (lf 106113677910161)) (node (lf 126458200178887) (lf 990890334245060628) (lf 126458200178887) (lf 126458200178887)) (node (lf 132507057823917) (lf 8781442893991406600212) (lf 132507057823917) (lf 132507057823917)) (lf 3195179)) (node (node (lf 1062952877965025420) (lf 1116987275789402136) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16443416725) (lf 140746884644876) (lf 16443416725) (lf 16443416725)) (node (lf 958563) (lf 8781496943784004911136) (lf 958563) (lf 958563)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 61026184060971) (lf 8264952076524132401176) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609976631495) (lf 344078) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 9445723845626832846880) (lf 2007251) (lf 2007251))) (node (node (lf 114910844559501) (lf 95667981738030) (lf 114910844559501) (lf 114910844559501)) (node (lf 1466535) (lf 1135012670757371968) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 17180917802) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768221) (lf 9445732885811436437596) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521223397517) (lf 1144052853146370172) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697964) (lf 12013928496) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876195) (lf 999880487445102606) (lf 1876195) (lf 1876195)) (lf 141304358904001)) (node (node (lf 123705863938193) (lf 1080962876280012852) (lf 123705863938193) (lf 123705863938193)) (node (lf 22012362822) (lf 1071955127940530202) (lf 22012362822) (lf 22012362822)) (node (lf 1135039063399415980) (lf 8781587009179482718228) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3522863))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 864783497901375528) (lf 1450033) (lf 1450033)) (node (lf 794709) (lf 108861583835156) (lf 794709) (lf 794709)) (node (lf 7852564533) (lf 9445723847825856102436) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 837756401438113822) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 8855446060660679245876) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 114362497499206) (lf 53332690051153) (lf 53332690051153)) (lf 9445872513899808129212)) (node (node (lf 121506572181645) (lf 11544002704) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 14899142750) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 90162772344846) (lf 16040911075) (lf 16040911075)) (lf 3162371)) (node (node (lf 10773348921001831055364) (lf 1080969473349779520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 98418102239274) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 1071941381091835930) (lf 140203907735759) (lf 140203907735759)) (lf 3391803))) (node (node (node (lf 1105927) (lf 92368641548328) (lf 1105927) (lf 1105927)) (node (lf 8855301943827497320592) (lf 1135006072613863476) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853203) (lf 129752707727386) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 1071977664975962154) (lf 2040055) (lf 2040055))) (node (node (lf 2080579607) (lf 864786795295408174) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559963) (lf 9298276029010826690656) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510223393) (lf 130856782774366) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106302)) (node (node (lf 52228882915343) (lf 1116979578671136798) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268019740704) (lf 846775145632071692) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136354878750888) (lf 999895880608120846) (lf 136354878750888) (lf 136354878750888)) (lf 3211535)) (node (node (lf 1384489) (lf 1135043455203901560) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 990906279244038224) (lf 16040845519) (lf 16040845519)) (node (lf 70926084186193) (lf 9445669799132769419290) (lf 70926084186193) (lf 70926084186193)) (lf 3260747))) (node (node (node (lf 17985282058) (lf 138548129915004) (lf 17985282058) (lf 17985282058)) (node (lf 93091568025198314593337364) (lf 8265105202209998159902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567320846489067604) (lf 103365099356196) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980599003) (lf 8117504250012521594950) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278484) (lf 1008922874092453972) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115557187757) (lf 12013699092) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214430625952) (lf 8781442889593360089100) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889590881)) (node (node (lf 53328528793625) (lf 138550009004156) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602263833815416992) (lf 120958292295694) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 8707556838504631844884) (lf 1941613) (lf 1941613)) (lf 3178785)) (node (node (lf 130304007577765) (lf 774706007527112728) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 87970325725196) (lf 14430134419) (lf 14430134419)) (node (lf 17248952557) (lf 936836688792338464) (lf 17248952557) (lf 17248952557)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 34637770743823) (lf 8855401009271242670104) (lf 34637770743823) (lf 34637770743823)) (node (lf 1108003719927611542) (lf 13959299086) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 9445795903220870905888) (lf 2056419) (lf 2056419))) (node (node (lf 114361021636748) (lf 105563586388032) (lf 114361021636748) (lf 114361021636748)) (node (lf 2023615) (lf 1080987067414872160) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 120958090969136) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719069) (lf 8781713150650979549278) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186389) (lf 783709907710230552) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592303) (lf 13288128563) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 792718200033984526) (lf 16443613413) (lf 16443613413)) (lf 141304224686273)) (node (node (lf 123708011454609) (lf 864793392700719162) (lf 123708011454609) (lf 123708011454609)) (node (lf 647179) (lf 846775146974248992) (lf 647179) (lf 647179)) (node (lf 69826572574827) (lf 6493974574551758274586) (lf 69826572574827) (lf 69826572574827)) (lf 3326257))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 98967590502452) (lf 62126769446953) (lf 62126769446953)) (node (lf 991329) (lf 129752305074196) (lf 991329) (lf 991329)) (node (lf 16712114389) (lf 9445795905419894161444) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981059645284720658) (lf 1008893187278503966) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12416622745) (lf 9150666030031676768320) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 130855172161606) (lf 8657838175) (lf 8657838175)) (lf 70927023726687)) (node (node (lf 8117288054694580748428) (lf 123155772473440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325151) (lf 15972810803) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 990882084149297166) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 1080980468466057300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465167) (lf 130853897093162) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762366017710) (lf 8707655920994969059354) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3309885))) (node (node (node (lf 13355901063) (lf 98965711314996) (lf 13355901063) (lf 13355901063)) (node (lf 434227) (lf 1144016570403504186) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 10737762336) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 1153051255569743914) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 864793392365174842) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 9372063014101892137072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490653) (lf 140753461313646) (lf 141302345490653) (lf 141302345490653)) (lf 2105473)) (node (node (lf 105014166282395) (lf 783718703803252776) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197744801) (lf 990890333708189708) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449976939) (lf 990900775847247886) (lf 7449976939) (lf 7449976939)) (lf 3391763)) (node (node (lf 11879653543) (lf 756690509506084888) (lf 11879653543) (lf 11879653543)) (node (lf 1513271053890756686) (lf 999920075568562268) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577312605488510795824) (lf 9445723842328297963546) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3211601))) (node (node (node (lf 6346382602072256233604) (lf 711652313336627224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915996881045) (lf 1116988376643207214) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218653) (lf 122056797306916) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 8781641079862801956934) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269787) (lf 1080981567642140758) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 12013748250) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 8117504218126684389388) (lf 15772475619) (lf 15772475619)) (lf 70926621089889)) (node (node (lf 1297089471455674392) (lf 1008901983707070510) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1867908) (lf 806229005626982420) (lf 1867908) (lf 1867908)) (node (lf 1639371844329750628) (lf 7674584206371291693076) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3326241)) (node (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820693) (lf 103363488743436) (lf 6241820693) (lf 6241820693)) (node (lf 132507057660081) (lf 7674638256163890004000) (lf 132507057660081) (lf 132507057660081)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 91277957943850287122137102) (lf 9150666008041444212760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885333) (lf 15972810766) (lf 8120885333) (lf 8120885333)) (node (lf 1728691) (lf 7674737337554715590692) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 136349911965816) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 1117024660526923888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 140749300564016) (lf 140202699612375) (lf 140202699612375)) (lf 141304224522429)) (node (node (lf 121508719730843) (lf 954846693550620696) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 13960110160) (lf 8523341883) (lf 8523341883)) (node (lf 1876133) (lf 1062934181702746126) (lf 1876133) (lf 1876133)) (lf 141303956119745)) (node (node (lf 2885984291) (lf 1116994971833925690) (lf 2885984291) (lf 2885984291)) (node (lf 12175328519692063621130) (lf 1062947929088426016) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826572574767) (lf 8707583863400931000346) (lf 69826572574767) (lf 69826572574767)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783085) (lf 139649520730238) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 90170288537626) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 1071953475719790634) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525703317) (lf 1134993976845107230) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711688377) (lf 9372062987713613070400) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 129756331606096) (lf 70925010329633) (lf 70925010329633)) (lf 141304358985967)) (node (node (lf 8117414157133615890572) (lf 139648446890110) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221944865) (lf 17181335680) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711999717) (lf 96760244813838) (lf 16711999717) (lf 16711999717)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 1135030261064368224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 936845487502917680) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 8781496940485470027802) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408193))) (node (node (node (lf 122891) (lf 117657408987222) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 1135012669683630144) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 114359947362336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8781587024572645507120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 954868683447631936) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 9395658764) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490593) (lf 8781316788803793485836) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841345)) (node (node (lf 122606218076311) (lf 1134999474738790440) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197728417) (lf 98416222961678) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181459499) (lf 1062970465587003406) (lf 7181459499) (lf 7181459499)) (lf 3326229)) (node (node (lf 828759099802173604) (lf 864776900563173400) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 131955422773392) (lf 1112519964743286878) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192107217) (lf 8781713113267584204826) (lf 132507192107217) (lf 132507192107217)) (lf 3178845))) (node (node (node (lf 774704907278172292) (lf 1008889888743620632) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 1135006073687605300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520860) (lf 11811553322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492573) (lf 8781713137456840015942) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404369013426299748362) (lf 1117015862219309152) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139101174472885) (lf 10738393120) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 8781641047976964751372) (lf 1876069) (lf 1876069)) (lf 141304359002361)) (node (node (lf 106113677910173) (lf 1116988374764159022) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912925767) (lf 846775146168942612) (lf 6912925767) (lf 6912925767)) (node (lf 139104396091627) (lf 1071938082556952596) (lf 139104396091627) (lf 139104396091627)) (lf 3375401)) (node (node (lf 846773498580074636) (lf 864785696656195608) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443482325) (lf 122055186694156) (lf 16443482325) (lf 16443482325)) (node (lf 141303419117745) (lf 7305757417884556427296) (lf 141303419117745) (lf 141303419117745)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 130853696299174) (lf 837756402578964510) (lf 130853696299174) (lf 130853696299174)) (node (lf 6510272537) (lf 90169885884436) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 8707800041680603316260) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 139648446849150) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 8855301942174068244526) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 122058407919676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139104127525053)) (node (node (lf 103914654638221) (lf 1134990678645768216) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 14764925020) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 846764694902669326) (lf 1892455) (lf 1892455)) (lf 9482770506747171569856)) (node (node (lf 1017911383462019235) (lf 963875883037933632) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925339) (lf 936847139790258212) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567638062) (lf 792718200034115610) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3424567))) (node (node (node (lf 1155205) (lf 83572548526104) (lf 1155205) (lf 1155205)) (node (lf 97318390276241) (lf 1080959578550435886) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869851) (lf 108861986488346) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 990906273405468714) (lf 991351) (lf 991351))) (node (node (lf 7822122132367603810436) (lf 123156846174304) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638710399019) (lf 9371954913417183887446) (lf 34638710399019) (lf 34638710399019)) (node (lf 70925010313297) (lf 129757136912476) (lf 70925010313297) (lf 70925010313297)) (lf 141304358756543)) (node (node (lf 18144022421519) (lf 837756401773658142) (lf 18144022421519) (lf 18144022421519)) (node (lf 70922862534689) (lf 806229005090111500) (lf 70922862534689) (lf 70922862534689)) (node (lf 16711983273) (lf 140746078633998) (lf 16711983273) (lf 16711983273)) (lf 3260685)) (node (node (lf 6912598055) (lf 1144040758854008934) (lf 6912598055) (lf 6912598055)) (node (lf 14966989007) (lf 990895284127760444) (lf 14966989007) (lf 14966989007)) (node (lf 62129856946225) (lf 8117504225823265783834) (lf 62129856946225) (lf 62129856946225)) (lf 3211591))) (node (node (node (lf 1269899) (lf 131951059927051) (lf 1269899) (lf 1269899)) (node (lf 31339638464533) (lf 783720903766032414) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567305453124927572) (lf 130852622024736) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8523833435) (lf 8781650074967428808752) (lf 8523833435) (lf 8523833435))) (node (node (lf 3825475609) (lf 1080969471201927232) (lf 3825475609) (lf 3825475609)) (node (lf 1423172670715281460) (lf 1466382) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 141302345375905) (lf 792710503452721164) (lf 141302345375905) (lf 141302345375905)) (lf 70927023743073)) (node (node (lf 999903581619609750) (lf 105564660170816) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7121298999747529801888) (lf 98418102239246) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 1071978764487606286) (lf 16846266603) (lf 16846266603)) (lf 3277083)) (node (node (lf 10994736881380117200906) (lf 1026906487148806168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430150867) (lf 1153052358504087662) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 8117306070738196004896) (lf 16175194289) (lf 16175194289)) (lf 3293533))) (node (node (node (lf 9961593105864873598986) (lf 1134990678310223896) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515687) (lf 1135009372222488634) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 14764703786) (lf 69825498701855) (lf 69825498701855)) (node (lf 68726792364093) (lf 9445723872015111913552) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618172539944263818) (lf 1135039056821846128) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996946589) (lf 11006828580) (lf 103915996946589) (lf 103915996946589)) (node (lf 1603340847750594596) (lf 792714901499052046) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 141304358969585)) (node (node (lf 123705863954577) (lf 864790094165835828) (lf 123705863954577) (lf 123705863954577)) (node (lf 117661570228358) (lf 1071955127537877012) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104396091565) (lf 8781496937186935144468) (lf 139104396091565) (lf 139104396091565)) (lf 3244331)) (node (node (lf 1062952877763625100) (lf 1135001674298916888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364884) (lf 9932275726) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 7674737335355692335136) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 61026184060943) (lf 8265006119719660945432) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 11811553294) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 8707863089876363362336) (lf 2007219) (lf 2007219))) (node (node (lf 114910844690577) (lf 98966516621364) (lf 114910844690577) (lf 114910844690577)) (node (lf 1466519) (lf 1080980470345105492) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 103365904662576) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768189) (lf 8781713149551467921500) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914654638235) (lf 85772108693528) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697948) (lf 11812134960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 1153002877057400846) (lf 15369789605) (lf 15369789605)) (lf 141304224751857)) (node (node (lf 123708011454621) (lf 1116991673299042356) (lf 123708011454621) (lf 123708011454621)) (node (lf 647235) (lf 1153019921233346586) (lf 647235) (lf 647235)) (node (lf 1135037413930598572) (lf 8781641052375011262484) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178801))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 1008898685977493544) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967253) (lf 114359142055956) (lf 8120967253) (lf 8120967253)) (node (lf 7852433461) (lf 8707863092075386617892) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 864777999202385950) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 9150593972437638709312) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 120959567364166) (lf 70925010329693) (lf 70925010329693)) (lf 9335178535360133824700)) (node (node (lf 121508719730837) (lf 95667981778990) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325179) (lf 16577708126) (lf 17114325179) (lf 17114325179)) (node (lf 15504007367) (lf 792723697592205326) (lf 15504007367) (lf 15504007367)) (lf 3195139)) (node (node (lf 10773348927598900822020) (lf 1116998270368809024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465223) (lf 103366105989162) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 6936768489915630878746) (lf 140203773485287) (lf 140203773485287)) (lf 3522875))) (node (node (node (lf 1543626759) (lf 11543904395) (lf 1543626759) (lf 1543626759)) (node (lf 8855301943827497287824) (lf 864793393506025530) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846135515) (lf 130852219371546) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 1153042459476590634) (lf 2089207) (lf 2089207))) (node (node (lf 10268893331) (lf 1080959577409585198) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 9372063005305799114848) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 140752387571806) (lf 8657838113) (lf 8657838113)) (lf 9445881521099733975230)) (node (node (lf 52228882882575) (lf 1134993977180651550) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115691421857) (lf 891811141905858572) (lf 106115691421857) (lf 106115691421857)) (node (lf 136355549855912) (lf 1071953475719790606) (lf 136355549855912) (lf 136355549855912)) (lf 3260687)) (node (node (lf 1333096279248805926) (lf 1144050654458658936) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1712209) (lf 1112510068198965328) (lf 1712209) (lf 1712209)) (node (lf 70926084186161) (lf 8191345245313766752282) (lf 70926084186161) (lf 70926084186161)) (lf 3293515))) (node (node (node (lf 147335430619140) (lf 139647641542782) (lf 147335430619140) (lf 147335430619140)) (node (lf 93091568007182266614972436) (lf 864786797510000686) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709890978005) (lf 108862657576996) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 8707800060372300988486) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165338640532) (lf 1117009265149542484) (lf 101165338640532) (lf 101165338640532)) (node (lf 139101174472891) (lf 9933086740) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483)) (lf 70926889590849)) (node (node (lf 53330676293663) (lf 810743600102408238) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 122057803939854) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 8781343814799604269076) (lf 68727060930667) (lf 68727060930667)) (lf 3211553)) (node (node (lf 103915728511117) (lf 6641539518842936737816) (lf 103915728511117) (lf 103915728511117)) (node (lf 981902380739747986) (lf 90169349013516) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16175177937) (lf 990879885126090784) (lf 16175177937) (lf 16175177937)) (lf 3342687)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 61026049810447) (lf 9150548914451132366872) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553853078) (lf 14764703758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 999889283538305060) (lf 2056403) (lf 2056403))) (node (node (lf 936845490254913676) (lf 116558702665812) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1368215) (lf 1117015864433901664) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 122057602613296) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719037) (lf 9445795937305731367006) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230805) (lf 810731505474502680) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592287) (lf 13289021510) (lf 4362592287) (lf 4362592287)) (node (lf 1941733) (lf 846761396367736846) (lf 1941733) (lf 1941733)) (lf 141304224555201)) (node (node (lf 7084274890716363292816) (lf 1008908580776837178) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 745539) (lf 936847139521822752) (lf 745539) (lf 745539)) (node (lf 62129856929839) (lf 6936696432321592819738) (lf 62129856929839) (lf 62129856929839)) (lf 3375413))) (node (node (node (lf 729663413244969092) (lf 3539325) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1369155862660497448) (lf 102266125385786) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 794649) (lf 130851816718356) (lf 794649) (lf 794649)) (node (lf 16712114357) (lf 936845484885409834) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182981059645083369476) (lf 1080950781316562974) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 9298239982621621616704) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 140750776959046) (lf 6510338081) (lf 6510338081)) (lf 115457138711704186634747966)) (node (node (lf 8117414157133615939732) (lf 131951865495664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 15973376110) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 999889283538255886) (lf 131407143297191) (lf 131407143297191)) (lf 3326211)) (node (node (lf 8412526040113757855906) (lf 1135024763506229334) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989319) (lf 135805658841130) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 8781442897289941483546) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3326269))) (node (node (node (lf 13356032135) (lf 102264246198330) (lf 13356032135) (lf 13356032135)) (node (lf 483379) (lf 1008911880117026880) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 96767761055776) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259515448) (lf 8191201142220318539824) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642899) (lf 1008908580441292858) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 9372081028500401651824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025212065) (lf 936825693675831308) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841401)) (node (node (lf 122606352326811) (lf 837761899331797032) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557171361) (lf 999897532962947084) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255283307) (lf 990906273405468686) (lf 8255283307) (lf 8255283307)) (lf 3195157)) (node (node (lf 101716705222821) (lf 94568470216728) (lf 101716705222821) (lf 101716705222821)) (node (lf 132506252353681) (lf 1153042462899437660) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577380161132323012656) (lf 8707863086577828479002) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3260753))) (node (node (node (lf 702640716170477700) (lf 94568201674776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002857885867424759972) (lf 837768498280611892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053717661) (lf 129753378816036) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 9445723866517553774662) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404224882845061103626) (lf 1117010364661170262) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100906021021) (lf 16577151002) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 8191291194421656813580) (lf 15504007331) (lf 15504007331)) (lf 70926621089857)) (node (node (lf 1297089473536073758) (lf 1026916382216585262) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 15302557828) (lf 806232304161914900) (lf 15302557828) (lf 15302557828)) (node (lf 1639378441600868458) (lf 8117306064141126238228) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3227941)) (node (node (lf 130304812884133) (lf 8855148807692109463576) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804051) (lf 108861046964236) (lf 14832804051) (lf 14832804051)) (node (lf 17248952529) (lf 8117360113933724549152) (lf 17248952529) (lf 17248952529)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 131403519221927) (lf 9372026936926361485336) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167513) (lf 17180917774) (lf 5839167513) (lf 5839167513)) (node (lf 9224480056518695862450) (lf 8117459195324550135844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 138548935098379) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1144046258291196016) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 108864268189756) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527069)) (node (node (lf 88521223348365) (lf 1008889889079164952) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341871) (lf 16577593424) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1071941381091704846) (lf 16443613413) (lf 16443613413)) (lf 141303419248833)) (node (node (lf 2886000675) (lf 1135009370343440442) (lf 2886000675) (lf 2886000675)) (node (lf 1794255) (lf 1153019921635999776) (lf 1794255) (lf 1794255)) (node (lf 69826438324271) (lf 7674584209669826576410) (lf 69826438324271) (lf 69826438324271)) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 97318524526737) (lf 837765198671986734) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376104027) (lf 10335109146) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 990895278289027114) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 1144001176099864606) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 9372081002112122585152) (lf 12416524441) (lf 12416524441)) (node (lf 6510321745) (lf 130855843250256) (lf 6510321745) (lf 6510321745)) (lf 141304358985951)) (node (node (lf 1302559) (lf 94568604368926) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 17181892736) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712081639) (lf 103358119886862) (lf 16712081639) (lf 16712081639)) (lf 3178765)) (node (node (lf 8412526040113757855876) (lf 1117018061578109028) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989263) (lf 1112511165563125808) (lf 6375989263) (lf 6375989263)) (node (lf 1974385) (lf 7674737332057157451802) (lf 1974385) (lf 1974385)) (lf 3440961))) (node (node (node (lf 221195) (lf 123154967126112) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 1080981568782991446) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 120957017227296) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8191345257408394657840) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 963875882702389312) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 12013633548) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474257) (lf 7674539165976971395084) (lf 141302345474257) (lf 141302345474257)) (lf 70927023808625)) (node (node (lf 855771900802187414) (lf 1144006673993547816) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197695665) (lf 98417028366350) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255266859) (lf 1071977664975962126) (lf 8255266859) (lf 8255266859)) (lf 3162395)) (node (node (lf 10994520702000933650442) (lf 954848893110747160) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080987069898670224) (lf 1071986461069115443) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107185) (lf 9445795899922336022554) (lf 132507192107185) (lf 132507192107185)) (lf 3195229))) (node (node (node (lf 9961448981879698046982) (lf 1080947482781679640) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123072213014) (lf 864793394579767354) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 12616957994) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492541) (lf 8191345275000580702288) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 102815008792731) (lf 1135030260728823904) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557073053) (lf 16577200160) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520101) (lf 8781650055176219508748) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002353)) (node (node (lf 88521357598865) (lf 1135002773273673774) (lf 88521357598865) (lf 88521357598865)) (node (lf 98531217821735768159698950) (lf 891811142442729492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873069) (lf 7305703368091958116372) (lf 132507057873069) (lf 132507057873069)) (lf 3457321)) (node (node (lf 1062952877965025444) (lf 1008900884732313624) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832803989) (lf 129751768203276) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107209818288) (lf 8117414157129253093408) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 130854635831471) (lf 1008893188419354654) (lf 130854635831471) (lf 130854635831471)) (node (lf 991319) (lf 9932455956) (lf 991319) (lf 991319)) (node (lf 8121131061) (lf 8191345250811324891172) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161191059) (lf 94568604327966) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 8855446057362144362542) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 129754989428796) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131228)) (node (node (lf 121506840682637) (lf 1143997877900525592) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 16577691740) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 936836688792256526) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770506746634698944)) (node (node (lf 1351717) (lf 1008911879311720512) (lf 1351717) (lf 1351717)) (node (lf 1794187) (lf 990890335318802468) (lf 1794187) (lf 1794187)) (node (lf 110621361574202983892762670) (lf 846761396367867930) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473719))) (node (node (node (lf 11074183301) (lf 83572547936280) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 837768497206870068) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 114359544709146) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 999913472794427434) (lf 1040503) (lf 1040503))) (node (node (lf 7822230218758660702340) (lf 138550008840259) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064422427) (lf 9150666042126304673878) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555735073) (lf 130856648556636) (lf 53332555735073) (lf 53332555735073)) (lf 140204578824415)) (node (node (lf 34636831121423) (lf 864777999537930270) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862469153) (lf 806232303625043980) (lf 70922862469153) (lf 70922862469153)) (node (lf 16712081577) (lf 846773490995822606) (lf 16712081577) (lf 16712081577)) (lf 3293453)) (node (node (lf 15503532199) (lf 1117024658647875696) (lf 15503532199) (lf 15503532199)) (node (lf 16040730831) (lf 1112510066856788028) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202577) (lf 8191291202118238208026) (lf 70926084202577) (lf 70926084202577)) (lf 3424585))) (node (node (node (lf 1155085) (lf 131951060148336) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 810742501530304542) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861204) (lf 140748226822176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 8781713125362212110384) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929301) (lf 1116998270033264704) (lf 88520954929301) (lf 88520954929301)) (node (lf 1423205656265465914) (lf 974862) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1013431976714698912) (lf 936825693676060684) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023743041)) (node (node (lf 999903581552459926) (lf 117659288076374) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9445602264933595545776) (lf 103366105989134) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 1153051255569743886) (lf 16040943843) (lf 16040943843)) (lf 3293467)) (node (node (lf 90068884532267569981440010) (lf 1080949682677350424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 9395355660) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363537) (lf 8707601881097975398432) (lf 141303419363537) (lf 141303419363537)) (lf 3342685))) (node (node (node (lf 81605370723245044522893318) (lf 1143997877564981272) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515671) (lf 1008911881190768704) (lf 1515671) (lf 1515671)) (node (lf 69825364451415) (lf 14898937898) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658419772) (lf 9445732879214366670928) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 1144046256076603504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 1466410) (lf 139100905971885) (lf 139100905971885)) (node (lf 1603345245797105700) (lf 846758097832804366) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 141304358969569)) (node (node (lf 88521223381137) (lf 963869285968166964) (lf 88521223381137) (lf 88521223381137)) (node (lf 126457663250566) (lf 806232304564568090) (lf 126457663250566) (lf 126457663250566)) (node (lf 139104127590573) (lf 7674737328758622568468) (lf 139104127590573) (lf 139104127590573)) (lf 3260715)) (node (node (lf 8707709976289488437388) (lf 1144008873553674264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 10334978062) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8707755003485306273824) (lf 2023669) (lf 2023669)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p26737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104c43880b511a93d2e04788409e9302d41b54f47913e05847a383608847108c42a4f4782c2238c7a2c05b0111229644f8c95114a14fc0b088a71e7a210c1e788af0da21b8c45b88b306420ad41b1489f914a14fc0b0805b113e3d0e42888a71e7f023c2688f40913f22940b0805d00b63cfc26884d71e82220444f81309e7f22940b0805d00b6023c79e8f41099a238c098884091c7211c17b88408587093c16148a58a7e058402e805b02b2123c45284d1011e2154428831f0e2a055c43180c9084620f2452c161092614fc3398c950c4e238c77486cf11b6229446f4f2d811e2142452c01d0a760db242dc05d103b09fc13d81568c4f0174796453f82c2016c29f8c950dd21b54313849311fe20740478866903b058424983cf10cd189e29f8c950dd2189c79e88af079e210a29fc6270a7e058402e805b0d9a216c26881591c22207445b88a51e760d04169813111013cee02e84d102b2016c1cd82a311661c44797c08907a9229632c863f00ba058426881591c221b3402d87b3106620c4357858b043a22842ca88af0e220f3c4598f17108204b421480b51151207670886cd05a21bfc45288b305ae18f4151861b06821edc40f881d0c9d38461858311114a0b4445b485b8d9a189c29f816100ba016c0478f3d0926056423d88670c7e196442d83110d6220f441882a1106621043d9813105a60d0242dc05d02c203240ab827b01ca210442cc05d0192055c184815908f6219c798863f0cb21ac43d98845906620c2313c53f02c2017402d8137061e3d0442286cd09a2023c78b8841026204b416980a5016602d442688530532189c1328eed0681211629f816100b6325436a80891e8204dc0b0805d00b63c5c4208867025a123405a8f2f10a914fe0b0805b00560074011839b1e763cfc26584cd011e325478b86e90daa1b9c42f886710c6191c24682b910aa195429f853b0a6e18bc42281b310b20dfc42d884d03420dd47084f3f9e763d0479e84d71e7d3cf60b0805b1e793d0602e8f411b5604e46a24f4180ba04ec0a08d0c9e7f058464a86e90daa1b9c45788b71166191c27183cf1e2e0ae432a85db0c021b0a79ec08f10853cee0b0805d00b6124c0ac84cb099a023c64a86d510cd3ce621f814501e13cde14583629e6b195424a4f3383060d82755c09901e1018600c80611d561c92798c05d019202cc0ab884d064a0c7c4278e9510a13cbe2098852913f0bdc44f4f2d863e0d8c13f81569e571ecc74a4f2980c203c4793cea10e6d3c96218883c9e470f742064f218652086c14781569e3f0e6c1e84f1d89ea0db278dc7e110461f2a24bc16100ba00ac00e802307363c640ac8497065a055c063885702d220f278cc84302ce215a78bc84302c620f23c9c81f0f251e8e41987a29e2b059c4364f1382c605a4456487d91ee05a443e4f1188da2102787c85110c61b6c43345038a06185a786cef504c93bee19585ae9def016c77b44959df61252781c50f06d93bee77d8f028f2f2244372889885a30c9c16847338e661e5a132c24d04c93c2e32386610d853c261e7808e9dd711b40c3805d00b63baa783c8a70dde22ba3d2c83310311cc639887a50581204640886e70dc6236a408c8fd0dde23823bbc8110eed124e02e849302b10b4602e82550cda0b42782c05b048207ec02d802b003a09042bd81b303e93c0e47186f111f13c063db8eff903e207277ec165114d09d612982749df71b6436d88d88637017412a831a9df3094c15482709def15f40fd4ef58f22206a779c0c9065a055a0adc0c9063e055a0acc1590516056a778c16d0e723bbe41287669dcf0cb4773431b86360b22773c05d01a63b9a3f8c8110fe13bb63da879190561e423ccc66d0d8d1cd639a879904ed203e408880e9dd70bec0984ee99dd21ba436888e29dd3238436f89049dcf125c0af4ee584a609ba139c25304e50b0612782c0851315442b7421f8cc21b1210ec21d0512087a771c2b70196039a3a9c8050ea51aa622480fa8d4b1aa430086a49d63095433382ce959b192c06583dd08152b2e12a82c886cb18cc3534345861a0d1413b8eb10f6503ae300860f07f9038e075827f01c50d861b2827b06c1019e008800b000210dc1ca80671d561f02556caad15961b545664ee182360fdc2394edf823e00f40374edd822e3b6276dc0b51db3016c01c806e9daf0acc0bc80e886970d5c1a5829480e3016c0f8803b00e13b5601c812500dd3b4e01e836c9da3016c01e8070892b240c47a86e111bd0f8e32585a107460f8c24a866b08160a2c3634ecf83c601c2063c0c9018e126c1cf802e9d9b08bc39c88250f113b2e02d807083b301640ec477990461de23edc73d0f0320143ed472d8e5a1e02764c5ed07ad1dc63f287709d8f112c30b4ec5877e088a3bdc8250ef53b0e103807a9d8301ec74ece9d0ef53afe22783a2834b00d40d280629d7b0efc2ed83d480c7014c0314ebb8bce160a75cc553040a076275bc6290ca901ee02a807a8f77208c3dd4eb58b7a15b2759c5510ad93ac641987989d5f14a41bf4ead8ef23aae41187369d53012c03d4ea78baa3a961df83d49d471cdc3a1c8230e853a8641187569d3f1d6474ec8250e893a6e3fe87e50e7d06960d28e998e761dbe40b876e9d2f0f142d941d3838614c20e6c1d3039a0a5274ac29905aa0d0228fc4e70a3d) (q (ReplayFast.packedGroup 6 0x70c2d540c78166346c6f083a1073616c406341659e8a238c1b041639e8a02cc68d805d1b1a058c0a28df102ca0bbe16880b31bc201746c6884f057e238c6f541638166346c6f0805d10860564313816302ca1ae4063c849041e37ca059c0c70dee219417780b302c20bec1b084150dee02cc0b0839b0df61c340b283d71149105637b80c710ca105437b80b302c21c3c3138842882b0bbc7a086f70166031c20a816102ca219417d86fb06c1105637b80b3018e3bac43242ef8dee21020b2c39f0736127478984988167031c0b0805b02ca0bbc05988e111ee24143708865192a3bf404743098f4a20c20b4c745016b20943fb40b382ca0584059885b05de105402e839f02b20e6c24c80d302ae0c94184847b084610a405a842d11bd02d6059839f00ba05840ac816507360bbc24c80d310b605a405a842d10f502d6072842d112a02d421288e68853236446788f511f2197c31e843308521ac443a88e51062039405b88331e56232a211c16502c202cc42d82ef082a32541cd816307421c1c2d8849508460f5c42b8867109216542628e548847016c211449582c2016c42f84239e3e023a20ac6cd092e1252177c1610166216c02e815902ca031c02d82ef082a023c29f84d1192a108c24b853711fe1b6c47d45378dbe14da211cee911f910560638865082a02cc02e816102b2123c42d81650e0632543848863084620f2381c6cd1e1e125e3228eb6882b059443380b302c201740648157064a213c32f863f018e2194184828d02b211ec42d80e5082a1ac4418883310821ecc79844158d9a056c78742ef82c210520b1c05d1e4102ce0b2816101660bbc0b184159e8a21420b1cc95018e05841cf839b082a058c7a0849f0c96125c482887f10ce14fc0ad88ff0a6f1bbc48144978c96058436d86df092e14fc43b88fd02b623ea24bc64b1e2e218c0ad8864882b058445b88b50db61b7c45988af0c8a056c29f8f1685df02cc64a8165073e0e6c24e8f41115a229c37088b6816705941cf839b0166127445285ef1e3d02ce0b0805b1e86031c059841502c622d43848433116502ce36680c702c2017402d8497011e229479e884110ca1334187812d02620bbc38480a5016a02cc169884f10c6214c42682a30c3a124c74a44978d9a031c0b0805d00b6134426b8f411e7622d470888810e1204b409888b3014a02d405982d31152228c1a0861d09273bb4132441582c2016c78b8f3f10d9059629b816502c20e6c20a849307a1105620a84970def05847a24537882a058402d808f10b221442498f16882b031c0b0805b0dee105404788650df214da20ac1610dee124c06384150df213447a088b4882b058437b849302ca191c0638c95082a22d44088f411202123415c865511e218b420988e8882b32540b086f709260594323815b082a3c1c4594415882a1bdc0b28f41091a132c38188ef0dde23b2381c16100ba016c20f8895025a02d420988e6882b058437b84930c8e031c02e805b11c2229c37c8f41091a14dc0ad88d70996237c20a88d5111a02d409646f782ca058402d8f1f011e21620b2c0c702c201740b286f70e06238447b816710fa3bcc45a416582c2016c0b2870501122162382c161092614fc24bcf1710a105960b081650a7e124c32380c7108621947a0848d092d14fe02d8f08892f056c29b83cf092e218a29bc16100b6023c78884e4892f0f3c20f885482cb3254263816100b6059446c415b85723ada063c16100b614fc438815b11b2031c0b2c089092d031e438853f02b623640638f1f11f21b542f78c9482b7058429f80c70a6e3c7c02e81650e0a056c438853f073e0e6c456849d1e81059629b82b302c20d8c190816490e33c6429b80c70a7e19cc0b0805d10e2056406481570d7a0c7c77e487190e2031c29f839f073621cc24e83d10bbe087445084af1cba38cc1078d4490e721c4063853f07360f4437e842d116521c6063853f073e0e6c0b38f41093a23ac21688df0dfa0f4229bc0c70a7e0e6c29b88731dce21c44558f151e33131c64a4f158a6e14fc4398ee710e2031c0b0889111d60d8417b88bc91d70e6c455c70507a121ce29f887311d6108443a48739156106443948ab8a6e05a42638431083a3254477870111ad14de29f8161073e01741cd8537093205647a088ab115a107443645378a6e0594063853f02c20e7c1cd8f13093a3d04456886d07a21c4c21888b29e27017418f80d302ad14de063853f0ce605841cf805d073621c40ac885b0932034c29b8efd8bde1c7a29bc64b00460e6c64a84951e6a1814206837f0a6e0f4244fc8910da62272438c87111b23c4c43a4871913e3c54438489f82d23bf242cc49710a1059629f8161073e0e6c64a8627093a3d0445686d3116d032e190870506c5031e29f816100b6023c42b8859018e059441e40c7914a031c42c853f02c2032c44f48a582c201740ac8f411e79059602d8161011e01740b28f3d063e055c069841d10a9032e159802b016a0392063c05b02c23d2a015c02b003a008c1cd80cb018d227e29f805b02c2023c42b8673073e11c44298459098a394a42cc53f00b60584047885710a21bac24b8f1902d2216c41e884101922164072453f82c2016c29f8f471e5a3d1c4528f41113e325429f867302c2017402d84cb111a04b442883cf11b63ba424688d70842) (ReplayFast.packedGroup 6 0x9ae01f826a9cab3a8421e8e5501e13aa63a688369d2b3a8421e80f51cab00543cd4e4f813203d2719c09d01f538461e18e058a5216ba070c43f1029037e06f80e10529141e28385258a4a13ca6f9c063000201ea6d3c5510406076a423c66d064e0b2a415c2071bd520a60a28813104b003403c48238a9a081c2ce481f8a3a0dfa40bc5510406169603d800f03b10f8e2d283e2902b00cc6d3468f878a1a3a360c3c50d81204e02b8f389003016c76741d780b2075a0eec05903b9147e320851e8a43190429045238c82148a0efc05903bd076e02c81da8fd7016475c464f8c7a193a358c63f0d611ace31f86b28d5f18fc357437786ce0dda077c05701dd03d602b80f481e7015c07940f180ae03c203ec05500f90986126826084c709341314267849a099a03bc05500ed01fe02a807e80f3015403c47e986163a52032c05300c9199e12a86668fcb0f0c75747b9878a211a3d3c7b90f4d1e163dc87848e9b207c3a647b1903e1faa397c7b10e5d1ebe3d887ae8f071ec43c147738f621dca3b0c7b10ec11d563d887548e971ec43a5479f904a1e7a00cc82500311f864158812813720ac04d47c7905620a23e2c82b0fd11eb63f287ac8e53205c394479b90461e6a392c8230e491f0e41188008f83208c3f045fd902a17f21cac7c507291e7e3e183948f3b1f1c1ca479b8f820e5213bc79f04ed1d363ce82768e4f1e6c13b409b8e9a026a00cc72700311cbe39780188e571cac00c47298e520062392c725003137ae1d980551d51056e322815a8a6f0f9429b421f8c8e087a354c05d0d5103f602e80fc81f3017407c40ff80ba03fa080c05d02011b0e32386c2859f095416746cb8c8e1b2a362c6470d8903ee02e80fa80e7016c039407580b601d2036c05b00d91b2632386c884e3094c13841d38c92074a298c6490a61067612b819c80df016c03744098c961022205c64b0815103e325840e9bc3016c76a4da780a60264794426b852a038413580ba9b1b010c4084d7980860fd428d83709a8b0f0c1d148fb888e23ea39cc7390e8934fe1f4836a977f141430b48078fca201a5dec5050a26185a482c6ad0b391ce6412873900c5240e02d80811dbd24061e28443099e126a47fc6310d4123f626b83d6836f19f423041af836e00840d748fb888a185a47cc3590ae123de396875e8f4309dc3dc87a090cf1c7c43387208eb320943ac48f582e21f5e77787d691e3194439148ef904a1ce2476cbbd177e0a52475c4cb07a523a6268843091cf110c23948e58cd609ba456c4dd1159238e33e856e91c3134c1ec48d7863e235c0ae42cd84aa0c9416648df8982118246cc2bf1bd1235e13f835c91ab19dc33e8d58919719dc33e8e04916f0cd411847ef903e1fba3c6c7b10f1922d61ee86169027204c2fe48b38a2a06ca3e4c7c914a922be01c810b013a0302456c5df07b122ae22e88a990aa1f323fbc7f7104a1f323a7c8250e9d229e145835c914b0fd41f7887e9147032476b48a187ee226244fc04306d922762ef83d0913301041b8489587de221a448c0db01551efe40f87be911f176c1e8440d8932192c069840c911b10bc0b54751902e1d42165c2550595222e0b587578eae208c3b24429888610a23b6c7b10ed90fc61fc83f1110f21fc1d148818c963c8a43fc5610abe185a43ec33502dd21ee3fa856e90eb01741d1487380b63b7a347c4d50d1d1b06360849c90e313641e9486d84062562434c6b90b61219e31486a68ccf199c1654863894e118242fc7790fe90e361c683891d55201626983d28f5720143d547418f621d0242dc4cf08863b8242cc25b01ae02ea3b5c8050ed5215e3c4823090ab20943eb4853896e1182428c64b0819213e221849c908f110c35c8846909b110c423c4cd093920ce31986a0906300f4408c51506d91ff602e809d0d511f26542806913511e963258647093d1e66325864709311d76402875c8d1f1ae424e46878d0e1a3c30b47138e26018a3cbc4f507d20dba3c5c67d0ade3a6c03243598dee1f721a6c34d06b20a5238bc25904ae00ba389ce9b0add1c3625b84c51c011c163f2878a8e0701041fb836a8def1f943fe46c780860dba32ac2b701d1189e1cc839d093514fe2d285a1074514de067840a8593191c193879884df191c36341a984aa0ba4138826f059200fc0d4809d005d031e02e8255018d12561f9861688b3143c2c041a5832a0692218c5ef07a110a62678474884713d41b841818f920e520bdc01d1e05058e3a087b10fa5031e19282c8805300a418d80c702c605ec0c48183031a2244434888b03023254211870108622252211c88111220e7c02e839b093a227423e8e4f1b560afc719418191321b340c0889f056a029e190835e8053031c0b1818d073e060c23a8189003a00a41aa834f192a224444c879710d222540b2862d0c5e02f4447888708b2029c6bc41658c8a19520b1c0c702c6059220ac03300c505964328165192a215c0d586d3056a219c19088e306bd0bbe15f888a8357218c372885683031e5c44a4165818e0d5418d83a100b62194427884102ea060416c884d108e07d40fd81ab0b021c4c0b288628303210c1aa8163073e01741cd8da71a7e05940a288631c9e1c0424e416582c6215c42081811e49058e0c38840818f0e841cd81631e8a0bbc0b28717018e087418e82fb8436))) (q (q (ReplayFast.packedGroup 6 0x29c416c8a3294e3095451748f184aa094c848468d8d1a23c2537ca6f150a29d416a8a7c94df29bc53b82d914e129be16b82db14dd426608d83f70082030284bc3ad00f53c8e12982591e45425609090938d2a11e2848c12106aa1a5418348299d421d0c1db8828a08f012c5f74abb8eba1cf40314a138cb2411c34087c78f8e20d2507ca131576282c2168a0e957710cc2178aba9427106420f84211425423e1d6807ca11b012c1d9807e9faf187c7eb508b8e6620ba844ceff1019421e3d18826a10b192432385aaa107012c6445081809a0dfa83fc03f017541f60288716a0f708c48028dea9efb3df483cce9f102522761df889c8847019439f873d0f02117437b83e9084541de1f6906aa0eb15341d5879aa0e717241e650718ace1e6a211c4230ad941be2de856ea0db2094078506b882a41a63ed845ca0cf10dc1d4879e9fd301647f450658d5a1222039c12903ce01ca831c1090d514186227814f0935417e21e8f16a0bb0fb4784505b8f5e1f7a82cc7610fbd415e0b183cca0ab15440ee46018d921b0c13d860102c9414e22780fc8ccb198c33283a2a0a30c5c357504f8036009c0da504d823e11ca825c4d907ad412632f82c2a08f1964357453f8a7e1b12822c5590b09410e0428072a0830eec1b4836b0a6640fe00d837ea07b179c1e84863886e218a81dc44320730f141d15037806a018a81ac00100c53a5e35c8e96a067078c03a46cb865a1b2a43dc79b10f5200601d88008c4f0e643138499065a1b127e9cfd31c6540c67c180fa8b070e742c1502f821240b62248472a0570e742394f21899a3c82814c039024a01d224ac3fb0929408e2f4803d03d6143c8115027889e40960858e32a04701d41b8846f0b11408615d901f889203fa790c3c51e41407621e845ca0370e543c0845aa033040c0a78e329eeb16242c186631ee9405e28788a080c3014c0ca8060a02b143c79c4fc19e1210dc7e050138d22136c23a839d0b0140462ae855b07ea0fbc30b4019832a0062807c137093940360408edc8e5f026421e872ea01704e403c47738ee61ffa04dc09b0e4d40264548464a00f10f43cf50058e861e1a801c4cd08e9400610187430ef23b0c0078fde9fff0f041bf4ffd8e863faa7fdc44f02b9369e1d98da69ff315642d84ff78e9606027fac3ef08153fce7b584869edb0ec47b64ff18dee1e727f7c44d07453fb62a8879a9fd7012c1d980789fd315443cf4fe79db60daa7f2c48707fe0df27f1c20700f93f861018fdf8aa207627eec0ff0cce03ea761c3b91d853f6e089806e9fb319d426084649faf0a743274fd5841e37aa7d4c47508e618cc33186168cdb02647d443278cda0c9c3624fd3864a03fa760c20f1d823b527e8c1eb1d953f3e09b816c9f9b0f741fe4fcb81d6158a7e4c20f1e293f1e0a084a91f313f1622984510a053f0e42a8f309f831e041ca4fbf9e623e347dec74b0fbd3e561078ed51d3a37aa7b0c7591ec113be7ca807c83830704277819c9f77034c2074eb58a9a3ad27dcc3b50f353ede05587558eaa1f7a7dac41702d91b1e28a86c687cb0f944284f3189523cc27d9c137093d3ec60878faf813a03fa7d6c3a301fe19bc1654fab888611c27d4c13b1f4f10fc0784fa58aa6076278cc43d027203c43ab816c8eeb10f409c8f1901e1071e39a8775038d3e8e43f8f069f4315440ee8ead00c922461f688909f3f3a7403e4f9d826e01e27cdc141095e3e667c68f9782da3e563b587469f1b0edc7c64f9381163e4607189069f1f02640554f8d828201e27c5c04b076604e439cc73900f13e2604a810087f31a5c1fc84769f0f1564783c05d1e0d3e161e083a29f0711dc07f8667864a199a04fc09f0c2d3cfe28c8f3e894f129c22d4d458ab235123a9c7530e793e063a8875a9eff051440a4f7d876e051403e4f7b817618ec05e4f7989b611d27bbc55d1eeb156c30b4f73817602f431d8ee49ee318e413a4f6f8ce6116a76ac553032a3b527b6c5530f3d3dae3cf87e29ecb0edc7b24f698c2e149c279409f813e0f9a0d8c02d03613d9e22886169e7f15640f28f3e9ecb051403c4f638e6e1d0c7a14f618fc6121a7afc6910b01169639f87370e5a1d0c2d24f5d801e01ea7adc035032a018c75687ea9eb33d0c7abc7451eab23bc0324f538a1e3b4a7a8c0811e9f07ac7684f4d808614641b84f4b9e6a07d27a3c7230e423d1633086ca8a1b0c9c33686ca8a0714342814f43840637aa3f8c3990b0509de3f882769e6b010c79a4f4187ba102a79fc5d70b053cf60408ed09e771d741ca4f398ab217442c14f358a320db2798c43708b93c2621b8f089e5b1d040314f2b8e6e018a794c5110b051a8e31986a29e4b17a428785829e4700e40604f218d72126278fc0cd01a200ba78cc75d0e8e01e278bc09901e13c5603f8e9d03b13c4e41881f69e2306540ec4f0f8a520dea784c4a308b93c1e1e28ebe8d1f0e743474efd8cea171c2b74ef384063bbc3a2807a9ddf1dec02a855104061e7c00b81d88e5f15440ca872f0301369e1018ec11b4d3bae27a8ed29dc33b840ec4ee98faa1172773c7550ffd3b863c181809dbf00f403745078336141a76bc1031c653b5610781d89d9f14741ff837683330664017483b887a03ca3d3c7a710753ae61c984608a37142c28d86169d6f113c3474eaf8d721c7a755c3ed08b9) (ReplayFast.packedGroup 6 0x1dcc2b848af82e21f5c232487b8a9a16f443d47af8f5e1ffa17fc8af0216112481482ff1f05096e12d80aea38b032405086a8a3871f5485f51118a9a1f3440190cd0b3a1aac88851c1822646fe2248476a37b04ec21f8486a37702d43c4507f813a043483f51b9822646de22480fc9fe710dc2548ff2a32b015c8ca5183889e460a8dacfa9074546ce08a80fca36308142cd51af863e0d7289dc10b227546b625490bf0fae21f28d5c7c30fe93ec62248fb0a3530ce40b741b1803e06c28d3c135230604c28d2c43d08c116161ce8584a34710f421b8c42a3430eac1d38caca33f0e9c1d48ca8a33b1a742c4519b98be12f462b511b83d2446a7d2c1951f4946662c0839d08e1465e1d49195887e1e6a7dcc4370aa63ee28c9c43f027603ca8c8c25904aa03fa8c7c3ab185d46361f490a8a3170274086803f04da03027b3c4531ecd435625990d48b0f0e742c351898f9a435a8c3c08707a9461682b8062a30702740804ee58c723b928b5c9830b22262a895c64b01a60a52870c69d024210a2482c3b5120906be13681ae8b2f0e2c2cb43438da60d0a030c03500c1395602b8e549be70eb46f94f9f841e3e7a7bfc43f1efd369e0258da69edb01647b648238b7a208a3c5c0530f153bd614e8ef4a1a710f487046bd89aa1af21c7c017071d13c6278916aa12b0c5489550498c3e434a77cc4db21293ade18a9048905f053c75b42f385e63be217ac2f5105d056e384815aa30300f41b545078abe141a29bc64b0a6d45fe2a981dca2fb083c0a08f9ea2f703240ae4ec9810e3b228bcc3bd09a63b228bbc449021211d28bac33f046145ce2de859aa2e31fd42b8516f886e121a8b6c137020145ae33785629e3716542444597886e12942c7859721ae3c6c2444efb9df616aa8b4c443099e11ca8b3c4bd07991da63a88768a2cb12fc22e5163807a01d23fec10f0ff944de01a872d226d45862238502a2bf112408a8476a2bb053c227810701f5456e00687670e9e02aa8acc4af08060ebc24342b9857205928abd0fd22ab058c0325153898a43da7bec2071ef942ee1d585bb0a9a42ea8a8c4c50799205e3e587430f9a1dec40b514f8ede1df2812c43708c1223e1df888e9f07049404e84491f0640928a6c5f322970eec1ea488790aa02d422e83930ad9119e1f78467110d452627a8eb4a28f0d9c21b83af0f35451627a8368a033113c80c50e982820edc254843721d1450e1de83d690e7020c439514189960f4289fc48506ee16442b6513d87ba1022897c4371f713e662f18ea4977f21fc1d18453177d1e9e0a08f988b671e9c35745ad8b660e642d64ef5a25e3bd47eb513b813a03e20ccc04f033137e66c781451bf11a0632d8680a2531894132451f837a164c28f43a1862a44a217dc3a107360bec10e51399d36019289bc73f00c544d67568fdea26719fc84382c0a26313441e8512f8c3e098a417c2a90f6b18d4772478f8e160ad424b4733824244b2358c32b0d91196632c86b086470c8c2d8472f806e1cba1a1c65906221e3c3c88733108a1ed441786b1068612a434041db8ef23a840ed81d70726004c07a4f9f87723e7c76a50ed877243b274cce99034d3c9e1e687cd0f9623bc3a18df281e310f40788f2700c944b634a8474a257197c35851298cbe11f43585127808e01243a65125855e09c2891c2af0c5e3b9217fc2ff08ed448615f806305c21eae3d5873ca23f178c8254ef98c7602e477c434b86961c6a88ec5e30b610e7e1cf84d908e5446e34e85848e03004403d40a7856a1c0405346bd8d7a054c24e50e9a1d2121a3f3c74b0fcd44660a288131d3e423288bc2f706c1445625583cca22701f48028230a223128424e510f845e0a7c118510d825243ea885c11300e944260ca87eaa20f1a6c30b510588860ef4265849ca207042c76c4805877a201287dc03b21f54406041806ea1ff020c76e50fd897e0f3287dc1ed00e943e615b81d4a1ef036c0b650f58aa606542cd90eb03b143b6876807aa1e7007c07f4e9580ae0afc2a98e94a1e322a423050ef808e04f403c50ed8e92201c2ce50eb8f062022438c3bb10e143a63f3874b00f1439e76a8ead08293b3612f89889483081c76680648723100c520438f871e00541c890e1057e43963af90e38e5a0772870c2bf01e901de09c816f0ece1d943ac874300fa01dc1c4800d01e1437e050814b01f543763ed8064a1b7080c03d50d9a0ae105286bc4a521ab0ea41e650d3853a099a868c67d0a9a1c4a05bc2ad016e039a867c1bb0a43139c29050cd875616ec1e650cb8bce0f52472c559207623941d150c9906e1ac2863c51103e23ce2862c0570aa20afc1ca879d0eba1cb407a801320a9430e0428800a18310f407850bf895210dc0db50bd8b92154485dc3cd0fee15b27f2c4370f821d0c2548f8d028201147f2509d867e427285cc50f06d142de1c490b588c242ce79687dea163021c1ec43e781460f9a834d06900c542be31983fca15b14640d750ab8d261622854d06900c9429e01a8f2ca05b044c81650a590521cda851c5f30a9142865248a4f05aa290a84fc03d06e142762638170a137097c4e94fb38d563eca787c3c31e1d4246145827b01d12aee0d082e2950b0cb43644a75825201d2153c63d054e03143a64a7187962582456c087115928ce04c8033157603d2516c253145a)) (q (ReplayFast.packedGroup 6 0x3fec8c84b77960a2bcc7a98b5505060a1c12a825915da1124080813702ba2ddc81c8b3924b7105492d873ca0730a0c1428279050e0eb481c8b4116a2083c03e874724b71dac8a95039875a105439b874300fa2cbc1078afe9a8b083c2a985a496ef112402e855920712d5692d870304aa096459d8b5516e62db41d6805d0892040409b80650e6e1d0c7f5807d16ee083c6a28b7ca4b70a0c143825504b24ae48c98b3b16e62db479a8b71006a018c39f872d1daa2df42ac8f0702ba3c9492d80f89ffb3ff439b52b9a3262d5295bc25704a614640da4a559f1a01e452a8b22a56b04949544ecd8cfa3b32459c25704a622ca959c25f057e25ea958c4bf0eca1f540b6842b08b94abe08992a69e470494791449385aa124c3f44a55826e113c0804a4794aa0b645234ba5841e2e92956c115254d1a0623592a68587188c34042658c46196c3db87b30f261e8c13282c3014a03b409652ab931e260416a899ea55303a405d52a788924642952c06913e54a8e2e18b2ea5433a8486942ad817a0ab4060529f9eea1a5c2c4529d9d36487a914d229193530d68eb8c348017002c0089074a53714d438d52998eca05b294bc7f50faa15b43cb845ca393027416391c8a52b19cc38952938342487a948c7db08c94a3e1c18c54a327010478141af83a214540d7406d807201b279dc43f1e76464a946c3e923014a2e0f285190bd6162290dc2c724354a2625f90d88493078412451998d224662943c38318d145862229160a50b17c428790aaa50702640305263827619b421f92628f5f097c33b87aea5030fa41b4527f8bd6139293ec2bb0201038609d80e0a33b07a4287919ca4f70aec09b8f88a28b105439d8751006a097c93680b100260fa48a28e98a4f302748e45277857e49a291dc43d11bd48c633a92308f5f48ec3d785728e5f016439752758cfa1192939cfb90faa4092754c63504e90cce1998ea8947f097c15f8a3e9ec310fc7b08f16968710545a1873ca3ef01648fb527189920f32937ce550fa949b601b926b84be02a2934c19522fd454647787cd22a1439621f82bf032a154c8728e4ea4cf097c0d34e9984be3a64031406d83ce01b2077c8f701dd2d0e3c0905c96832d0c5a08294a4cb1ab456052638eb21f8c24451d9880647627b9c0c91ee5498604c80eea40b1a5490251078d16441a8e2c115238929c6538896285670acc072525f81de03cc00981cb872607720d8c1cb0361403e7fd80fe839f1aac80741cb839e072c14a525d829a0b14909482582722094860525b83d204d292cc28f04fa039292bc1d30a8d495634884db23310fe609c807c813f0fe423b8689013d494e07a801303b9494626c90b08d3307a42c486991ee9460e15d9182a49f19e44314d1182763442926c403157b12b43568abca15707a4855524b87563572924c67908c9239e26588e6a2f3021c8bc42eb85d60302923c5e90fe141961dc843f028a41928cec5e9233949160a08fea97370c842d8421996b237ac5cd4217842e0862905c259241538ce0868e32a48713441ec41ad84a6095c0d6424986a60922920c1371fd5086610c82948ccf135c38f4497892e05943168476821f1ff47d88667021d48fe25083d8a2830ef48a0523d857e415400980eea47719dc19c82e2a3bb131462e46098bfe182432391dc849307442f8824884d7040c13552398a523c3c84085ab1df6102c307826ea46f0b240805235876e1e6a8f1c67523c548ce3c08462a23f021c88f52318a9a16e42b5522f89b211d2916c6470b59447e1df911ea4570e5c1ea5229886e3272135c09d04d5489e33b8712a3c716e48f15225829a3b5a0d7c1e1035d488e32286470e41485e2fa9222868b08441a246bb8be20f0c294921721021aec0e65223810e4862910c54d0b7615ba90fc54d0b7615b290ec20f0b4b169403152178be2485a90dcf670201486626e83d89ebb018c39f87370e5a1d0c7ae8fdea42f0f0c29487e50a8e42040278653052a1aee10c86bb0b59076e15f81db1e5523f626b889c91bf19d446f463f8bde23f22ccc63f0c821662902c449022a11d283fc26d20fd46fe26b8430821f043c8df4fab89963eaa8ffd1ff08153ed69028f2a882310447da50258952409290ac2bf03b5213e267884ea127049c8495213821246da908c6750e2546561d79194a41f1cfc4038f82a41b0cfc0b8419b833600ba905c253017d45d62e39174a413112408052078b1a1212838d07108c1480e1d5920288f3048423c5205876a4652360c4cf08861b02901c54d0b3548061ac8572a3ff0f7405e51fd8aa632028fdc67d0ae547e610291f78aa6065477051f59fd21f8a7f6c0591fd947ce37d821ea3e319f445748f5895223d485f488b8276222c33643b18a9a0ec43cd51ef81b605c28f6c3210d91416e82d82e2a3d719bc16751e9857e464a7dcc0591f71477e19a91dea3af015c8eb51e7894a3162801c44320050b7e15d82dea3cb19f48f1c54d0add47860928476a3bf08141184faf82163eba8eec6a70e35476e21b91588b6b1aac2da51d980ae10fc7b591bca3af10f483a51d58ef23f7a8e9c31f05ee0d728e8c6b9099a1c8271ac5510a9a38d272bc4bf1cad473e00290c0a39b04a40fb406d824601b28e5c5cb22e9472608680fea38f100c8de51b18aa23c42862c43d21893e0e2a991b08ee7) (ReplayFast.packedGroup 6 0x25dc4bc82c30f8e42520b3c4c90f0e1d0c3c488ef034e059c032908f16710d0e12b84c90f1223bc0d68225050a0a0c10d81a7078e023c13c8363068625aa264c7870e861e2447781a7167e37cc5ab4343834e06b419f806516a5095e0d68225034e0f1c04782850506086c4b9830512b207ec1438231045e07141a1869304ae472c25f84c9179e4ab40ab4257835a08941e38305034e023c1428283043625640fc825704a62cfc5ca8b5717162e5c2a883ad0de216944ba80310a7606ca349c305035a1bf419f8b9516ae1a4c5c546fd860a06b45ed8b6b17621a4e1d6881707990d0e1e381ad044a0c140d3808f050a0a0c10d825312ce25640fd82d303f2067c4b9910f046217641a143a78f2620da1a1c5f70d9a3bd44ba87070dfa1c444bb897912da188c1a18262860b069c0d68225078e295452383a7011e0e1c18285e512e50e1e1c3886c899308c40b38938870f08141038b5a860b06b4112828304f20d8c52888ef0f9a1cfc3968705074e291c1c38af304aa094c8e58bb117ba0eac7d28a6117461a740f7830487f3110c1d143a7878e06b40d38565070e0b4c52a8a47074e1b3434985d307f2162c3b78af3044a0954129808f12c6264c4c28973138207bc32d862316b219fc81b882711de21143e6905121aa270c35c8b6687f3089412a8253011e264c4c2897313820c4c32d8623040644ca1d3c76f070e2bcc0d683a7255a019439b874309922ec45c38b6b075a080c1fc44c98ede019447787cd148e2bcc26483cd075a2b721d3c5d1074e2bcc5238a5111de1f3453083a50ab2295470243a795e6291c52888ef0f9a29841d383ad16c129861e690fd09922f3a523c1ad0b962cd42db83870d26291c95181ac94a301943b7c387034e06b43b785b70b96170c5a98a5116a11dbe0d383c7035a29541418279050e0a145a0822514c20d8c5798b53067e0894047876f167129862f2828304f20a1c0d38285168229540d68225078e29841018b3894c3023c4b94a55835a0a141128283043529463498a478ab21162436cb6904062eb21c3c1ad034e08947a583c7035a069c5798a47070e08941428283011e086c4368b5e870f0f1c0d681a715e60894141827906ba0e1a523c225050609e41ae8ba7070f0cd4047895c836b012c78a41a784ae094c01e81a7070e07b428a81b4948b2864034893893433a748d84387878e06b411281a715f60e1c58d81290ff1210e101890c870f069c421838715e5210e01e8279050e094c12c812325510e1e0d68225078e0e1c3fcc0911dbd0e1e0d681a70ff207cc3e7804502222bfc5768ae51652065421e8099006e15442e48059097e00f4769929709ea1c941c390bc834f06b40d382251e261fe60d68225078e0244768476f840625aa0f8d005116d069e0d681a7044a0a0c13c835d161606b419a876f03e22bea3b7c1ad03e208941e3828504f207543b7850f13422a040348a508edf0894129809112a206844be41a7834e1dbc2a88b8a834f069c4188b8883e300f40f892b6834f069c3b7cf531729069e77581ad171a1724112828304f20d74523856f0ff61e043fc876f0aca1844303825504a629545c886a714de29145308b6f04be210c0098037034d29868818b7f10a710f44294a45807a09e4143825304b201a452292a916dd291612f8a4494ab4abc5bf8a6116de02644214a47835a172412a82530ce619f433b8a6f17222e5c9578b7f00ae2954034900317263bac2b687f50ff2465c3b780170012069c16d8a4694ab4abc5bf81ad0b9237845b780991dd6210e12f80370ada1fe43a8928d015d16161c98462835b2c14579858503591f3e02d803d0e2d06b656e81ad00ca1f3c09c81ad0e6e0eb43a18079008a1cf43b58283050e03b40ab805f078e095c12c808b108600bc8a9804115c91f3e1c18aed035a0eb402a825500ca1cdc39e88ef0e861dac3c087cd16522c3c52a804500221f3c09b903916363ec48a98ae4a07312fc86687e5165d1f3e12a82590f9e040458d8435097e41c487e4a5584aa096452a47cf84aa096490441ad8f9e2b5c0d690391ff62bb281ccaed02163c8e303861517330ff48c04b55832a297e01b9266943b079c09747cf95ae06b49578aec835b0eb409c81ad0f9e2d3421e8b5525611f3e09c83ad00aa2ca450e8099163612fc21e8775218200443ae8ea10f9e0e543ea90fd0ace118250ecae502720eb401c8b1b097e10f45aa87650faa05b422e80d707d2482a0d6c283050e03b40ab81ad15ad286e13c828704a6096450d41ad84f20a1c1298259143a3c8c0d68b73143700e495a41ad8272094c0d6893b10022e6412f8ba6835b04e450d81e3007607440d64a1b84a6286c0348ba715f6097c52f4a1b84a6286c585825f15f5287650e8f2382522f360f39162943b287415f8b0a94c30fdc7914a1d8272095449e8a1d00d229825bbc7cb219916165798b051ea6161456e813905060a1c0768157078e09540458aff127a0afc58581e9126d2d563a18ea1104916167a98b0515e62d545bb903924b62bb420a88ef0f9a1cf43c08137014a095412c8ffb020204d422781e9179a2d945b390250b0a435a5e6c435075a05045e684bf25121614230525b826e095412c8b39167a0504080844f169d40e681c8ad68b0b19cc2db8584a073496c5aa4ffb85060a1c12a825901f2)))) (q (q (ReplayFast.packedGroup 6 0x35746e881391c11030e0429143220643fc0ac80c312d224e44b6896712f20e841848fd68187021411283c7018626644c9897b0b2a3d147eb40c3837202148a1910321fe056411283c7049e0c4c06189b11286270c1d08837054e109c48c8edb1359030e189824f0372030c10ac65f039316540dec6af018b173c4078838818718f44a4898b1fae206439a80c3018a03a448f4143807202140a18fe71389050e04290c300da448c4c4824d0072440c7658de1044a43fc1e380a50be6452c4e083d507b20ef40ac8947028626e429e85350e0e26ec14d81bb037a25dc11a89a9061e138436686ff1392164432085cf0a4620341ba874d135e030c20741bd8402160c1234143810a0ef40ac89470be62704126822503921c1c119823b0a7225dc4d489bb061a0a6432081bd0b26147c3f987850f4208540a1813d028e364a0e4c6250536068413387950eee07227f3c4331fce2472801c08507a90c1618287de9feb02d42b945758aea0e8a7f8c08911d5298e0348a629fcb22cc78945038082140c1b64b77a0ea2dda7f1c4370762470a7e9c4a9238d3f3609b91529f63012c7cd4fad82822e127d4c3bd07a1132629384c89f0b036c7c7472f80961cba7bcc45308a22ef23f7c3e107be03fa291c5cf0a461fbc4064f45a112173a155c2ab0f693c361958f449e0313641e84ab18c3e3c347eb4aad86823c047eb46ef8da22ab43778ab09edb09f414780e88da31aac3684aa98db62aa2161c2d905853d761b391949e9705d48e94f3986ce3db2411c3b9104538162678e049e5b020c47041a7823a069a459c09d1fa51b0602188b287cb054c36040cf819e0f925c7c0cb171d2f260c28bc89e2701747d64ee180b23b82561c39d1f512a7e33483a28d632a7c3588ac29deb04148804ee9897642a2757c3f317793aae10791189d3f0fa47744e9b896e3aaa74ccfe521d21cdc81a4e558e861bc2702c44320992f761de83d497b70edc02a87430f3600447c64bd98b76480a5e9c4d119390ec61b383b0979f0ee409c8e550e6e018c00080050ee92aee3e68abb0f95287e09c8a1e97631f9400d8f02975b15347f88eb497573bec10d4b8980362e241b54ba7867e328a5d1c54d20dd2e861cc8580972f0eec8a583d30bea13825cac6130c060ff25c9c5b90a9a48425c8c3b91fc52e36020836a97173b7c1e9846b2301013600d804d1fea0daa5c4c37b15a342047a04acf8bde4862559c6ef155a2abe3778ace8da31b4455686ef155d1b4636b86df0da22aca567c6e915a11bbe37786db159d2abe36b86cf155d2b3e3738ace95531b3c36c8aa8970f0a1c30a840a970b12bc87b42ff87ee0bfa5bfc14520be3a7c7f54b6f9e623efc3ef80011e592dae22991c88eaf04ec8a987570cd92da606d8ef10829049e093915e96cf1a447bc4b61a5421f525afc4f5213d15fe84f91630afe11da5acc3e91edd2d5e7758eb296a7080c7ae4b518baa0f425a0c3dd06f92cfe8d390529673113c02e8f8495a73a740ef445da51a117255dc7590e862092540d011074529860328e9b23c529560918ed894a30c140c04a478a9a16f447148eb877a23aa515c14f20c525562f1914a91bf006c1b548a589ea4a0244ec4d51d5d21b602d918110d3229481d48279dd642f23f5c0650e7e1cf437b87811dfa0e4c46f47c7810620123c1c4d111391dbe0428f988ec3080c77e91bb22e91c462e183ab07991c1e515806912a91bf608890fa8de304e47f5469380ca1cfc39e86f70f020bae75c8570824f049c04e82eb1f6118ae3168fcc8b070ad4315871502c913262ad84f28923124424583a286c71304906403b807640ca1a1c62d02c90c163b0878324a50be602181d111650b8600d8f1c857b001c3f541ad889e095412c81ac853f0f14434425783ca0744856424582124a9a10cc5592075069e12a825303ce069a0c2cb29030a3c0a0e3c09921a506160c28adc834f0d441814185834e071c594804101961844141825504a608641008aff0406083c2878b050bd207a41a89247215609142c18f3906061b145be8173020e06145c2849d1efe2f4a10cc21915fd088e47790368433010c01e803100360f1c142828304f2094c111850f0fca3ce40f4806303aa023410d8737129a259c4b7874303420862111c043007a00c4141828504460eb41e3827904a6143c12b81d5011a25344b3896f0b4a06842a98ba084af07a4792854b0b49071e01e8ad6835b053c08041a78082010c01e803100360f1c1258ad716522b7457d8ad315ca2c2c12f80630e7e1cdc3b8872d0f5a1d0c0d38559035a08942eb8aff032a3a640d184f50b0219cc89082e115762bb415e829f1e0e2c8c3f28b0f1bd63fac0dc8147038d06b6129808d03ea256a0d3cadd165e3b5457f416784aa094c95940cb834e06b4142828304f20a1c06581671672080c5a0416795ba06b418280cb04062eac2e483ad1716454403240cb835a08940d383c7011e094c14282830436259c182895903f607e4169819f019616dc2e585c90b862e545ed8bd91dea25d4262896d0e2a1bfc4b585ad045a14e44a640cb834e06b41128305078e023c1428283043625640fc819f03f60b4c129896712e6095c1a186cd019625b43888ef512e9032e26482d3035a08940d383c7011e256412a896904a6259c13c84bf0966059c4b582f90196) (q (ReplayFast.packedGroup 6 0x65447b9054828701fc01780f30cfa19dc87f8039010a3f440368de1220603148618da31b9a36642fa92431b8e344c0ca83b702820f541df83bb1b9603546dc40f3a1fe00e40428fd100da3784881802f00fe0314861814301e6372433c81bd1bad03ce01c80851fa23784881802f00fe43fc0368ecb018a430c0a181c103a608540ca81d701e6355409c83b3009606843b78e868343154c7e440f3857e021433c843d034203cc3af872d24d208ca0d0c1390341075e0e0808500b608d40eb81391aaa19e40d0c0851ab606846af4235857e10d421e8e6b018647ac1ea85f50bc608e41208e891d0e0ce46aa820f1535075e10a8195057e021402d80f30ebe1cb493481d703ba08042a582351cd63a0474380c30bc616c424583d6846b021433c823387aa17d42f18e92842b430c0428e211c4e19e40d08e2c83a701fc01c80851fa23784881802f21fe01b406290c30286070423d813b23d210fc3ac87e322b2074c5cb8e1883a712bc8f487590fc61d7c396843f02760afc0ca926903ae0774100838b0a9615542ab91bd0912190c20086ab03a6447474341d38cf219ec82888350fc22f5c4aa8bc2838302147218679037a39320a1cc8107760ef41df8143002606546cd8e2b1a6238647558e2682870ef40e081c9028604e46ad41c99b9e050468a41c187760efc1d281c11b76375468a80d58aa603520e0c3bd077e0afc0a18e811c4e3a346ad883b11ee3b520a1c2bf07760efc1d291e90ebe1d6439687e322fe3a1c7e98e74818b430c04280c51bbe36546f481431c06065433c8e0d0bea490c70381c1074a0efc1dd8e0b1a4637fc2a9804b041e051478a41c18bea10f40ca83d70942070441d875f0eb21cb43f1926903ba382c1c58955090e100c6ff41c1828a348a062d0c3010a19f44658de71bba36442fa92430aa2065415f8e0103ba10fc3bf875d01e60514690407f805e00e404291031bc201b47e890ff193e07046f18df71b1e10f433a8ca30bea490c06283d5074a0efc1dd8dfb1a3a37d479c804b041e1d1403f41c1810a01b42f981c117ba32720e0c0851bc201b40e48039220600bc7e88c9f038238dc2a885f3229639841b384af075e47620e4c08500da00e40178fd1193e19d465185f52296021403680391fa2327c6f09103005e070421e8675194617d49218c9d0276325c1b383af22b21f8c7f48c76838302146d98d9f0be6452c33a80590aa236c465183672486327420183af1fe6050468741bd8bea0f520dcc48f1f7506d642a80b505d506862fa92428287327c46c8d9481ab083c0da40c59bf23472061c3bb074500be042910300723b2c6f0806d1fa2430c11290ff014a016c0a186a51d621b342fa802f018a03543538661018626fc4e186650e120ef44d8899302b2250c23e9123193a0b544c240c3844a1a9436680d50d4e17d40d08233018503563188629037a26544db82990371030e35286610cae030c185830d12d1030e36683c70382035406189c6838307040e489750a7225c20e0c9c70a7226f20d0c32f0d4a17d41128247034206f435380c3130e19943da827d04f63b120dec6290c6a261a0d0c6a50d9a0a640d086a70c6218a44ca89b703731fa416a8eed2251068614c82010d4a1b3432b81a106161fa416a87b70f66327c3c987a32252098416081951fbe15443bc91708343030c4ca40d58b2206f2062c02f065e02146f0806d00723f4435285f50d9a440c75890c3044a0f1c052805b0c9a031412381b9038203544a78fd71042206c40787910b9e41242c581a1132218c48a586a70c1a495a0e0c0a51d6206e415181c106160c444bd89990c6a198435341c18d4a1b341e381c1042a1a9c30286190c06193c410880f0b9e162c2b181d307ae0e8c268845483a7162c1de83bb1e1a074c8b54215878e183432b86610cca262c1df83bb037a074c2c8898283831ed413e827b1d8a0f520dcc6a50d9a264c06a89850c6a1ed4353827d04f63b1433240d585460352062c02f054602146f0806d00723f4435285f50d9a440c75890c3044a029415580c51326261406ac61f09250316861808500da0aac01c8ecb046600bc6f08fd10d4a17d436691031d6208941e380a501aa0a8c06281b915620b544cc859512d106e64b38595131503162e7880d10163bfc422864f1fae17e44b39051131500be0428de100da00e47e886a50bea1b3476590c3044a0f1c017823304760aac4b589a512fa03144d38fd71042203c2e785951356035637c83d8818b1a94061c70907b100be0428de100da00e47e886a50bea440c7588ecb21860f1c061802f052e0a9414d87b5130e1c2c4be40c38d4a1b34112895112a6253c37d823512ae253418a8214805f02146f0806d00723f4435285f50d9a440c758806f2186089487f83c700b6030c4d2898d048e03144d381b910322084422880f005e173c37c832b0b16450c7a3402f934a1b341e389ab0e420c5432f84d1037a16444d181c1212a00bc4ce848302b224fa017c537005e0de406a840e83733f5c327897d0c3a02e44cd40c5934a1a9436683c70dea1c244d5914307ae267c43383bf077618340ac81d3127e268c1d085910189030e0428de100da00e47e886a50bea1b348818eb11d96430c87f86fb046a1c3c17a870b06ae450c1eb83bf02b2030c4df8945138e25d44d9859508fa) (ReplayFast.packedGroup 6 0x1ac303861501ce0ef48a083d507a22c6c1fe808709a20fb420a836915e62cd439e850f0f023f6459440e7850e09e40738ae515ba0a0c5918b87076e09145878403035a057c57681451ec210bc4f5424580d60eec8a583d106fa021c250804515e6036c3d341ad96462b9456e804b080606b457980db1f3506b65c38b2315ca184430382830c2a021c90b82451d7a2cd41378b1b07fa2cbc1f686ad1571069e33a869281972c140658523162a059c17c81a7030a018c39e8781035a091412a825316362c8c21b84a5048242d459a86730cfa0d6c5858107060d148e0658b15160a059c17c81a704a60964031873b0ea215142918b1b21322bb457d8b0b15ca026412f8557815e10ac054454582ce0be40d380630e7e1bdc2a28351030a09541298b1b11e2048459a83070b8a19cc1448afe8a8b0d440b382f9034e018c39e878104aa094c2a28673060e04645768ae50aab10f474d454582ce0be40d380630e7a1e044298aec8a47059c17c81a7030a2bb4585843d0cfa0f5e25b90b483db1ae443340cb81962c520d3c03515f5014602881ec82cf151456b81670f9e0a14143805082cf069c03583d70aaa078c0f3852322962ea45e28b9d1932286c9578b7902ce2e022aac03d0aa90f5e01e83d70aab3b2c291c08516290f5e22b81a70c22181c141828703c6079c0f586a70a4602140348c9916c62e3c5e48ffb0cfa2e040ab83d68a47184422b86070d4e01ac12a825322962ea464c8b9d179219f44c4899704be0afc5bc91031701069e03586110c0e094c0408f51034e240c291900d22962f243538bc516f232647668b9c8a8b181c30a80cb15ae02044818edd1731148e040880089271b445598ab682cb44dc76a406b80d6148c58a406b80d605941d2c2f915f505962a281850aaa40dc47787cd219a16dc01a854d0e2601ac24986110c0e0a0c13c85f10d8a059459a86e50da60e9412189c68aab2b5c03580cb01023b744818f228a8b124c59745238be601aa27fc4a922dd0c4648291ab23c501ae582806b0bde0c421cdc11d01063b7a188cadd00d6179c24985b706222cbc59a8b2915fe095412990010fea1e1c8f1823122ea2c6c197833715e62c2c09083070ce60a221c3c1f912b10c461c38bb9174a2d720f6c39b0e2d01ae142806b04f236340ea400b875615343fa87c30b321ffc3c68743040e208c761807d0462443c188800b0902449c32e90c880d7124c58a806b160a2cbc56e84ff0fea1cdc0f6841515ad13fe0c2900115fd07b611a8184822f433c081c4e70fda1f1427f406b962a032c24981850aca17dc2db8b0500d6094c12c909915c901ae0c280cb02062df48c78b7b0a9a01ac08b8b3b0f162dd42aa86732272488208bc18501960954129811716ea0d542aa83030ce607b49108b7316e21fd43bc9108822f06142a68b7b0aca184430382d30cfa238c35387f5030a225c44d91d720ea2db421a919080d706142a68b7b0aca032c3088607022e2cec082811d16da1a9c5ba8057087a19f4471887b0ff622fc3c0806b1a7e118a08bc18500ca23bc3e685228207032c142828304f20a1c08181170a8a04645e088ed168a12dc03281630e21151608b81030d822cbc0c280cb1616155433992210ffe1d042a28b4d206e2e7a2aac25504a60d541834545830a1bdc3e88523896e433208bc18516362cbc76984f5096e42ea081cb2f163606142a686110c0e159416986a70cfa238c3fa87430f16040c3608a2d03fe1f3c0228ec315b9040e0c285650196045c0818b3d23ae22fc36081fe8a3f10f420a873d0f023a6a0b4ceb302d2436a288ce9d212d13763bd8f10892f0d9c1d9872e892717742e885db179217642498b05166a130c56e81a115fd124e2ed8b148917047476f4487840626847a144838fca006c787856106d60db41ee8bbc86af37c41ab8dee88fb113c93c445580ea0222213c60b07f910062a8876087af04e4510437980660de21d2c6e50da62a621d0c6cf14250de620a875301610dd6387836086af12a42528dec865712ac3864315840625b2189c3b90a9a4872186c6450c921512184c1cd0a910bd632286470e310bae288854885ab03e40ab42b59492292c36c8a4c81f3403c07c42ab8cfa1a4a153c7310e4d0a9609c882925310a8e750876517090a6e2b083a2852f3f0c13ec141086e0eb425f87450f9a1f8c03e8f1b21f9099e2b39024849f1374218424d897219d48d242418cea218a11cd0cd0f9a02d411aceeb243d08ce221805b024a22841fb857f08e64784266866511fd0856339922083af05047cd915b1709074e94a8faa83830edc74c41bd9d463e32038c08300e106861d6881720e5050e3bd8fe9040a005c7ef40f382822e4206ac5f32161031633486c280ff4a74032406d856a125a017d0ff007202147e8806d1bc2440c017807f018a03cc33b867d028603540e981bd1c8e068471d41bd810a430c0de85f317b906f60de8e69034207020e9d0c3010a389470b81a18bea452a06ac14300ae01fc01780f30cfa19dc87f8039010a3f440368de122060314861836701aa074c92181d70aa20afc0d08e1f075e3cea0ebc0851bc200bc03f80f30cfa31f20d0c1bd032a354c09c83b3009606843b78e8283a72f740e040d58bea178c7238d591c4a3a2c0ca8139076603520e0ce471d0a38940dec2bf23d2))) (q (q (ReplayFast.packedGroup 6 0x26a62e2927092030f1402587430f7601ec7f58201026e16bc76789008963171425886f8934f00d42e584bd0df11a3e347829e934b143c22c8b5906d1268e2348458934310dc25290f121ad26762878c90933704140408ede86e3080c64142b18ab2174401e850f08b20dc431982b107f91cae4348e048e53012c39441ed853607b2394c7290e560e4c8714999806e1ca24cbcfe918e9265608e90fa932712fc41a46398c72427a00cc03700311ca604c8057032a0afc394875b1c9d22560258894932304e415f925e931b079c091916285370f1414d498b896e31f24c4c5e11d2d15ae2b58283850649d22b5c67d0ad606da0abc293051a055c3d248b3a2c222ca26ec4dd1e85261e04880be87e31d643bd925e824b0f14221879900b640ec09283f1205526162ac8f5e9307274c952890e92fb1de411ac7f5046925ee26290ba92f311ac84f4975866a47ba19cc943192a0ce4643449f9f2a2fa2067c101019e127a4b8c55112a5164e2c990fc89bb080c26e874492cf0fcc5b58bbc816302c48b149578272444a4aac01314bd254e33e803d23020db41f484f511f249d23fcc64302221fe24a8c4371fee49124a7c10b013a3f920f8c82b040e07c246cc77b11b125361028fde9293097c0564945806e3e124a1c335174d24fe1e290851d8e0e8a47bd05b204923b65fc910917d123a602b900691c732fc2e18c8c91b3442463e48cb875a22fe8aa83cc916b07a42c448b38d3a160244bc5c5112d229e4998ea91251227615d81011865225e25e91848fef1f2c86b45938fee164a3b9c5510ee5217e76a885f2441225683c8f6490f7044c051903090cf0fd4289909e90a70be433c84bd21e1211633e872090770e3c862483990063e0a41ac38318a520ce2f28f5e8ee71dcc5aa48218fb214963a880ac805b1a147ee83ef005a21fc30b8bbd0a492076324922c9037079c53a41eb83d640521f3c44507de0f9a40cc4431e41205e2e485c31c15144610785111da9203e04589249017083c84747f3828a0edc39c47ed8c6e22d23f0c43d102906a6092902900b6112405840d1a0b23c5a064d0d9071241aa058c09d00723ebc07d88b302ba193c06480d11ef606a405d40ad81620014056477580960ecc3ba80051f151f3e3278f7302b90b26193821905911f1634284748f6b3d5c378426385b6098a33fc54d0b9e15b2311c4030c4516360a0858c8c47012c874435d84fe229a131c62304c6422c33f431f85020a341ae42d5863e032416a475d90a2034c24e46518ca2185a313c39d0c4d1b9e09086e6848b1784122462d899a18b236fc6df0eb91ece1de88e88f470efc5a8404f8786013a3cac32123e51e4e2dd911084cb0b641324791878648e23c2c0331f691dde02c91f88ec300cc913475f806648423aec5b7155d182632286088ea70514619431d863a2e6a10fc32d043d098e14c82628e6b050439c473387660762298c7590ef648f20dfc1bf0a611cc614c8aac8bf712fc2fd472f823a440214dc44d05351bb613f8f368dbb041c0a790528db312f492446d78db21b7454986d7151d1b7636e86ed15311b6654a8a970db22a32393c3b7086e3bca390d1811da60fa427a920108c51c662de8a40801716f400592208e2f3dac244435f88de0d92158c3e107be3f7211dc2b104760d7a387c44308e91c361d491148e17121c63e453f953e14fa383c47501d51bfe1e78a0e85530aa4178835e8df720748d741c38b56070c2d8458d886e0eb402a84bf04fa419c2c7858d00fa1f9c24445fb875a2aec1e645018ab217442d541d984062d4c2a880070002076474e90da89fb13f42fd85008df30eb48c246f58ce63fd2373c4db22591b065b385e50d811b962e283ad09864612370d057206d1b4e031816320e51b3e47d910708e91b068b090128d5f1d0c2a6879b00223b0a2c3c8fb236913ce325864906f5111e8b0858684df179c1374027888a111c5de836907ea0e5c1ce88fb0a4e13cc013837e8d4f2b1c56486e7155519ee2eb90448a0f010c6bc85150a0e0dc432ec8fb1129193e13f827b02b9049e02083f7024d193609190fa853b0a74558456b872615aa253c4370cea129a138c63504e1190e0888bcc8c831994419463d87de0da2318c31f02b918be21b83b5203518b622187328c53044c0428ede8c4b044c76f461f810a23aa30ec44f01f518662a683ad041e169400380010a223f7a308c3bd2261182e75a87f50ffe1d0c3a090351d85181e0208ed71ef20db2302c11122c5112e1de844b074514be39b9036809f013c297837e8c07081487a45f9a41e018a2e7c2070b921fd43ff86f700161f0c3c687d1104608c437090cc8b2b022475e45938aa2238a2c8c3530e3515fe2ac85d72235159e7688a1d1dbd119e1fa8466857b0af403141b18cfa42d2050c0a10361151602a923484c7188c16d8262857318b415c45238c5e4492157c62f055e09ca1d2c67d24410be61d585bf22cd0a0e1f48b5e817f3b448e68ede817b02f405f826d026109be1dd83d084ab0eb41d58cd0848b0d6c44e41ad886e128c230415f81323c62073c54d07720602065c20f006a1692028cb05074a032c582816700d600d456e80e700821c0c781836b16362ca41f48051010e018c579873d16de1e045918fd9077a44c459a405180d60a14143914b00a20f52073cae502ce) (ReplayFast.packedGroup 6 0x32cc66180910b920cae26f832b13610c665e58d530cfe3a0a0ddcc8f198632cc0dd808f1b1a1c0c2e480e3123230445fa8c6d0b9200d421786f8809b1f940268f0e84ef0e0c65441bb9966172426f832b0d4d011e2de854d040e0ee430587191d86208c4158b91221e166c0dd90cf008e0c6413b46df815e1d5423140e78e96039a28cd1fb0f2e16120f2c22500a207946bc851913d63dd236ad193215e42e2368c5170b011abe28c8ee48cd7081410b8856818b0314361866b07451a9e04789b08ba3154c2e891088d2f080c7244671806a1be22e9c553041e3b542e8d0eb0b39140681b87db249d11de7bb8f68820f041c07e418788e2061c23b44458a0221d456543d788ae0f5a00cc05900310b56222887a82f305e416a429f80b60a7a2d8c64b0fd90b2616882c884a30eac3c9421b80aa1aba05ec03f0179026e128809a81cf0154073419185220a3410d881c82b7063c0ad81908aff20d46fe431d8306063423a41c3863a070a1abc7531a22347a0d5c1ab10c907061ff81c0865b0d5c2598e5685af263c4cf82d713690a7e02e829e845308a45298a29044e28f2114c32d045608a4512432d944608b451c42db844e248a135c32d05b5066601f805d013a0664135432d8d4e2aa456286d5154d0b6e16d8ca280af3cd402b41c38386086c2d84329865a0ca42d844938da2124c37786df0dc62ad216dca7315220b6c53f40579ea6015a280c67105950f5e25f919a8647211c19182ca859f12fc8f34057859e015c5d88ca4859f015c167850118cd0b3e1eb80570ab214042e882cf011a116428790170d2e1a741b48c2504ea325c23789b8859f015c2e885590afe325c22c850f202e1a5c34480f506d2309463c8275059e30f42378a3e8a030f0c1eb8565030a15642e885290a023bec2e980230fc9174e2ac85d1210a0e8c47291610ba50f5e1eb80571762319a4d2c201008a425a1ebcbb107ae015c6534999874610d44d243d79332015c01a90370e7a1e042e883d69333015c5f743d78ab226f46548f070ab230f422c843d0ce60f5a49fcca9105e32ba480c13914c6287a455c25f07da036c1bc43e58e7a1e043b587370f8205041db83e51e6121063b387650eb21d0c83647a9801a1ce2394c4bb01b6057a2ebc141222513fe208916e87cb104427f42e3894a10dc45590d6853f04cc42041eb81322d842aa41cb858e0c1a0e3cbdf180a2ffc6018c0917fa065401a80631d5a04120d6c43d20d1041615f81cb1465015e02b81eb0209015e0828f3f020a015c0f4901480af0e0c5f881c700ae01942ac81050bae11643398f8707061cf43c08cb3070606b46584259896a46a20e3c0570ab204142eb850f08b203d6224836d06d2007c2378fdc80af015c1c18c3e80af464c07a8259078a0e0c64c81050bae156402b893f0e6e1d0c75081c71bd60804287845906d20a7c7fc86610d45071e6a78d01038e34e207ac70301e9015e02b836719b6334c66f8ccf006e026415f81950e510b7601a80331ad903d62ac82e3207603d4095808b108103d62ac82e320760e0c64c8105044a01442eb83e5099e2b2c0a880f519b6334c66f8ccf19e6097c15f890111a2233c3d486f305b903d62ac8383193204142eb893f0e7e1cdc3968ea1120234046958d3901320afc0ca81cb01e924061d98900927f018c01a803318390b8e80b899884b30e0c64c893f070632641b3804b04b2012c1c18367112a0b8c70d92831b01225644a8829000a3caa4ccc38319320e0c606838306ce012c12c838319660e0c21f8145102a309a49fcccf1aa234e4680843f127d096666d8cef19a6337c21f899884a70964129828704f24aa24c0c76b1709041608283831ea62fc24bfc38318f51eae04a90208ea705043a942e39c7e36847bf8d72820b04141c18c8a820b25fc0828383006a15642e8850f202e11644198c270ce61a7465c8c99066e097c03187ab05c525fe1c18f3518d124fe15f8a32883b3d8c0314105a3260e0c6458a4b020a0e0c7ac8c7a820b0e0c0828cb085630a6c49f410594960e0c5208c8b14be0ac4082841d143a012c1d9805507060d9c86d87450032026461f441d80b617442ac83c514920e8a158d0c7250d041652f90c70ba215641c18f87250e1074082901503e60ac220ec0910a1e116484f8a2d0ff2038c26f863307ba326413a825f1302243c20e897e94bf0e0c6134a4d867e13040b74a4b87063032524c50f213e0f7c5164a4187062fc2516c50f08b242bc84f4a21806a3e2a50ec3831ae636845bf8e3e930b4a4420a46b58d7e1ad427045af975616ba41cc05d1f8a0e8a0f7c55903de3ca240cc61918f9142e30c8c74833712ac608412780ba027411280510086078413681270336142c827465389be24b2295c839042f23bc3bd82bc824f2dac24a918a821f0fdc093810e82a30f941ad922310321ee48e881510ca6085c895852b1311174e2e98984943710f40db4a13820e0b1c07e49eb87de3d322aec55d1fdd272615d91b6938f130c5524447888e11da4e2c099015d26ce26d89b2805b136c0848449205e11d4373802c938726fc0ee49c19f4226fe15d8f88937b129421b89a49377130c66649b984be24a24dbc3f71df126ce28785e9044a01441ad92551066488c80849afa0ce46224d6c4bf2309161633e85850f1526ae1fa85050cb9)) (q (ReplayFast.packedGroup 6 0x148c12b475594ce28e4034896a8ca316f452382070ffe1e3445b41f18b7a07c22c2c44f167d0d561aa86950dce136c38e864711f5153e25b87108a4f146c44f451980ca1cfc39e86f70f021462212c463084a1182219c0470829108633b86791cb10d5e2bb83a283770ea40dd434f91aa35221a3c3ad21ae10dc10d87ca868b011c031433380fa0cb6101820719c1011e39f80470e6d0cae219842111bd0c5e33a84150ebe1cf41c9923285af080c8d842a18406081c72240c987da12dc0644295841e3372138c34f068e0a52002c0f1000a1ea210bc5270ca10856032873d0f021e2c2c28393084a0b120ddc3ad2495063610383b90aa6085c2d287450f55062e04c8f7c828f3ff403240b180b602c2049c09303923242049c093007a051c0e481bb0316322c0c68d1b01223f6c6f08d0d0eae33f20c6c03d189e05040488fdb1bc2056407189b71211062e0e48c07028e137c0dd81c90126062c627832d0282024476f8ed1128205643278f4b0ff2440c07b8c87255609c416b418b828e024c0e481bb176a2ecc6f68e531a8212a40c58c9909be1fe46d4815912020d5a0c5c3b7095210dc85f818b0faa15345ed418b828210dc85f87d50fbe1d0c3e08bdb0eda3e34877807d0912153c0b7804920a20c5c19941478126072464a81bb1916051c4da8c8d0956136c08f8c0700aa037c64990cd0eaa1f3421a80b5042a11d20a3c1bb0392024c64581c116062c1c252843707520584603805501be324c2dd875516ee433400888610f9606340be818b0e862374458887900f6051c1508344838326d464540df8e964602049c1c917d6037c0dd89b10392024c4da8c4f038212ac60381410e062da461041c1865616ec6468c0719260f0c0e08f0e8eab16ec47940df83922fac4dc87550392325406f84db0b5d037e4dc89b103761d540e480df1919058e8668163206d000e2a8800300c5037e252843700a2023406f8319a0ee308206fc04102322c244cb85bb19260f0c2418529009e0c6477d80de932f10dc1d490d710c2265c3e649b9936207244da49b18392322a3aac1c9192a06ec4d887550126363438181ff01c6242c62789b781b630823aac9b11916136c6c68754936b0e0c644468589b604248bb90df0d0a102c5de83818c920e024d8cbeb1362321c4d78c8c9363338c6438e53086e128c16249af886e129416248f391e62dda023c705100e1d0c0234923980204ec5ff4865895e0a1e1db843f108221f2142c287050a41f240bc1690fea003c8ea47c58406392a3d5c0011d850c661bd90810631039e073882a8833248c10d41c9839210643d58307870632aa066c113058e46e480f8307019a18c20e4c865007a10645e487ab037626bc8c0874b0f8a12ac0488edf1fb611ac0ac89b11282205c09d81c88f8b3b4c8c083ef023e2cac3e28cca935f06ec3d5841910ca46043a589af0b8633224d7c83123021d2c65e90d70f9a1dec6098c6f1992269676a8c80934330b406d8c5a931f00cc37c486588321eac0dd8bf710ca36341d484ab0dc231ba432c5c310ca33222ffcd8d18dd109e2ff8426883306ec3d5841909560e0c4b1cc0b034231e2001c003001226ba491c82309022e4220cc4190f5606ec1d48ed3230213d43a58923095642f2491c4ab10bb42ec64144198f5606ec20c885d09561724049832b075223c445084f5217a2fa2478cbe501c62f8406d891890bb1eac0dd83a90956215e8aa9072883310645fd8d8d0f5610642e481bb075231cc3c8c4ab0dc11b4e241879088331eac0dd8d8d0b920e0c3698ad715b22fbc38687cb10ae2fcc013841890af1d0c1c18bef0b9210dc0468bdf10c2217442b854517f2152c3f289a51c211b4e1d488f10956136c2e486e10da62a3401981ff136e3072478c5c9075212ac37090730da631ac3e68009086e3fa463048e58cfa2682058c10b1ece02c23d5c7ab19690b1686e81b6820f0534162810691bf107c50a4809828246b23d5c8090f5646043a588de8f8b136c01387c51779237e76984f51b1a31a465b85bd0a9a15b43fa8779221231ea3d5c809106232946348c7b090e303200cc77b032a00643d5905490132fc40dd8c0d076e202243dc70301c621d60fc890a90cb1f943a588de90af16f42a68861225d15063399176837f15040df8548908f07542a3480983b231ea1abc15906ae25023b4c76901591fb63a4807c8f271f9c8b74433941a10cc55f46e39e3a182a13bc13910f906ee6478277037632cc1c186e31d1e2f245e88e7109b616bc0138d8d0eaa047c8268ed308ea0fbc3428bbc8eab07fc0468a708dc732cc1c1875519523b4c8c084f50e961b8a3aaccb304ee06ec04685c9070632a46c686ef18222fd44b1867103fe128466385af91e21b9c1aa9223004d106626d86e703fe2a3420c8425150d106626d86e703fe2a34217841913f22b34545427784ee330a18cc53723fd09de2d78cb3063209da371c5c91642304433f8cc486333b4c27a91810b921d2c37183188e9714a41e18ad11e1d1b8e60884b7034231fa353c50501d616c22d7ccc30dc632cc6088bf50d4e331429483c31e1e013c2798b87090616ba353c719038a081c30584f50a8614745ec8803101223bc3a58df28377323c6618c5919661a9c0dd80911bc21724071891901b630aa377cd8d18d91b8e13b8cb28d4f) (ReplayFast.packedGroup 6 0x7ac25b829f0b76327c6228d8d06110a7e14b829f0ad60f3214fcc0918a217ec61d42979826316c2fd8c4483d7403414b85bb193e311461681eb19010a5e1d584b7079a0eac3e68855052e308c2aa8c3a852f1f3405a87cb23ca311474a8c8084fb019c7a9827d08ae0f04227894f0b163b4c8c085050da508461d590ef01b60fb48a980ad02e23f6409f829906821edc893874d0422425a13ec2e3052e0a7c16785bb18b63114661827d027216343ac80151f4d0b3e16783ab079a1f3442a82cf2346117214fc3ab1e7a40340f182f9094a0a7c2dd8c9f188a0c26637878b19010be664e8cc3188620ec63f429f87560f3476987cd09ea21543bd90bb053e31ba14bc29705c730246088c130b76239214bc99b075646041f482e30b76316c14b8cc285c70b3c22b83cd0f9a21541718c5124524592171c2e308ca19f466142eba2fa320214fc0a120ba063e76a8c7e81433b5460f406780a202840338457031e0a7c17c86bf1b1a12dc17581630b76316c6228c6f02722f3c01a858f00c63a8c84742f9896e115c6c686bf06120eac0b182f921b219c460e4309875606bc184844f078238cc09b834909e6049a1a4c3ab079a1f2c3a181630ce2202c630429f831e019c25b829f08ae363435f83ab05d60c260b182f98b76066214fc3c109e6115c2c58d8d0d7e113c80c86dd029e085c193849d09420a7c12d816285d70eac8c283cd001200d43e58c3518dd0ab63a98922853f0eac86c85bb05f1096e6168619183d063e0338457096e1afc6c6818f02c7304c0b18c02831f0eac0cc8619219a063c63f4199990231bc065c5530195063e3e687cb11de052c81b8c60829b153410781951dc2004478a40a197be01540288067031e2fdc0508be3087a12dc8668b770f9600443a19097041e2fa2050c3c700a2019c5ef818f17ee16ec0a68bf507560664050808b17ca43f43e6885517c22f9447883ed0be23f645fd40a1831e2fdc2dd814d17ea0f0456c80a1042e2fa45f38bfb0cea217a12bc2650fd1066656c810d013a049c5f38be9032a1e720c7c4570d7d05361d590d70f962fa40a5c743041e1c047dc413387d2096a033c06708ae0f1c0a58133029a022c2a483d70b76063c62d8257188a304c09c87e0831f019c0a6854908ae052c09983c701160f5c0c78199082a1cf43c083c10b6e115c1e3808b053e04cc78190b909e6006c1e5880f06fe0df449689990af214b4203862b091a0d2c272419997fa306c60c8bcf0aa6307a0c7c593029b115c033814b0266066415685b70b76053412b851f1889053622b814d07823c0c85c850f09e6006c1be8405080e18ac22286d506123b8c2c4834902a608f40c74257985a0bac611419980ce052c1d58bed17c6066421e8bf710a62fec2f5825717d21e2c5f3414b80ce115c1e3814b011604d42a483d70b76165c62d83a51859165e033814b08ae04d42c983c1089e3c0c00f87a88b27019c1e3808b08ae04d42c943d787560f5c2cb82eb18a24a24611459798b64a24616459388ae0f1c167865287af24bc22b83c70bd60f5c93f892c8a93019c22b83c7011604d45f28be1074b038c06d89068297019c0a583a50b760bac2a443a5874a0be22a4c0c918450be65958c2d082a23bc3e682f91996085c5a18cc2874b05341e0814f089e1e9415685bf074a105439f872d0a92085c60b4549889e0f040a787a5042e36346398ed519090e9622783c1029e1e9410b8c30855b03241d58bfd183e12dc1078f26829b053461584151b1a1cfc63f8c6d0e5a3b54608414d894a10dc8c690b88297019c5ef8bed17c2052c5fb867d096e0fb480490cc82972fb45f083ab096e0fb40a58bf517d205341e687cd10aa1dec23286d91daa19cc5fd928b17cd053656c85bf042e2fea0a5d05d0fba1cb479a8be71daa2fa2033c06702960534033814b0756464c60980650e6e1d0c6408553041e1694000909682972fb45f2919317ee164c5f4406780ce052c15682eb187610f425b80530b760eac5bb800923090ab65f6819997c612dc86688a91435052e033814b029b0bac604861918ed052e80c85bb17da2fd438687cd016a0e92033c06723262fdc622843d096e46345c64067a0320eac8c98c1317ee2cac6618607026e052c0a6819918de00d481b87390e6e019c3a18597211d03060208899055a1abc0604445a172143c315854885970b2c33784448efb113c7f246d39f962ce210bc14f042d1afe2f490b91e06464c28781e9084e006c9238b410d311aee4be8fa48d6f0204245468f87d22e32292c5250ef9085e26a83c10be2113c83086bd093a101c20281cd0d6e2ef42a482170a85178600f836c83c3041c0f0451b8aa2018c2d2873704021d0c7ce85e083c30f0c27986ba820f17741e28f0f0a5213cc2038405090616ac77d86bf039a2ef42a140a1829e113c8ae87a51426028c28d81e1089e041c050915c8bc3178434746bb8bba1aec3694897897a19d485b889690f31774294851503a2150a182c305036d218676985052302016c787874b053616c2410c82124e915ae3e68855016a15aa3d5c44f129d1ea607f861d064a3c4a3cec20f0aa6113c30e80ff026e0aec569880a8f1710f42a9805924ee1cb41c7879c8b270eac2dd85928eaf10dc5ed4523833e097c4534305857e0c12175c54d0b761e2a12bc1d105d6))))) (q (q (q (ReplayFast.packedGroup 6 0x200c2ce89050d562fec26d835b0be21c7a1b7c099006e097c409875b0ea2155a170cbf907822fa4060c20f0b760eb46c68be71daa43d43bc851d0fea0dfc170921e813f142406088fb0a6e027a1a5c1e1181e2fcc1a58c29006632fc1d58d4518f90d2e1a5919319790d4e2558cba869732fc607881917e50d2613a83f50c710c6677380ac8613097c4f943059d5a49da17cc1e90d3a048422342f59e0642e400e8a8085c7053c90942cf89b617c42d7429f8a821c4a14bc64b0701099e3f884f3253d08fe496823f2141092625086910bd6143c7af82f520224662123cba10e4618ac1be407b8d1211da002c50f217211645d084f32021000e0028247000601441c188611911000e002824717d6000c61c83c700ae32445848051180e0e0c64483c300f6099c167407b9922323c03d88290fed000e5f583c700ae32445848051180e0eb41c18c890786000c1248c4f22ae099e2db85c5192a1ae429484830b5509261e3805717d6000c6489019105e308464a8033112d000e6488c8f00f6000c63a4247800a091c64984b71ea632442dd90cd0f9a02d45ab8c74848f00145f58c93078e301c04682470a163242123cc071926091c6478249189e099c61c81390bf62f3c0f5858f0e8a423a133c3831912301c1d58b390a9631d41079193184200cc2d24249848e323c25b8249187210f48c98318849312dc6038c932032308463a821d0192083c2df896d09aa3252123c437180e324c1d58c75043a083c42591f7042b363463141a3887a0c120c0ced114aa07da083c5370816114407d407b878e16dc2e2809280cf1d0c3e0807b090a08042da400580ce001203cc43d00a601e2002c00503020e0c60581a3187a10f410a8c970d6e263441a8993020e309210ac3ad078e015c655883b18f1068e1e380571956266c3fc8993192e25c463c4181870606040028cad181630f410a80811326068a10acf4f100232ac6338c79041e1aea0d1cf53195616ec86685fb0f9a20d442a86b71436325a0c0c0050706266c4c983c70ff232b464b8f53195616ec2b590cc824f3cd463340058422049c1c18bef181612dc61e843d075a014c1e380571956068c65488bf0b8a32bc63c80650aa21d04002818102720024008851b1069068e1d682e2824f0e0c1088127097a264c252893e824f0f1c10880571956302c0288215119616dc2e28caf024e20d40458267195231e4032873f0ee21cb414b8c9704920d4c6338035032a46c47d08201041a0aec4c4824708fa071429c8c2501c6068c06d891b0e62244a14bc0650e7a1e0433e92750d260fa41f684f511323092133ccab086e31e42a8806517b61cda093c3c700ae32ac46585c5195e0eb4589882f19522d0c21b8c25058a325c0938c7918ce15447aa90370e8a1cdc2a2860700223e7210bc3831959084610a8383195a302c1088383042e464c6124217882a1cfc39683831e6a319c76a8c78842b0e0c5f742119956186463c41eb91de1d648e78062834b10f483b40d197f207ac66240798aa60afc1c78a5080cf0144033807903c20342083c13920be46047508e9e81a330541d683c7034a46041f4810718ba12fc1088ca10ff226346238c2f087a04e4068901c842325c464141078d6e041c65041a59ea63322083c99b188e20ec641407980a2019c03c81e1053e0f1c045810704222cc45968c15199231741d684bf042a16dc2e28ccd06a609246388035206e1cfc39b873d0ee21cb43a18ea10f0243bc4128c47042e3314641819523623e841008209041a0aec123847d038a30bc0d281a30ad213e427b825d08c21e8421c843b0bf9085e1338756842b0eb45999289135a17ec6178035052d01e60288067042a0784108829f1666305466485c5199a01e410b8c47096e10f4854907707d22e346174079875a331403c8c4705c705140024079998a10dc5998d8d168631c461790370c0e1cdc09b8c830e8601e40088fec842b0144033821503c20b8a001d0d70f9a23bc00142e3982a0b3e1d682ce852f311c0938c70842b0144033829e820f08441e3810701160a5c14f821503c2019439e87810cfa115c62e84bf0d2649d427a83e90d8e0dbc6388041026a148c617421583c23322083c211020e0a5c10a829f03c22ccc66485c5096e33341628217087a311a14fc1e117f108561088214852f0784650421583c20a7a083c211020e2f7c60482151825041e1d68297020e2fb4167c4b7117d041e1678215020e3322167c10717f10a5e1d684b7079a1f3414b8f5517d90a5e1d684b7079a1f34477829710f20a7e5fc8cc9135e331214bc1e117f209f681b8c708423115c1e38057182a1afc1d683c700ae2fe41088c5d04fa331414b8c470272001214bc3c700ae2fe422b844f1672152c64180650e7e1cb479a8c71032a07748c98f03057604d4879427d96de0fa485c4211878e015c1088c47087a12dc83b9193185d08461e3805719422ccc1089019185e0fb420a873d0f021b6410b8ccc84230f1c02b8cc5232607ae5a18c2e80cf019c1d583c703d60b4c35b87f9131a3d4c25b82110b76316c6098c45027210f442089a102d9084625b83ab052e0f343e68855053e12dc1d5854d079a1f4440385990fa61db43e587430f9a1d3c42a827d0bf62bac1088c18853f2ffc2aa8bfc84fb30cc2aa8c1a83d7019c1d58f5304fa) (q (ReplayFast.packedGroup 6 0x52e0028c13075a0662010cd8d000a052c6648021030a21820a5c005197a304c1d680030b86034466190d70f96052c64040d1800a304c0018c6f078203446404021800a17fc0028bf7197a304c0018b2b030a08941e389a7206e332c0108cc9004b14a424185d902a2024a010c8ef0f9a001465e854f000500167a98f35030a00941238003078e015c0108bf918e2331481b88ef0f9a1c342db85cb000a1a446664021830a00941e38003044a023402b85c304aa081c10e897312b215ec0fa857d05a625dc1e38003044a023402b821d12de18842e18185004a091c0dd84571e0642e431e801b00420a5c1fa84c90c2e195c341882d0f6213f427d84e909ce166c301880304462fa212ac3c700ae091c0dd8c0318221e445ef4247878e015c22183c1048e2ccc17a424780060f1c02b8225043a110c1e0808d0b86091c103884912e60d5c4ac424788860f0457082f4804b3d4c01240d18b860eb430182cf0a21009679a8185004a03441238c0f17e631ac11f8670848f061401280d123260f1c02b81bb000612dc1a687cd0ef6091c4768be6848f1b8486c8c1c81a3464c1e38057000608942e180d111c50096012830507820f1c02b80031e06006c018837f0a3a091c6078bf3197e063463e4247800612dc1a682470f9a1f44477880700c62fe412a8f82860b0f1c0018225011a015c2e18c1518ba464c0718c2f01b608744218c82848f30145f4867118c100961e38057062a0f040018f0309e6006c018837d06fe1014203851d0a5a1b541238bf3004a31f42fc8cbe848f000c1e380571e0600c400d90b90a1e464c1238305069a1f34477877b00c62fe48848be6869b000c1e6871106970eb460a4305980a1be45f44247894212f418285e5069a091a18ac3c70006089404680570b96170c4718ccd182a135425b821d062a320a182cbfb1982032461842e180b61caa0a8c3c502a10b3e022881e84cf08941e385b70b96072212dc67d0b9e4882128c2050eee17442408f9e82c7058c62042498af22a0a0d1c7c1034503be1d680ee847f12dc1a9423980aa15347b5906481df0ea4608400f857e04e41f887452016003c00680ef03b9084609b8250834710dc903912e82c7439463e41518d7217642d540a38aa2068a012c3ad0756355a001cd8d004a000c6468383191201440118025014605447a98c9082a300946498c630146301c4be8ed518e9028e0128003191a01441c18c89004600946498d8d004a301c1d68beb18c6032c63a403b807a3c0c02d83c108860e8c6c687031da6460405f85050122158c08f84cf0cc61c1a011c7e51e1e006c011864b06d621a43a5402d824245a2012c003004a028c01687030706240c0718835184a131406d815103c6145401d897913ed05464818835184a00f440d8c97069208e4633402d80060094051805102c600b441a83c700ae0c1c1c18bef18160e0c0a88ca9096605043818b69184905461d683830e06309420a873d11de1dac3e689a9195e3f343dc402d87060f1c02b830717de302c3818c2502a232a40198b130bba3dfc2588c3d195e136c1ad868d005905463818c250066177426781510dca32ba0b1c0250421028e1c18ca681430c1481b402580a2078401280510006028c0b18d8d014108e612f80db130508d609c8f9e814308d401e881b0692240c0719023230202846378c2d1342327c12f84c50471028676984f5230208d401e881b0692240c07180a112f63284638825f098a036c11cca0508d6274a050cc2f17fa30744be80a0846b240c62e8c4b046a3d4c62d42358a9a16ec7698c0109ea15b43fa87791daa31320b1c02500a2000c38180a383c2028c0b18cbf18ae131411c41639ea632f2051ccbf13361adc7a88c411936303c65e8c7d041e485411a402580a20784012407b80a20782012c05100060d2c012807b0e06028a082d011205d028e6c6850f233a17a400280f5038d01ee03d8bdf1b1a305460084c502c501ee6098bdf0e0630542dd854d1b1a300c01a81630e2612842618673182e45dc16781c6804b0f1c028800306961c0c01280a3011601ec11f40c18332332203dc0e3075a01ec6648c5d185e0414060423f97ee1c0c1e3808b17ca2f8407184c50183036c48b90b90bd211a400240a38e06028c0608cc8820b09244dd40c19b1a467428790b90bd226cc650863d04ce0fd400289bb04ea11bc23480f51d6208fa051c3ad014601ee6c681990a1e42e478185e90c7a0fd400d8021000a0a5c03d40a38e062fdc5fc8be115b236348ce850f217217a44d98be717da0fd4808858117f6097c13a84690b7e271a012c3c700a2000c1a58703004a022c05183ad0182317461784150e7a23bc3b587cd1352333407184c501b6454c48b8141099a3312060c5650c3216ec12d8c4d098a263a051c02517ca2fe45f48d8d01822f9c1e0917d17e90096028870305c236341c78b33190630bc6388027082a15440ca873f0e5a077415d8105188e04241c082e3203e171400f802501463334342836c820b105439f872d00663dfc0828cc5194218b43728ccc871f36342b286190a9a16ec12d8b0118c200cc013903707021c4c37c873b186e19cc2508751013211c423a83e9024202bc12f8c76870300d437c871309421502170cbf905c22fd45f4820f0b7615341d68d8d17ce217c76a86730ef6) (ReplayFast.packedGroup 6 0x2f9c24f8bee897b1bd43a244b798da319c9268c7289671ab42e88314804f047c418802722c61b9c0fb449b8b1633a45a48b470d8233ac2e086ad095a1ac20cdc19b09350b764e28f811025000e00182dc8963000c58a44ab80062c5a252c003170512060018bc688ef000c64c447580062d2a239c00319e111c60018ba888c3000c5f8445d8006335a223c00319bd10e60018cf28867000c2e64429800632d2211c0031c3910860018e668833000c720440b8006360a1c2c003070910160018e5287f3000c67643f1800639e21ebc00317890f360018e7c8797000c73b43c9800639fa1e3c00319650eb60018d808757000c6c243a98006309a1d2c0031ad10e3e0018cb68717000c73d4383800636821c0c0031b810d6e0018dc286af000c6cb435580062e021a9c0031b7d0d360018dbc8697000c6e24347800630fa193c0031b6d0c560018c7a861b000c7174307800638f2182c0031c710b860018de4859f000c6bf42cd8006329214bc0031c290a260018ce684cf000c732425b800632c212ac0031971092e0018c54848f000c64542398006386a117c00318d1088e0018dda843f000c66d42178006338a108c0031a3d071e0018c0c82970ee4256814a838b0f041fc41bb87762e2a0d0c327059a213a0cdc21f0931065e09b9182830b291452e4169990e108464a40ef889203ba0a5c43f0471049e1f69274822f10f404c86de81df044c23a40d1827205b2064c3ed04be036c410407f8bd63d7a005c00b1da900865c2825f0ed1002e8a78b54800b19f412f843d006e02641f686de80070e0c01083ad1816000c01083ad01a1000e01083c900420eb46078021075a000c00580050b9203245fe804100420e2c1c48003001600142e484228043000c0058383000a008460581d918f1008603f80210016000c00280d103b22bfc01140d18376008203fc07f00060614005409380823d2203fc00b0006215c002402180420eac1a54047964a3044590843318550086077800300160e0c002807f161a2c4410b8c0b008e12dc20a802080ff045c1e3800b00be000c112808d01de00142e48565029615340cb807f0986024c03585f70e0636340cd87190c16081c0e284f5061a0da41b6802707ea00c437380630e2607fc13a873f0c42256c37b8705100e4a4c068407f81de1284001800b000a017c2e483c110b6049c084812100ca01fc0b484f5113e071a0cbc003030b00140c281d9131505a60018207000a1cdc477874304362e4421a82108297002c0028003182a05160ec8c82824f110c2a6870f08e619cc1fb8ba30e261fd400080330e863b0c5fe411781de052c8ee83c70016017c0018225011a00142b2807f09ea1c0c44f80e303f210bc48540ef8006002c00285c922aa0d32068c003070600142e4822f022e2f62010cc250e06329a005c00b07062fbc5878b130042034465380ef098a20d4170812681df0e0c63c8005000603bc8cf882681df0e0c0688ca700422c4c587886c81a312dc1c1800312c60012010c383161a001400185c9195a15340688ca7004212840778835023e302c2e7856f0ce61c3c093c4ab195103be262802081a30e0c6568b0d0006001401089931816096c64b899518f2319c4be910880430e0c65691a10006001483987cd0fa202d43bd8807004231e2005c00b01a22fd4255800b01a2000c5ef814500090346068804d01a2000c11280050aca0f1c0778169023e458c261809300d617dc41888671da6141409340ef832e03bc001800520e606843e887cb100e088a11fc7430831088e3a18c83083231fa0cbc0d101de001400185c918221c343e687d1016a1dec4038197182a06ee56e8022832f0dcc6028021800a000c2e491090041034611f80050006065c0d080d115fe21820cbc0ef000600146088c0f094a209c60240d1847e03420a1c203102e3aca068c003000a03440d080050006172463f8c83068e31f2068c0ef182a304460781431809002e0688ad7032e008c068819708860f1c0018225011a2f7c56a83c1000a2fe410381bb094213142618be517f618b435e8bed001619cc8bb8be315962fa410e82bf12d106ee00280d117be0514001419781a22f7c001800517e612dc0a2c1a117d1034606887e510c23b4c0228add15fe13d40a24185896e303a068c05b0782001400185c901a20614221811f099e3814214879907460fd41f786730a9615bc0cb8587033313ac7694197800600141258add0b9e2cba0c2c0050006172476984f5030a12dc6078cbf163219fa0c2c005000617241a687cd016a3acc42e40d1800608941e3803b1062000c11283c7012200142b280d082d312ac2628c58829712dc2628c56828b001400185c9075a05a20a1c0050006172421b90d702861f32093c53b06aa07da081c0e313ed034601e836d0a2614141b5805b078208940c080bf81d60ff42b183df0745008675982890c4225347c1819702061482002c005060e0e0c7a98005024e00145f783c700ae32b400190370e7e1cb48848c78800b36340028021030a06640028c130006081c0688267198631bc010814b075a2cac0c28225078e009c769918107de320405f85d11f3e144404886ad028a01146658685188903460a5800500422cac0c28003044a0f1c0688cc905c2261a0a5c00517ee36340028021030a052c0ccc0231991))) (q (q (ReplayFast.packedGroup 6 0x8fa006c35308d6009c006858b183a306c5738ae3184200d426c8345185a179c28790b9207a2e848a083ef07761a447858c2b081230949268c30815f40fc1b6400d804e00cc1a9846b096e0034627808915ea2bc41af834518b5003626c83a5001a02bc2f3850f207a1a745d040af89b20ee42c58c91040e02bc661827519560eec8df83d1199616dc35685d1190109d641587450ef62692057c4d90f6600b410e81f9057100362c58391001a179c28790b9207a2e848a083f507de0eec23786911e1609d420480af193a325c9268ca2815f097c8a2842f148500360198c9f206e1cdc39d87430ea23b0c00680ae872332444ce8c870bce42e481e825f174245041fa83ef077611bc647827508120e4464443a5877240dc065873f0e6e201c63a823f8e860ee4411823f17221aac1d28046896f162c62582ff09b2179c28790b91f520f445d083ef07761a442048f0b096d11ae013846b06a50b1e4a488a5058d11ae2f99251189617cc92883b9070b032c6264353804e0a46148822e858f2554163430592fe0c12184c095013228ac1a340af84be0b1c21580ae85ff318c6378afd15f20d12148c03500c61cfc3968290858f00d493542919daa0c52140c3bf00ad01ce04280728463044c23b8231213509ce01d8185018908c613a86350c764702007c347001e0c520ddc0db075106160b0803d04623d4c38180e3052a06ec0c2910b03ee0334325864905020a4432281d50dfe151a066c113255e46041f7803d06da14143818867177a441c16380ef236e132c3278273019906160b0870301c606ec14a918107de0fa401e836d0a0a13d47a988670b1608740c282ff061204a41a983851832036c62282070b7a280c5778aed079e1b3a1c2c13917223e7c3a2874f128a307a1a9cc3902723e7c63a4309a30207dc6439163040e11ac4f8842f14d10bfe4338f530e060584071803d06da13d414a81850b16087463181c118ca081c09489d0830b162c10e82d304ea07dc17f8353040e0cd405a8185061235921a9c3531b3a002c6b1435399220ee42a6800f061235c217fcc630382081c4f841c181b630720ddd181007a0db40dd88eb038108c601e81610462024476f8fdb025211dc123833505fe3d4c21442ff840e0ee42de8957068d08c6433803d02c2206c23b823105fe044c0718275045e0ea406d909a846300f440d847720460ee421483150a9a003c1a3418585a6058409c81850df61d520f8c14106a502d619a8207077216f40f8823122261e243c38141027e02d43e18573104619dc32c88370f7e0e12259c20f13a112b61d48347078e036c25782a4893f036c5fe449b81b6097c4f3430981b60c22234c3bd0863022486540c5818a2fca216c3bb17120dfa062cd8d01890e9609b9104869f135c90240c588c200ec1a78161018a02241afc5e721960f6428790b908d22e821a7c161018a02245ef83b917ee2fac2de8207069e0eec31f88eb17f62fd419f85d6869f2fdc10385bd17de41ec381833f11d60d3c2f78bfa818b2f7c0628be70e06143c8ce8be117d20da45f680db07d2058a062cbdf05ba0d7c1dd85f3237e162c5fb8bf517f616e4356870302c2038c5f080db10ee031450b435f85ba17cc381834f82c2038c5fb8bef17ea2f842018141095e036c1a785b917f6135c4f68fbb14150d3e5068fbb13dd0b762f99140838b132c387418b87723b020b1c25f0a4a3b52010c0db004100ee0138c57004e00ec12d81631b1a062c6a18d2d21fe340c5b280831ea600f476f836d06d6122c3e38d550a0a3dc4075835f1a92354c2de85b104be088c6a6840315422a8c2f7834e8317363487f803d0f8e3bd40c58083007a0dac87f83e91dea1f1c2458cbb038a30a2111c3bb229614cc1bd41c5806e326c620825f01320b720c5ce131ade387c0c58d9882c7009c01d825b0be63cb486190ff0d6e266c6148cbb18d6058c64d403b97e6009e0138be500761c0c0e242118996239c320870e838b30041258211077646fc7a98d8d038a313c62d8207077216f46258c5f18b21ab42e88c4c838b3b4c282918107de219c6c681bb077613cc8df805b099645040e2806b177a161c332866f025201a4799834914de3142108c2e104460842170c3bb0be6400a111c03d0e0620c4769881b074a088c27a847700160b8201dcbe5085a300401d84311ea63b4c27a8c4f18a6081c41587450e92316462d80b50e0a201c2a685bd104608c448286ab0ae60cbc62f86730bde199a218c70301c6034e8a0806b077a016c22183a309961e648c08ed307de14ec5de8a0f0cd2220406991048383070489e83d90a76283a216cbe500760a562f9808507b207068c0846b1dbd00ee947857e804f0a544398f530382071c1dc89031062162c1238429045e00ec10385bd078e009c26d84b304a9009e25884ab1206047c01382550bee12b452c41c1838e047c02d803d1206219c8c08ed3050a1c0c0e0820708520b34216854d0b7a012c26784db21da0f1c3568254885b141427a83ef095610a41668bbd11f616f441584bd0e0d0a562c5846109b22f7c14a85e7207a450485883990776143c22c8369106611bc785913d17d62fd4103849b08062af45fd429588c213646c6849f077621c421883d1010e41042c5821d03f20ae41038294857329a4217842d13e20ae4536449f9b1a) (ReplayFast.packedGroup 6 0x25420b1c13924de4072007c00b002208bc230824b131a11dc1dc83150aa63e7c00781370282409c1e3407191d21d14805401580160314139802f04b5002e6c6807104a2004402a8015010a3d3c01e8ed103ce0b842f9836d2302400c1ec84f507d20ef4250800b0572058c6168c23184a3f8c615416381b6058c06483c106ce325a0b1cc8102c6327a1e0c3b900aa15340648fc119390ae66378c6718ca3f8c636400b989a3144625800b183500560b3801117ca2f9c56c8be109760fb406d80150bda3c0c85c850f00362fa40b18bed03d21a64923858907ba19cc1be846517de3ef47ea401580222f945f080db07da2f9c01b83b900aa2fdc2a6818d17f61ecc5fa8fc11e1200547db425180e20044117846104960ea40dd84bb07da086c23b81630629086e12587f902be0d1a0c6cfd90fba1bdc8f1407180760314139825b010a30a4635803d1da2036c63e81e71936002c3cb8162802300440b081268023086c0088161031a01c418b418d802205847a9818c843711847a98010831700ec093c05f062d00460c58161096e017c01d8457002243fc0418127007a3bd41b691810a260ff41ee8223195631146618b7f1859047608e81e72085062e0b084b700be00ec22b801121fe020c093803d09163bd41b6918109ea144c1f483fd07ba088c567854d077201540c58fc106ce0ae20c5cc9d0cfa15c43fd878108ca118c25c843d1ba5004625f8d8d02c212dc02f803b024e0ee41e38429045e16f418a872700220942093c4b71ea612dc3e384c3096e049c23b811d21f60ee4214822f062a15342de860309ba062c28e82cd008a3ffa093c161096e017c01d8429148e1fd43fd87430f861e0441186ab04360ea409383c110560b3210dd019068e10f410d41278cfa0fb40938463094210d421e849d029e0d1a261c4b70f8e12fe0b084b700be00ec1dc82471e7a266c35b81e3068e11dc117878b062912f62a69172896f058418b4067876e019a108c3bd042111168c98444829b0ee40a64485806a2e4a0e4c225039107be1fa81ee88df0a047fc445f8f46015a209cea700ad0fd62ea805684d71c74135438587ea197210dc3b904350d660258c24862f3634006431188a6284a13fd14b07a617bc270427580820db44b3836a801b00341dc818d070a312a0e7c967190d06360068be4829717d430840cb8bde0f62006c14b04ea00341dc8055039e0c440658317031a09fc21b84a3168640dc39b873d0e8620a410d87811d862e440088137225e152c1a990b90bce0fa47b7845886a730b46228b2b1652181a13fc3451e0642e42f3801b008209fc653882b11b21d120c6c18d18fd0c5e18b8c6b1686063417f8f03008235aa18bc18d1c1d032e13a800d0296073c18883b918c6323c64683170776093c20991931686032c6b84317862e3c0c0208c2121ce31d218bc43700aa322464883b10a5d0c460628beb06223c0c85c85e70036010418b827f87760dfc1be852d1e8211140eac27f03a90c5e062831121723c0c02080eb0bce162c8238bf5227a10dc25183170d862fbc5fd84030b82499218bd0b907d2179c287824f174219cc761874510aa117a188c20701ce0eec1278bf517ee2fec2a685bd0621039e5fa8bef086e0d9c0738bf6839f09d40a5800d09a60ef43d9903d07a20d4c0e78359047f00d42db83b90826081c81b873f0e6e201c3a18ec31056011411f837f0a3a14cc2cd836d072615340208ccb062e30b2209c03519222e4c64a435989a60ef481e82fe839f0d4c1de84d3207a1ecc1dc8beb17ee2fec2a68efd0fea1d0c3e1821b1722208c21a81ce86a7134c1de903d018a31ac1a2c03503450c5e25c907685ff318c17f8c6f00621b8a0d1cc8d197a2c7458c834482970d64112805104ea021c00683170082052c2f9914b1e060db4470921706d613d41f481a3057332ac65782b91951068e2f990b10942021c470914b00820dac89e921706ce01041b583e906da13d478180550b16104c1a98035034611bc24284030d5a180456041a386ce0fa41dc80550b72330c20181a30faa3c22242c36700820dac1b68f0308de100c195809314ad11be1f483b900aa330c593854d0cea434480d8c9d12ce468a1a9cc6d06a631ba209c04b06ce0ee402a8ccb198e153421b8403228e1e7c3fa87bd0fc644fa204c51707f622621a9c54d06a5052e02080870be6452c78188e1242e0dac915913d0b16329c65d8cbd19820d9c20186ad0b72052c5608c41244a1b2218bc087081217cc470921721620f541cc839109420ee418b8c2d082630c218bc3ed1686330c66385b9062d11ae21b824107621f52209cc2b0d5a104c8f14409810e17cc470921707aa0e641c883b918d632f465d8cc10b7210221c8c5f321723c941c8845888131ab42e98c7c86b309d41ac919308120312209c4370fea1fec3e08781090a104c2534409810e453402083ef0be642c490b836b09420fa45fa843708110ae615c923088130ee402a8bf717de2fec2a6867506ce406a1f7c0870be623821acc00d04ea0d642f680870a1e42e41d2d21721962e84923839181d607a4351435984ea031404380550be6452c85888e1242e2fdc250854d17c22fbc5fa8bfb07da0d9c1a9c6750c5d0ae61ac84a684eb0a44230423f991232ac5888b0d06890036381800c804f018c39f8737100e)) (q (ReplayFast.packedGroup 6 0x9f439e8781197e000c00384bb00ba0104028836d06d614141f48b6f01e62dac4b3856306322f52079cfd924ea328c3d98c9c81cf108c205803301b612ec20a90770e7e1cec39e8419072610d439687510ed60654448816d24f60772068c9bf00c1031609c81eb0ece0342045c13724fa4152008c3db0135000e6c680110376038c02f808b00a221d400181bb01c6017c0458007071e0ea411781e1206e0b347c589071216051c39d873d068e05043a8876b078e113c07380c504b5039e44880950185031608a81fc8187115c25d813502da0bb48b64011802200fc408401180a2091c381825b0016078416683b30eea10a41a3822f062a15440ca8251028e3e840cb83c680170e3c003c0070316002c7a980c4801700440038c5b0016313c103824b15e6031406184570772015401e80e718a60d9c1b6918109ea14140758eb5175a16c43fa8435086e1d0c3e18c59211a208c1de8fb281cf00f476983bb057213d41bd8eb50a3a1fd43e184bc8187464c06280c3000e00446268c5b0b7a0ee414940c5800e0c5a061c0070016004462740b589a228ea047c4d106c1012604880e303762452003c0b5000e00f47818048804f0fb406d8fc70002009a024c011016a038c024808f000e00f46c6836d030a460431b83fd07ba030c65e8c6b0b7a03143858ca6818b0eec1bd85350a660caa061c0b5000e01248c0803d06da18dc6c6818507fa0f7c1ee83e909ea023c02d84bb018a036c06180e71956012c41587a70e8e330c3b587b306c6332a073c4bb077216f40a18c791056221c3a240c3840e0ee41dd837b01860df429a851d0a66152c0228ec30e8a1d243a38855100e1dac23284bd0b3e05c41b186730d560cbc38d8cca818b02d41dc8c2d0b7a050c60f408f8016001c0088c9101c6308406d854d007a002c1dc858b1b1a0db40c28c63230213d464683e909760b840b18c39022208742598c74809302d41868207001600442c580910469001e0058011011e001c2348007011e002c008858b001d009e06d81d6801f179c21890b90a1e02241dd8ba106be0f645ca84e10e1206fa003c08f001600440448007001e03146c682ff11d60d12007c0070022038c0058089011e12ec0138bf717c2036c1f6883f001e245a023cd8d17cd009e1de800b1b1a1ecc17f823f07a9001e00580110112001c0478d8d008e031417f80350346009c4d0887a808f023c00580110112001c22b821301ce004407980470131001e005801101123634005801117d632445818b0718c6038c6108007206e036c024890b120e30e40ff830105fa0bdc1768115123a243c4898911191a19d412e830b04ad023e0058011061a081c047858b046b038c0dd827e83e34964110828b04f603920a6c09d0ef902d68c980b481e712ec0a080f316de05343a3876b082105361dc81410f2603ca05acd8d03e2017c0a68273051a32f40a681f1051a017c1398039163e31ac58d836d230213d405a8c9b12ce31f411a8c40851b002c25d828d002231bc5958b2900720db48c0818119020a9c7cf813918890a3632885bd0a9a0ee414642939dd6050a146c03906da460427a83e90286058c63b8b0115fe259c61b41f1829a36340f840f985260a3407c41f18b16002c1038011011205a20e7c13903e105a610e8386829b05a40a680391e0505360a6800b0e0632320a6c169029a12ec005864d190e32444b88c74829b002c6488c63039e30e409c843d029a31d20e7c54d00162c2425d8039160a0db48c08953039d05a68c9816886330ef475f43138e7a1dac39b87c10976050427f8b6e861b002c123416982d20314005830d0e063962186c00b000e1c0c718416980162fac005816900820dac1f48ee9087a36b40038d9c82d30c3425d8457001602cc2c5804106da0dac1f4806516de3ba439e8313086a1e041de83a308ca13ac2b187b316d605a2189c4f5160a396c5db82ab039d0c360058c91000e0c32175c0911bc21012170cc870cfa097c18c857084e7115c13942a7807a042c4b381f708a909fe10e890c84270eec13f420f8bde490a0b2c4150282260439e412789ea0aaa005cd8d001503068a28c9c804317d4898400b8426002c093802102ca17cc25d83b90b16083c630803500c61cf43c082a70182143c78190b900820fa460f8465115619cc45a8c76854f00d403187370a9a12143ab8c850f6631fa107c3b90b16154c107800701823c0c01885a4800f083c1898007226a01920b2cc6b02ca31f2148cc430f6631220c7c41507da2d0c39e8c6d0f021ecc7ec8c728043002c1488035042617cc093870322820a9c170919d21720fa4031873f0e5a3b540c78c1f18ee050401042e185d6330a153c00b006a049c81b83130e7a307c63f876b1f590a4610985f3024e0ee4630820f0e0630748a08c6d028213bc5c242138522002a0dec73d0ed60342054c1bd206d026665589a11f62330a024c3b90e6e1d0c877873d0ed61cec3a88ea1006a04e404c900b1e2e01f40b5926124da02a4024844104260a6415342b986d61a9c1b64127824e002a00ac4770cfa078c22b8515213e03ac1b289fc801f0ee402a854d031a3f045fd84d117e900365e98ca2801736340058015001e00bc00684bb0082059c1b6836b1e060fa45f38ad917ee2fa476a877f0f0249d480e8bed12ce2f8a128c36700aa) (ReplayFast.packedGroup 6 0xf220c0c03d103606ec88581e30302063c0118184831f050425781bb008d06161678231052d06061d682310471058e008805108860f140b1816582ae21b20b1c05b053600f440d910b1fb608dc121881d10d2427c81691c1099a23fa068c76f01470044381800308c200442f19141000601342f191410146411c7cd8bf48147036c5f040118146004464640a38022091c05180111922001c649816501a212ec5828861111e460484184e107d2058c0b38c8724ea3efc3ea8e511caa36aa0b3d18107e6223c01e836d0a0a144c2ed83bf0322022c43f86870d6a070c94d85aa82c7460401e836d0a0a144c2ed816301620c7c304416581a2001c0b28bbb007a2c146c687b306da460464a84f50cea38d40c082a70ae236bc3fd87812475059658280d10166051e14d813d8bb6064404540d1800e034409e8d7b004e397209ec3bf007a02cc582886106da144c8c083fd07be0e8c2a5813d1ca2009c6bb413d8766094464740d1800e324c059829b01c600f45828d8d0bb621843d9836d0a2614148c09083192a1a7c27a82b107d219d42a58c8906ce0ecc0388c2118c630e406d82e10222278a051c0110006001c2ca8ce4808f3e5c7f54011802210a40088047010a001c75e8cc8808f00440018bf68023004400180a30ede000c5f9800301461dbc00180a302ce034456c804700821e0c1b6836b17f618dc1f98fa317c648ec3ea87430de201ec5f7408b808204f2023c0a317c2011c1f680db097600dc3c18bfb02be3f645f187dd0fb21f7c227872d0ea21db45f4889102da065404a808a825f19f433a800c81a3000c0518bf500f6411c5f7840321d101be02d802f010a00f40378ecb03ce04bc05fc319032e4602051c007197e001c25d8015218600bc042803d1d96079c6388c2f0192328200ac00717f1004600580030022096c23084bb0146038c0dd83a9043611dc00a80c9045d028e4c6847701320d1c051831481330f143d5401180f60f1c12d86230599000e00880070006061472f400381a2004400185f3017e1c0c8a08098817f004403d80be81a3034400880bf00f632f43ba8caa81a336340018011017e01ec068414380820a6c09ec36d1d5e0daa068c0bf01a23114227813d19560d9c1d9804b197a31bc61684bb006a105483b8c810e721cfc1c9819500c204dc39689c2827b01745948b2b00820c6414d814706d5034665583b3009631bc66180350e6902fe0038cc8813706442334011800602fc008805f01a2026c09c813d011230840b287e1191e23ac646413d8006004405f80d10136063c6c68457077e178c1e884a10286307409e90a5206d063e03d8139031e00cc3f08f8b194d063e61487751849050e06d81bd0829026e02f85950136178c60c81652282310a04dc0e300be04b46c68c41183212ec04d83ed01b610544ed8c430e7a13443c08fd91891034638180bf01a23634001805f0b2a036402881e118d6288465340d9808212ec21e918d06d503460088003188201041b6836b07d22dbc27a84bb034e0a4205fc0110006001c05f80d1024e036406b40dd8712205461740d981b20b740c540d9800e12bc0b282a51acd03460018703017f017c00380d101c6049c0968cbf000e12ec6c680c513b609f404d8d670e7a062c1f6878109a202fa06bc007192503466c680d0817b035c04a83e901790346003827d01a2062c1db8313197d0346003827d0e7a1e0465f8041000e12ec3d9836b07d2407405fcfd91bb102a625d80c4802336340a18051017e004406881651852008c60e83590151034600880510006017c2ca888f01a2036c09e40d1911e12840f085e301b204f420a873d0ed63f3c06e844f228231f46358ca7032a3e841b3804b01a1037665d8c6d01ba31fa09ecc29099630aa06ec115032a27247d040d98942038c02f81fd13f201944e7873d026a11b43b588fd099627f40b886e9198d0046071805f002202244db88748023004404dc3b716860c4c81b8c1c8023000c02881e101da01540df82d300ca026c39b80d901b603740e0874306b230945738c1f06ce0ecc6f58551041a01843cd82090021026e25d845701da017c03281d70e6e1cec39e8137027e04f43a187510ed61e040b881dd0f06026c019818f07da22442328fd906f202540098c8504ba18747d082650681026e60e8359184a2b9c60f8c3106ce37ac7ec833d00c208241f5809a83bb12ec032873b0ea2075c09b8c6d185631fc01a90771122065421a89c0837f12ec22b80e300be04d40fe8065139e1cf406d842b0f0249d461140bf80a2050c0018007192602fc0038127037e12bc0a081d79de201920dfc0070be6068c8a08cc48347001c65f40c19b12030471440f39b0e388c8a28e62817f001c09384bb04fa1cf43b5816d026e001c22b827d0e7a1e041f2805d01e6062c1de844f06321e9405f8369032f2e547e5418b800e331205fc05d0a0a144c7bc80bf07460dac2b1801f2435049e06d8c2e81e712ec07983e907da0da40938d7c82c7176c0c889668287058c0a1818580be022475e800282c7001c64981439b1a050a0a3c55f0929050e0018143028e0efc02e80410e0601441b6836b0a260fcc58f8bbe828f12ec2f1804100a20db41b5888f09ea0fa41558b6f21ba01041b583e906da3f64232800d0ce6259c32286470b222cda0a1c0070e06)))) (q (q (ReplayFast.packedGroup 6 0x24602380031b1a035c0588cc318da024463f40b1808e01cc06b80b300061c0c0588623192e202465540b1828212bc020805b050a326c58f836d0a26141414380b11881035e3a58b8c81a304e443240cf97e61ccc65340c580ca0f9464e40bd840605041db843700fa3bbc3a240b3804a011c001822500e6016c01c812304a6051c0398047024600e401282530c9a000c43080bd198632040598cab02820e4c8ac87e71e8502f632680bd018a31fc3118c78818b19340918039017a115c1298225080202440b38c72817b02f4048870318f902f63818c6a8123154410184871e2232a43968141076e1fb2039c0d7004901c691d87d7149900960238003044a01cc048802508ee01c488180bd097603143b387590ef6033c1c089910831033e42a867d050606d2062c4bb04ee0d1a05ec3d710c2033a038c429004a000c112809108ee0cd4039825b097619f40fd80fa804b000c1128091008e2954214800300e6096c112809101a201c4062822508c21fac12a84b109560092038c0d10006011c039825b00e212ec0398047000603c409c843d08c202f40eb40f1844a0d54252845d0fd600941a540d18006011c039825b0976001c0688003008e089408681f9101d034608682d3044a0244052819f04da24b40af84de819f0cd41a6826702721bc43a3876b111a21f2062c4bb044a07e40678961027224dc0dc895f01a210f425d80c5082e3ba2038c0f106ce0ecc02580710e661ed41c1407188ba111c2a8807081e312ec1448327027210f406280bd81e202f4774415f88f624a449684e50d9a1ae449a815f12560cec1988261074e1aca0afc6cd0e2a0a74498415d8216027417882e5017605e489d40fb92ba25841ba896481bf08940fc892481a3111c10f84870511033e1938383090e0d5a04dca1b0fae09da039c703008f000c02380730136033c06f8c2d0f06034461440df877e063a067c0cf008e037c6148c2b0c46309206fc0df0135039e6148c2b0e4e307a067c0730136000c02380e3044a06040ac803d00b60efc0268285230244f45748c2b184a119c25781410806299204dc0d700e7011c1d4404987ca0192023c003013603ec023804900e6016c8c080cf1da618dc1fe844b0a96363405940cf819e3b4a039c0d70093011c07d809b01b6000c1f88bc90976057c1c0804908e63c1c2a5841900e621842104073840637ac26e874708461dac37e807280930fb425d80db20ee0de420a80e708761cf40cf876b0f020d8c0b8826308c9011e07d809b01b6000c023804900b600f414d80e3024a0a140ae84bb07da057c051878323022e540088ca30bb60db47d485b1189204444ef89d9083e27842c1853d13aa08b44e6415d824a036c3c1805b007a0a1414d85db1b1a0db44478505230216c40ae833f0b8e28242c1832a82bb391c73784871c49049601e8ed306d6033e31b83fd0c2a2182024c0d7008f026c06d8003008e096c25d83ed02be028c23b87f9068d011e00182250122038c07d809b01b6033c483812d0092011c18240498006036c0718225012203ec04d80cf0976245c27283ed0092109c09286cd08e20092092c6cd044a057423a8024819f036c1fc83d70902049420a873d0ed6120c294909d02a20f32023c44f09760f1406d840102ba0a2421c8da7008e1ae415d8137019d057683b838903b104961fc82670e660c1a07dc09b01f6330c0138cbc81f7026c06d800301c6049402d803d02ba037c1428cbb09760fb40af80a3193a310c01e805b0dfa04444eb8427172a3b4c31b80fb07f9057600180db0136038c092802701be064207dc3e11ece1fbc07d832502ba0a3c0ce8f1e832305042578047194d049606d822501123af426f8917095e12ec1e540d7800608942ca409b81ae0efc092809b031f110c265879910da061603591408137016c1df8003044a00f402685db1d7a0a1404d83d0830300f402d83bf08924abc7ed83a30136157c81683850c961914507416580d22792092c003044a022475e80d781ae038c06d8003044a024441e8125078a40ec01e8edf1da23f6c094831508ee080c19a890d122616a437d884d222d049606b80e301b6000c11280910c4a049206bc0e301ae0f1422180db00060894048883d2076058c18281651216055c0fc850700860a120b2c83d044a080c485890d03f607e42d192ad0322141a0b1c4b10045035e00182250122036c21480d70bb2138c0c28916824b073c0ac890881af07242e3891881a7132c221840d220903466188401183d02ce6408cab09ba31ba051c33523e101ce4ba847680230cfc33a88ae800701cc06b8011000601cc58280a308860f140b280b301c62c1408980231dbe034c04840b3960a115c17584cb0249028e008870300e6000c1238011136e038c05181590166056407189b7048e323c0a080d109ae0ce41b089e8816702cc58281291dbe026c64780d1895e05044f6409b877e0f3c04d9180814701cc0018247077e0044051910d0bb6064406640a3822602cc582916303ee35e458484490746157c1c282d510fd000e03980030112001c6728ebd042d01ce00880a301a201cc30f800a80e7034405180110016430c017807301c618a40ac8349000e33146388ca1185e050424d40d18146000c00a40a380221c0c06880a301c601440088163030212b20c2c4af098e) (q (ReplayFast.packedGroup 6 0x1ecc1b04075800e01d40d18091011d01d66c380751b15023e0138e8c80eb20246c44071801a00fc0398075077a08cc001802500e200fc0518335000e049c0038cc9188e04e40b587670a62320a03ac071004a000c0248007188e0344662407180e6003401f811300e2016c3d9821080e3003401f8073004a000c11280070352049c0718049066a044c4ea836106ba235c26b810701de276c4ec878f08362782024c007004a00fc650400d807e01cc0128003044a0224038809300ea04c40d1800d0976012419a892d0316023c05840758126000c0128073007e089404480a300ca1cf43b588eb00060cd40388025000e02cc0b784af198901c601280071992000c0128073007e089404480b50126003419a800700ca1cf43b5807100ea131c25d820f1d1501d6032873d0ed61cfc3d6816f026e01d465f4071800e03ec0b78141198900360038e63193e01c402487eb077a00341e940b580060894044807311d6024c001802500e600fc112808901460cd400380650e7a1dac05a84a1095e131c0658e90816b05bc0b881370ffa049a051c0071941024e012801480eb19f416f858480e3001c0628e62807f01cc0128003044a001c04980b9007e02ec091821d034612ec03a8139017a05646648c8300e2080c05a80a2817b089410e800706e2286205dc025012600fc05c81a3002a036403ac007188d00fe05c809d16d604347fd803f007201d405e80bb05d203e404540bd817200fc0398b6b00ba009405e83190332158a05ec003044a01cc01f80b9021a3b643268f6d21f200e403a815d004a0874049800701f608a41e78a4f1476089c513403f817204340018225007e41fc04480de807f02e40868b6b013a017403980250006089404480bd08fa18740aa88a301d2195413480bf007e0c642b184f109d606ca05fc22503f205a44ae8227129502f60128003044a42447b68221011202e40868093000e45ec05e918b07d2249c101832d05422dbc72440bd844a07e40b480dd126d02e60128007185e024c05c8073004a000c00380db017a32fc25d83ed0e52375400887b31bb102f6003802501b602f40ac80b301c624240b289ca817b00940038c2f025a039400140b9812601cc012805d017202fc0128007185e038c001822501b602f404480cd05ee242a05ec007004a024c06d80e3017201cc00182250112244c19f80bd0976245c2688ccc817b1ecc74540b98126009400180070172044409380e301d6361c6c58d89017a35d2075c225043a001c65f80270d2e274205cc0250126000c11280b901b603c407582f701c6022448540eb800608940448003004a024c07180f10172036c00382d312260cfc19880fd01d603dc4848141031503de07680f70d96244448f865f0b663ada07ec0db000e24541f68cbe81f712bc25d8e8281e3009404980030172039606d82250199037610181411c9103360448f908173001c6c38cd500923622049c7030125028e0038ccc812701cc0498129004a028c05c83bd0886132c0e288e702ae1a54345819b07ba3b4c0c28bbc8173028c049812901c6001c01281270157056405989ca814701cc0718007004a049c001834f199a0cfc26380a30996037450340a380e60d3c04981290006089405186ed0c6246e435482e5003e29d2051c003000e00940498073024e0d3c666833f01c6089410e910d000e28041018baf0199024e3818025000e30bc0518093065e01cc0128003044a001c06d80ab1baa222c7f88e8c8157001c01280a301b6024c1978073000602e407284150e7e1cec39e872d0ea21dac0b5909d027202aa051c09300e600940018225000e112408a834f0dda01b415980dd024e028a06ec34f022a1124956805d077a132c18c81c511ce1e640cd869b05ce0f742c380ff09d61782051c6ed022a112422b82d323da18c407e82e505ce27ec4f289fd13fe186c09f83a0812701cc0128003044a001c0518d8b01b6024c6ea813901c6022448488eb02b1024e1a78093067e3a4a051c025000e028c0788c2f00060cfc22b8073004a001c06d80fb025e1054019873f0e6e1cec39687430ea202ac09c80dd102a3e3c03e839307d208ac0e940ab8066001c6ec86951f560fa405580131fc23692097c073077a009400391bf19f103ee003802501b6000c198833f044a0564059808905a60894484892103e224e4101893705fa0bb4180893b127a251c32d82c1210e0b0a078c025000e30bc0518073004a000c00380db01720ef407284150e7a1dac84e816b027246fc6ec40e5800e036c66c813902d61d9c3b287590e860e3419940b9816605ac3b3876511de105466c882919ed02ce09c81411ba1028e0128003000e30bc06d80a3044a022408a8225120e47140f880e5124e0adc16d40a38006024e08a8225011224aa048c4bb01b60fb40514073800e00941c7404780b60a6c01c8d8d027a09e4142804f0a52211a012c091016600941df804700060894039805b01f608cc0af89430d4a03c4097899f149e01a476991811f52024c29d80b9141e0f8c135412f877e08cc02d815f0d4a0a6c01c847b044a3af41e7918107f60fcc09781670926191c2488147050a21fa0b3c34304f204f2097c6a5025e1f220afc5df09a207b20a3c491091a169c1bd412f999604bc66040fb8f060d82078c4c709763302058c1311255) (ReplayFast.packedGroup 6 0x24d40ad86db126100fe00c822500f6000402a8461059a0d9c1d9804b007e096c02182550cea12e402283a920320d1c21e824d00e61f7c853822e808b0fb44c2404386ce20bc1228315068e19cc2a8843d00e20e5201fc22500f60b341b3885b075200cc1848315082a018439b873b045e1c943a880430a2a07443638193026606ca011c2cd0e660c5200cc0191986008c1df8019000201242ed8d8d1d7a0f44780817d17ee32ac65e8c6f00962d0c01a87f306a5008e21480198032008c022803f19520134647403f876e01140118019000201a403b83bf0bb6093c4478f010942019c01f843716860b1403e8065112a1cf46248781048101f6025888f1d7a05f41df85db1e02076457f8b0101ce31dc188808a80cf36346338ca700ce32ba03bc3b70046006403481d9062901a60008247077e176c6c6824f111e3c0464a84a1191a318c033c4370cea00d485a404d8e6631fa022c02300920f1c3a58f0f170e0f0c27984830d8e1f9402283ff0a520134024825b045e10dc251903700ce1cda011cbf508c20124823802300322fac3938be8809314a4216402388c20efc00085db1e022fca00cc001009201a400c83c70046128c21b83b7044a01440f082cd06ce01cc117831500eb00d41b38437076e3fb47954073835e0c5423b8fed0faa06da011cb4307510066000804904b601cc052800100d21774112805100460b3425583c70766012c2018f7f068e112408490df081e0f9c6c6822f00320ddc28e80750892042486f822500a20d4492e81cd0a8e150c1578505177a441c0e5407583fa28c200cc04b06ce1ef400c831480e71c0c1d4406980021184024c3bf0bc6461a023c0030abe0e1201fc0cf18f90006003800118ba011c7a98047007e00968c98024808f01a402380490002313462d8c531b1a1dbc6258487189d01a60008c5b00023634023803f00aa315c5f28c4d1896314c01a83670766012c81b873f0e6e1cb43a180691fd9011e02480730ede460402d803f024a035c3c1829b02ce176c023407380921654112807a80e31e042124069886a49040ca8fed0e4a415421e8095113900fe01f8001000e317201fc03f007a016c0008049077e0db45798af713564602024c001049500fe003800118ba00fc0008af300022bdc12583bf0bb61c0c6c68023111e23f48a08c1b1896314c62c90370766012c2018f7f0e6e30cc3a187bb00ba11246f58feb06ee119c10081370a3a0dac2d6801f246d00fe0008be4801b23ac8a085e30111000e02e84490745000600191930001002e17d846e800300047a98002800301240068001000604b4005803f000200340248007024e038c001812d025605640598909233a0222024c0031ea60034000800700d2049c03880491b0e02a46b34049800e0034093800101c6000c034807500e617b44ef822500e21594287843313ba20343d884fd228a01240f489ce80eb001c1d5838b0e520d6a034c007001a049c07180750006000403480aa80eb003400383ab01b63e4a039c00d000e049c0664071800e336466a872919e900360018f530019009e1ef8026801b000c006802580ae0efc1fa8559202a3af42878431207a116411e90a30e120e42006c00300ae0efc1fa85592172268c81e400180063d4c001919300e2003422780070002000c0938025077a00542f38f032172143c81e801f00620fa42508cbf00c61cf43b5878102da119409b86730c3a030c2c44071801a000c01f802480d30ef4265903c807f23ac8a085ed011100960038001071d003600191930002009400a80070006049c03490b907d20034025803e80d3001c0008127004a00540058d8d0006001c13790b9001e13841f4928501e62dbc0604025821e00040038127004a00fc0258cac807f001c7cd8cc4804b1124000800b00060eec279826f21721a0417a400d9ce62dbc736400180ba000c2ac805707ea0efc1d18451089200341698001007a431c012836b004f42bc36883fc804b156402b805d077e0e8c2298f8707ea02740858323007d0006001855900ae01741df83a308a2114c21a8f8700d212ec000802720ee0094615402780063e1c2ac805700ba0efc1d1843508a61144224806900020fd48428b4f10720fd42ac858106d20094857400180060004013802517c101a6001855900ae01741df83a30892114422984351f0e32ec00184af028201a401287651f5a30a2000c14109762dbc1f2806900c61d94000841121d101a61db83f50e861f0403e848904021aac237403fa2760ca43e7400d801a464c00140258ab2015c1df83f5210a3a942818089044a0142006c0031ea60034112800300ae0efc1fa8f2e801b000c0068057004a1dbc643402583e61812006c0031f0e00340128c9d004e308a012c0030ab2015c02e83bf074611441fa908500a220e434c8430801b000c2ac805700ba0efc1d184491936000c2ac805700ba0efc1d1844908a20fd4842805110721a646464003800e000c012803f00e200340518335034612ec0348dd50f8a01da034c4bb000e026c6234049800e398c6da87291af90036039800d007e01a40858049077a0532024c003009201c40128007034633240038809198901a60248003004a01c403a807301c6001c0938335001a00fc1128093016201a404789f48163038c112808f1225024e07189d5011f))) (q (q (ReplayFast.packedGroup 6 0xef42678ec9088601740398079010a00a406a85c1040a0cdc03e88c71172231477b8187038a232417982d9118100a676482bf00fa0bbc45d88cf011a233401481830afa412a046c6f30dd6234477b88d2810b031c168910480fb081419b88c30636231203ccc870b8208142f388c680e7017407c8ca3192a081400a888500e3046c075406f90a2034c14586c480ab44140b988ea806f020404f86ad01e5001601b800501e500f604080f3013e01c404d40379ea603da017c3af1f81008e09d80728023004404f91791ea6006a00ac033040a076a008c47b002200541cb83bf077603cc065802300c213640849177205e2d9c785913d08062af4040401580220054224802e802b02fc03d801100ba0e8c00a802f80c2008e0178b43002d005626c8104802300447a9807b017e034406180150046018485c8d8d0a1e40440fa8eba80473d4c22b8037004603ca01bc0170022030c06883b5006d00ee5a1809a802b005c04385ed2296032c1d7801500c200ec01b80f28077005c79f88ad01721404040403780f2023a00ac5ed017e01ec88f81e5006e03cc05c809b21ca023a008c01100a200ec07780bf00c217b400a82f88077005c06884a3034a00be8c9809a802300bc02a8f5301620044079402f807600bc00b403b8ab20efc0bd83a2805f0efc1fa8559210a00bc03d88b300c100be1df802f049e0202017c1ef017240dc39e87810ab20fd4431867308b1005e7a980b080233d6c04740059dd600440028eb50fea1de4884808e800b03bc00281610076115c2a685650b1600bc00b806f007a03a407284a912a5005e002858b007600440b084570aca01bc01e809f0192030a008c0050076004404285bd1b1a3b4c27a80bd040a3acc3fa87ff0ef21e344a69175002e02347dc87b300f9021622b8161042a00f6042802f0c86159a008c00502c200ec22b854d0aca162c0088d8d0176031433e808500de01f421b80d88023001401d80111b1a02f2008c0111b1a02ea002c005007a3bd405a40058076001406784570166020c06e848b018502ce0598085005e159a06ec03b0cfa10f42a6808301b300f41b68721230213d42db83e9247e03ea067c0d51866039c861811d019e037433e803d01b23c743b940058b7a00ec08380c30cfa0014073843d0e41039e61990ff01cd001601d8d8d020e16f408680c301a2001401d410d819e02ec21e8844820f0e6c05a403b807601566c680b88077041c2c5805f0076058403080ef007a0db438185bd09ea038c000809b021a02042638055018604a476f89db043a023c1e7820514050436381800109ae17bc3d98a11095e027a083c29500c103f61df8f0101123a9207dc8f908b5032625480c88003000424f40f98002346207bc001182503ce0008c1481e300040a440ef8002301a075c0011a0d03a60008d0481cf000467d40e5800233fa06fc0011a9503760008d0e81b3000468540d78002345a06ac0011a1903460008bfe819f000468440cd800234da065c001181503160008d268187000460440c180022b7a05fc00115c102f60008d248177000469440b98002300a05ac001180102ce0008d1a816300045ef40ab8002351a054c0011ac102960008d3a8147000469a409f8002304204dc00117f9024e0008d3c811f0004602408d800234ca040c001182d01f60008d2e80f7000456e407780022d6a03ac00115b501ce151866c80e31ab41da84b524c501a600081c680cf0ef48df40618002303a027c04f074501562dc87ae809f189c0248498809b183c22680490eba1262024c44d153d011630985630895009e2e083371539008e44780270049006e2f383bd004610c200cc89b1d52222200ad011223500462de8a472376477a003c4c10021000600a9193008a005400c8001000e01346178c9300923c0c00d8d8d0bce42e41dd826f06fe0df478084d31e8214b40ea8444809332b4641804900661072026c045002a00042f680870a1e42e41af83a48093001c00c80151ea62fe201bc40910b60fdc450811b05f2027a00ac019000e33240228001006e1f1c00a4037802a00640008007008a43fc61780070002006400a804d008a46041f4803d0e5e363477a8049009e01547148c9d1ba200dc12f867d022d015600c8007195a2dfc623404f8032001c7418dcb1cc60dbc711404d807a0124597838f010643fc76982b90445012608f9101071d005600c800719920114000804909a603546c680150032001c6388c93206e1cfc39682d71905012e3ed84a68093005400c8007198a0edc02481451925012600a80451b1a001c00c8c71198a000404385f324a2452c65f8cad00ea320a00ac019002901160038019071d010e33a80448033006422f80190002009e0bd805709b20efc1fa85590746143c1b4836d0082009a011c4d31f5100660008019008610a401180190002010e0418ebc8047010c00c88310962218401182cc8087006400082470102240c4cd8edd100201ec117825b07520c541a384970599008e11784870629006600080190046134c447403f8cea12e4032873f0e7a1bdc3c08eb91df9008e2148019007e023423080490002091c12d8023096212ac78787e50a52120c02784070036054412a85c70cea12e428c804508ee010c1d44049848e0c540b187330599010e1388119125624b4499848d091e) (ReplayFast.packedGroup 6 0x22404088eb0fd60182003c00301ed000600180f7000e027c00280b100f602fc03485f3001a003c0309251016a363438180b9013600d4031873f0e6e1cb4750866d01a20174224834f022a023c07181950002415443582bb002a03fc1df80470051005605a809f010212d407980370a9a0ed42dc80150892045452d850d150a46ca00ac0050162014c06882ad087e1c5a007c0050162003c05a8007013e363405c803500c61cf43c08f3107d200461b580410075003e03485f3000a02c40298007013e021c8a58f99242e032c079846b01010036003809f000a02c40618d8d017200d40068061086e128c0d8400d80d217cc0069251016900366c680b9000a02c406190370e7e1cec3b887510e06026c00082c6800f001c07980050162003c040800d14c20182006c00f0102002c05a8069001a0ef426584c707a21c0c12180010205003e0a58068801b0014058800701e6002c05a8069077a23ac030802107a602042508043031a1a3c04d4007800e01a4007801501a20014058800b016a01a4006806100ca1f6c91d400f8ac2003c03d80bf0115003e00580b5000e131c00280b100d2178c04d804322820182003c069077a0084040400380063cd405c400380d2003c112800300223c0c8c990b900a202d4047801700ea02fc06080f30062026c1f4855300320e641ce9011207a018425080011686018c0d681d70e7e1cec39e80d1026e001a00ccf03003a000c00780f3002e023c00880b50a1e464c2f384591e4a19cc0f48019228201fc07a803d01a1006604d80c304be02d40cf800500c204d400c80a124e6034418c809e8007015c0128081002e00d4007855907ea104c04380b50006030c88d81e900460182001c057001e104c04380b5002e009404082810ab20fd400d903700c21cf48a080030ed6027c1568258804b117c02b800f000a22b426b8024804719ec33990b30982218c8d2809f1f0e034200dd0370a02130433c873d013e1e047c391a501a1005602e8318801f001400780110111004e00280b0801f004400291931d7a006c00740078e5a1d443b580ed01b60fb425d8891015a05b40b880950026025c14c830f020203c415d876303be082c3a64005800e01a4077876f0009001e00a8f5301ee01a40028083016a009c030802b01a200b404d800107da008c003809f0f060202016c069000a01ec05f805b0286009c030802b01a210f47a980f7002a01a404180b5000a01ec04f8861055a032c8ed8367075e47d4047402b9ea6009c030802b011e03dc034855100b2044400a8083016a001401680e30136000409283ed10d6032c00380810f0600bc04f402d805601ec05f82748057009c0308f5301ee00540348083016a001406183350cfa024404d80390216026404e809f11ea216447b402780d202fc03d8005077e009c02d84672301009e034888f000900560348ebd0009002e034801500d2002c013805f003500a600f836a801703dc034802701de002c01f87b30101009e1f780688017009c005806700d1009e12d87b30017002c03040158f8e02c2005c00b016221cc034400b801623ac034400b80d2021c0058443099e0ef43cc805f07a201ac00a81fb024200b4917802907ba009a014c3bd0886223c0cd401580d2005400584cf088600a40bb802b02fe0624882922f073e0b443308633016e0c0c3504029899e22f4217886e804f1a2c02f852703f1005603483bd099e110c1d180270abe20141e8806b0b42441424c81730029009e03484cf077a110c1d1800b07a201ac01380290ac613b427580ae8053133c1de8443009e00a41d14027899e01a400580268053183402480550029009e1de8443009e0134022806e802b110c1de8799004d002e005801500da029200ac01521c2002c0668069077a133c76480a301260cdc221858b0b8200a403885e711b501c62678175030644143ca80a7035500a691788930afa220a00ad0e10016033403483bd099e3b240518093066e01dc2218799074608642ae86270ab602942e0801500f2009e47383dd158500561de8443074601dc3cc801520223eaa00ac5750491002e03490e1004e0b8c1de8015001600a410c855d0152037c06b86c5057e0c840394029802a4384014806d01bd00a603484cf077a3b24870802705c60054005802900db133c22f4029815202ac06b833705de0afc46688bb1e660c8411d82a91e0a412a005c01500d2438401382e3077a133c764910502a600a4005806d01bd002e1fa800a80db02a405580d7066e0bbc15f8175119900a600a806921c2009c17184cf0886086405480df01ae0afc039807900da0ad2013c3bd05920b2c1929104802b438403483bd099e3b242c5821d005215740138015059206840a79104804f0ef42218029074643842678ec9190e328c2e08205004e179c53540278aee450200ac2e300d20ef42678ec90b16087401380f9192a0afc102801500e228da013c2e300d20ef422184cf1d92162c10e80290746009c15f807300f248bc2bc8a2e80f30ef4221818302ea412c88283210a7d01ce22184cf00d20ef40398a7914ee1bcc3758a7b0aea29f2039c069077a133c22183a30aee3ea2013c3bd08860e8c2c584cf1d920354102833700e6009c2bb8a6680e70ef422183a3099e01cc2ba87950af21e3c36b407388860c744754029a1c2)) (q (ReplayFast.packedGroup 4 0x14058875f0015004600480b5000e3be4007c00f00c1002e006809a80130014058800b013e01a4003800f00c20044004834f01360384068401180d200140008161011202c4077800301ee02042e3833f0cd63af4079400f800a02c4005809f000e0042006c0071719002626b9092800f01a40068003000e00248fe8cc88013001c006854d01e5001e005809f000e003c00680090b7a03ca004c00d01e6004c00483f7002a0d9c00b80b509b2026c0198785053e034200bc013001e00241fb801709ea15b43fa87ff0ef21d0420a82bd183d005e009800b002a0dcc89e80530002000c002889f06da007c01880630e6e3d741d880d1002e07fc257840315162a241e7895e802f002c00a8373001244f400680010006001408a834f0d5207e45428a3508fe28c200ac0cb00d2002c04f8015000603dc00b851d076a003c00985bd0a56023a00bc00b0859002600280b100c20fa400580030012330c78487df0e8240dc2ff400980c20fa400480630e7a1e04784800b013d002600a806100a6002c00480350dde15341f483b51f81005600680f2801f0004077400d801a01a400280010b2900361f4801300d20efc005809f000603dc00080050bb6093c6c680fd010202e4030804b206d002e00280b100d21ecc003800b016a01a4000800501de) (ReplayFast.packedGroup 2 0x23c00780090186000c07b8551000a02c400080ef00d2003404d84150e7e1bdc005808109ae000c07b800101de01a4003888f06d24524079400b8b8e1d82004c00301ee154400280b1000203bc0348007001202d400880810b8e002c03084d908f219cc89c856e8017000c07b800101de004404085c70aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26737 : (runProg 6 (evenMask 217) (s26737,get4 s26737 0) p26737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z4968,Z1148,Z1148⟩,⟨(R u44 Z2171 44),(R (R (R Z6733 u4 4) u68 68) u71 71),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2931 121),Z7474,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z393,(R Z4122 u14 14),Z393,Z393⟩,⟨(R u91 Z1382 91),(R Z5458 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,(R (R (R Z6815 u4 4) u68 68) u85 85),Z2398,Z2398⟩,⟨Z3181,Z7834,Z3181,Z3181⟩⟩,⟨⟨Z670,Z4722,Z670,Z670⟩,⟨Z1546,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1546,Z1546⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z7045 u71 71),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3297⟩,⟨⟨Z815,(R Z4831 u8 8),Z815,Z815⟩,⟨(R (R Z1815 u97 97) u100 100),Z6262,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2800 u102 102),Z7267,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u71 71),(R Z5071 u14 14),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6752 u4 4) u68 68),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2951 57),Z7554,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4198,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),Z5628,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,(R (R Z6837 u4 4) u68 68),Z2435,Z2435⟩,Z3206⟩,⟨⟨Z713,(R (R Z4751 u8 8) u14 14),Z713,Z713⟩,⟨(R u91 Z1586 91),(R (R Z6009 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),(R Z7076 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3315⟩,⟨⟨Z898,(R Z4853 u8 8),Z898,Z898⟩,⟨(R u101 Z1903 101),Z6394,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2834,(R Z7324 u85 85),Z2834,Z2834⟩,Z3579⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3978 u8 8) u14 14),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1242,(R Z5119 u14 14),Z1242,Z1242⟩,⟨(R u37 Z2296 37),(R (R Z6773 u4 4) u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7609 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z510,Z4370,Z510,Z510⟩,⟨Z1469,Z5834,Z1469,Z1469⟩,⟨Z2451,(R (R Z6873 u4 4) u68 68),Z2451,Z2451⟩,Z3257⟩,⟨⟨Z733,(R Z4777 u8 8),Z733,Z733⟩,⟨Z1628,(R Z6050 u85 85),Z1628,Z1628⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7110 u71 71),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3380⟩,⟨⟨(R u91 Z977 91),(R Z4899 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1995 101),Z6526,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2868,Z7374,Z2868,Z2868⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4035 u8 8),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1328,(R Z5210 u22 22),Z1328,Z1328⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R Z6793 u4 4) u68 68) u85 85),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3132 121),Z7699,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z603,Z4546,Z603,Z603⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R (R Z5960 u4 4) u68 68) u71 71),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R Z2484 u108 108),(R Z6969 u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3274⟩,⟨⟨Z777,(R (R Z4806 u8 8) u22 22),Z777,Z777⟩,⟨Z1656,(R Z6134 u71 71),Z1656,Z1656⟩,⟨(R u101 Z2740 101),(R Z7172 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3449⟩,⟨⟨Z1132,(R Z4918 u14 14),Z1132,Z1132⟩,⟨(R u121 Z2100 121),(R (R Z6714 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2894,(R Z7411 u85 85),Z2894,Z2894⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1160,Z5008,Z1160,Z1160⟩,⟨(R Z2217 u108 108),(R (R (R Z6737 u4 4) u68 68) u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z7481,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),(R Z4139 u14 14),(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u91 Z1387 91),(R Z5481 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,(R (R Z6820 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3192,Z7841,Z3192,Z3192⟩⟩,⟨⟨Z701,(R Z4734 u8 8),Z701,Z701⟩,⟨Z1553,(R (R Z5984 u4 4) u68 68),Z1553,Z1553⟩,⟨(R u98 Z2573 98),(R Z7054 u71 71),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3302⟩,⟨⟨Z820,(R Z4836 u8 8),Z820,Z820⟩,⟨(R u37 Z1879 37),Z6294,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2805 u102 102),Z7285,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1208,(R Z5084 u14 14),Z1208,Z1208⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6758 u4 4) u68 68),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2973 121),Z7559,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z480 u14 14),Z4218,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1421 91),Z5736,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,(R (R Z6851 u4 4) u68 68),Z2439,Z2439⟩,Z3210⟩,⟨⟨Z717,(R (R Z4755 u8 8) u14 14),Z717,Z717⟩,⟨(R u91 Z1596 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2626 116),(R Z7084 u71 71),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3321⟩,⟨⟨Z914,(R Z4857 u8 8),Z914,Z914⟩,⟨(R u37 Z1960 37),(R Z6418 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2847,Z7335,Z2847,Z2847⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3994 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1253,(R Z5131 u14 14),Z1253,Z1253⟩,⟨(R u101 Z2311 101),(R (R Z6778 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7625 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4414,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),Z5852,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2455,(R (R Z6881 u4 4) u68 68),Z2455,Z2455⟩,Z3262⟩,⟨⟨Z750,(R Z4783 u8 8),Z750,Z750⟩,⟨Z1640,Z6068,Z1640,Z1640⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7122 u71 71),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3388⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R Z4903 u8 8),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u36 Z2016 36),Z6618,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2875,Z7385,Z2875,Z2875⟩,Z3670⟩⟩,⟨⟨⟨Z287,(R Z4050 u14 14),Z287,Z287⟩,⟨Z1345,(R Z5424 u22 22),Z1345,Z1345⟩,⟨Z2367,(R (R Z6798 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z3142 121),Z7782,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4614,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1531,(R (R Z5964 u4 4) u68 68),Z1531,Z1531⟩,⟨(R u57 Z2493 57),Z7004,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3279⟩,⟨⟨Z796,(R Z4814 u8 8),Z796,Z796⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6162 u71 71),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2764,Z7194,Z2764,Z2764⟩,Z3471⟩,⟨⟨Z1136,Z4926,Z1136,Z1136⟩,⟨Z2117,(R (R (R Z6718 u4 4) u68 68) u85 85),Z2117,Z2117⟩,⟨(R u116 Z2898 116),(R Z7420 u85 85),(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1167,Z5038,Z1167,Z1167⟩,⟨(R u44 Z2224 44),(R (R (R Z6743 u4 4) u68 68) u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2941 121),Z7503,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),(R Z4162 u14 14),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u91 Z1391 91),(R Z5492 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2416,(R (R Z6826 u4 4) u68 68),Z2416,Z2416⟩,⟨Z3198,Z7848,Z3198,Z3198⟩⟩,⟨⟨Z705,(R Z4739 u8 8),Z705,Z705⟩,⟨(R u27 Z1560 27),(R (R Z5995 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2580 116),(R Z7060 u71 71),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3307⟩,⟨⟨Z827,(R Z4843 u8 8),Z827,Z827⟩,⟨(R u37 Z1883 37),Z6326,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2811,Z7301,Z2811,Z2811⟩,Z3564⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z5094 u14 14) u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u44 Z2242 44),(R (R Z6763 u4 4) u68 68),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),(R Z7572 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z485 u14 14),Z4239,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1425 91),Z5749,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,(R (R Z6857 u4 4) u68 68),Z2443,Z2443⟩,Z3234⟩,⟨⟨Z721,(R (R Z4765 u8 8) u14 14),Z721,Z721⟩,⟨Z1614,(R (R Z6023 u4 4) u68 68),Z1614,Z1614⟩,⟨Z2646,(R Z7092 u71 71),Z2646,Z2646⟩,Z3331⟩,⟨⟨Z932,(R Z4885 u8 8),Z932,Z932⟩,⟨(R u37 Z1970 37),(R Z6446 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2856,Z7344,Z2856,Z2856⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z4006 u8 8),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5142 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z6782 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u116 Z3089 116),Z7655,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4498,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1499 u85 85),Z5872,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2469,(R Z6899 u71 71),Z2469,Z2469⟩,Z3266⟩,⟨⟨Z757,(R Z4788 u8 8),Z757,Z757⟩,⟨Z1646,Z6094,Z1646,Z1646⟩,⟨(R u37 Z2710 37),(R Z7147 u71 71),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3415⟩,⟨⟨(R u116 Z1028 116),(R Z4907 u14 14),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2058 u100 100) u102 102),Z6680,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u116 Z2886 116),Z7390,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3694⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4078,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1356,(R Z5432 u22 22),Z1356,Z1356⟩,⟨(R Z2376 u102 102),(R (R Z6804 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3150 121),Z7788,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z640 u14 14),Z4642,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1537,(R (R Z5969 u4 4) u68 68),Z1537,Z1537⟩,⟨(R u121 Z2532 121),Z7013,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3283⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4821 u8 8),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6178,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7215 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3495⟩,⟨⟨Z1140,(R Z4952 u22 22),Z1140,Z1140⟩,⟨Z2150,(R (R Z6723 u4 4) u68 68),Z2150,Z2150⟩,⟨(R u116 Z2903 116),Z7429,(R u116 Z2903 116),(R u116 Z2903 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1183,(R Z5059 u14 14),Z1183,Z1183⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6748 u4 4) u68 68),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z411 1),(R Z4182 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),(R Z5507 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R (R Z6831 u4 4) u68 68),Z2429,Z2429⟩,Z3202⟩,⟨⟨Z709,(R Z4747 u8 8),Z709,Z709⟩,⟨(R u27 Z1572 27),(R (R Z6005 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2586 98),(R Z7067 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3311⟩,⟨⟨(R u65 Z859 65),(R Z4848 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1896 101),(R Z6350 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2827,Z7314,Z2827,Z2827⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1231,(R Z5104 u14 14),Z1231,Z1231⟩,⟨(R u37 Z2281 37),(R (R Z6767 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R Z7597 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z504,(R Z4314 u22 22),Z504,Z504⟩,⟨(R u91 Z1430 91),Z5795,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),(R (R Z6862 u4 4) u68 68),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3245⟩,⟨⟨Z726,(R Z4770 u8 8),Z726,Z726⟩,⟨Z1622,(R Z6030 u71 71),Z1622,Z1622⟩,⟨(R u116 Z2682 116),(R (R Z7099 u71 71) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3373⟩,⟨⟨(R u27 Z941 27),(R Z4892 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1974 37),Z6486,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2861,Z7364,Z2861,Z2861⟩,Z3620⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4026 u8 8),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5174 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2341,(R (R Z6788 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u57 Z3106 57),Z7675,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u44 Z572 44),Z4526,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1507,(R (R Z5956 u4 4) u68 68),Z1507,Z1507⟩,⟨Z2476,Z6930,Z2476,Z2476⟩,Z3270⟩,⟨⟨(R Z772 u71 71),(R (R Z4799 u8 8) u22 22),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1651,(R Z6114 u71 71),Z1651,Z1651⟩,⟨(R u101 Z2729 101),(R Z7162 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3443⟩,⟨⟨(R Z1065 u22 22),(R Z4913 u14 14),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z2063 u100 100) u102 102),Z6702,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u116 Z2890 116),Z7397,(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3745⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4107,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1378 91),(R Z5447 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u102 102),(R (R (R Z6809 u4 4) u68 68) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3174,Z7805,Z3174,Z3174⟩⟩,⟨⟨Z665,Z4670,Z665,Z665⟩,⟨Z1541,(R (R Z5973 u4 4) u68 68),Z1541,Z1541⟩,⟨Z2559,Z7036,Z2559,Z2559⟩,Z3293⟩,⟨⟨Z809,(R Z4825 u8 8),Z809,Z809⟩,⟨Z1811,Z6202,Z1811,Z1811⟩,⟨Z2788,Z7232,Z2788,Z2788⟩,Z3517⟩,⟨⟨(R Z1144 u85 85),(R Z4962 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2162,(R (R Z6729 u4 4) u68 68),Z2162,Z2162⟩,⟨(R u57 Z2915 57),Z7439,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1151,Z4975,Z1151,Z1151⟩,⟨(R u44 Z2175 44),(R (R (R Z6734 u4 4) u68 68) u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7476,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z394,(R (R Z4130 u14 14) u22 22),Z394,Z394⟩,⟨(R u91 Z1383 91),(R Z5460 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,(R (R (R Z6816 u4 4) u68 68) u85 85),Z2401,Z2401⟩,⟨Z3183,Z7835,Z3183,Z3183⟩⟩,⟨⟨Z698,Z4726,Z698,Z698⟩,⟨Z1547,(R (R Z5981 u4 4) u68 68),Z1547,Z1547⟩,⟨(R u116 Z2568 116),(R Z7047 u71 71),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3298⟩,⟨⟨Z817,(R Z4833 u8 8),Z817,Z817⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6264,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2802 u102 102),Z7269,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5074 u14 14),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2233 44),(R (R Z6753 u4 4) u68 68),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2953 57),Z7555,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4202,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z5630,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2436 44),(R (R Z6838 u4 4) u68 68),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3207⟩,⟨⟨Z714,(R (R Z4752 u8 8) u14 14),Z714,Z714⟩,⟨(R u91 Z1590 91),(R (R Z6010 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2619 u52 52),(R Z7079 u71 71),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3316⟩,⟨⟨(R Z904 u22 22),(R Z4854 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6398,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2836,(R Z7326 u85 85),Z2836,Z2836⟩,Z3589⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z3982 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1243,(R Z5120 u14 14),Z1243,Z1243⟩,⟨(R u101 Z2304 101),(R (R Z6774 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7620 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨Z1470,Z5849,Z1470,Z1470⟩,⟨(R u44 Z2452 44),(R (R Z6875 u4 4) u68 68),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3258⟩,⟨⟨Z735,(R Z4780 u8 8),Z735,Z735⟩,⟨Z1629,(R Z6052 u85 85),Z1629,Z1629⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7112 u71 71),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3382⟩,⟨⟨(R u91 Z980 91),(R Z4900 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),Z6589,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2869,Z7375,Z2869,Z2869⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4038 u8 8),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1329,(R Z5215 u22 22),Z1329,Z1329⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6794 u4 4) u68 68),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3136 121),Z7721,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4550,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z5961 u4 4) u68 68),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R Z2486 u108 108),Z6974,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3275⟩,⟨⟨Z783,(R (R Z4809 u8 8) u22 22),Z783,Z783⟩,⟨Z1657,(R Z6138 u71 71),Z1657,Z1657⟩,⟨(R Z2748 u85 85),Z7176,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3463⟩,⟨⟨Z1133,(R Z4919 u14 14),Z1133,Z1133⟩,⟨(R u121 Z2102 121),(R (R Z6715 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2895,(R Z7412 u85 85),Z2895,Z2895⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1161,Z5029,Z1161,Z1161⟩,⟨(R Z2219 u108 108),(R (R (R Z6739 u4 4) u68 68) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),Z7486,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),(R Z4142 u14 14),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u91 Z1388 91),(R Z5484 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R (R Z6821 u4 4) u68 68),Z2411,Z2411⟩,⟨Z3194,Z7842,Z3194,Z3194⟩⟩,⟨⟨Z702,(R (R Z4736 u8 8) u22 22),Z702,Z702⟩,⟨(R u27 Z1554 27),(R (R Z5986 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2577 98),(R (R Z7055 u71 71) u85 85),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3303⟩,⟨⟨Z821,(R Z4837 u8 8),Z821,Z821⟩,⟨(R u37 Z1880 37),(R Z6298 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z7290,Z2806,Z2806⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,(R Z5086 u14 14),Z1210,Z1210⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6759 u4 4) u68 68),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2974 121),Z7564,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z481 u14 14),Z4222,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1422 91),Z5737,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2440 44),(R (R Z6853 u4 4) u68 68),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3211⟩,⟨⟨Z718,(R (R Z4757 u8 8) u14 14),Z718,Z718⟩,⟨(R u91 Z1597 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2627 116),(R Z7087 u71 71),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3325⟩,⟨⟨Z927,(R Z4858 u8 8),Z927,Z927⟩,⟨(R u37 Z1961 37),(R Z6438 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2853,Z7338,Z2853,Z2853⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3995 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,(R Z5135 u14 14),Z1254,Z1254⟩,⟨(R u101 Z2313 101),(R (R Z6779 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7630 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4442,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z5869,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2463,(R (R Z6882 u4 4) u68 68),Z2463,Z2463⟩,Z3263⟩,⟨⟨Z751,(R (R Z4784 u8 8) u22 22),Z751,Z751⟩,⟨Z1641,Z6070,Z1641,Z1641⟩,⟨Z2700,(R Z7126 u71 71),Z2700,Z2700⟩,Z3390⟩,⟨⟨Z1016,(R Z4904 u14 14),Z1016,Z1016⟩,⟨(R u36 Z2028 36),Z6653,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2879,Z7386,Z2879,Z2879⟩,Z3689⟩⟩,⟨⟨⟨Z290,(R Z4051 u14 14),Z290,Z290⟩,⟨Z1347,(R Z5427 u22 22),Z1347,Z1347⟩,⟨Z2368,(R (R Z6800 u4 4) u68 68),Z2368,Z2368⟩,⟨(R u121 Z3143 121),Z7784,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4622,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1533,(R (R Z5965 u4 4) u68 68),Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z7008,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3280⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4815 u8 8),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6166 u71 71),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2774 u38 38),(R Z7202 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3472⟩,⟨⟨Z1137,Z4929,Z1137,Z1137⟩,⟨(R u44 Z2118 44),(R (R Z6719 u4 4) u68 68),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2900,Z7423,Z2900,Z2900⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1168,Z5039,Z1168,Z1168⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R (R Z6745 u4 4) u68 68) u71 71),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2942 121),Z7506,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z405 u68 68),(R Z4174 u14 14),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u91 Z1392 91),(R Z5493 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R (R Z6827 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3199,Z7852,Z3199,Z3199⟩⟩,⟨⟨Z706,(R Z4740 u8 8),Z706,Z706⟩,⟨(R u27 Z1564 27),(R (R Z5996 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z7062 u71 71),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3308⟩,⟨⟨Z830,(R Z4845 u8 8),Z830,Z830⟩,⟨(R u37 Z1885 37),Z6330,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2813,Z7302,Z2813,Z2813⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1228,(R (R Z5100 u14 14) u22 22),Z1228,Z1228⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6764 u4 4) u68 68),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2978 121),(R Z7573 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z497,Z4242,Z497,Z497⟩,⟨(R u91 Z1426 91),Z5750,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R (R Z6858 u4 4) u68 68),Z2444,Z2444⟩,Z3236⟩,⟨⟨Z722,(R (R Z4766 u8 8) u14 14),Z722,Z722⟩,⟨Z1618,(R (R Z6024 u4 4) u68 68),Z1618,Z1618⟩,⟨(R u116 Z2674 116),(R Z7094 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3339⟩,⟨⟨Z933,(R Z4886 u8 8),Z933,Z933⟩,⟨(R u37 Z1971 37),Z6461,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2857,Z7347,Z2857,Z2857⟩,Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4014 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5144 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z6784 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u116 Z3096 116),Z7661,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4506,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R (R Z5875 u4 4) u68 68),Z1500,Z1500⟩,⟨Z2470,Z6909,Z2470,Z2470⟩,Z3267⟩,⟨⟨Z760,(R Z4795 u8 8),Z760,Z760⟩,⟨Z1647,Z6098,Z1647,Z1647⟩,⟨(R u37 Z2716 37),(R Z7158 u71 71),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3417⟩,⟨⟨(R u116 Z1033 116),(R Z4908 u14 14),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z2059 u100 100) u102 102),Z6682,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z2887,Z7391,Z2887,Z2887⟩,Z3696⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4090,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1357,(R Z5436 u22 22),Z1357,Z1357⟩,⟨(R Z2377 u102 102),(R (R Z6805 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨(R Z642 u14 14),Z4659,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1538,(R (R Z5970 u4 4) u68 68),Z1538,Z1538⟩,⟨(R Z2537 u97 97),Z7015,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3284⟩,⟨⟨Z805,(R Z4822 u8 8),Z805,Z805⟩,⟨Z1765,(R Z6182 u85 85),Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7219 u85 85),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3496⟩,⟨⟨Z1141,(R Z4953 u22 22),Z1141,Z1141⟩,⟨(R u98 Z2152 98),(R (R Z6725 u4 4) u68 68),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u116 Z2904 116),Z7432,(R u116 Z2904 116),(R u116 Z2904 116)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z5060 u14 14),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z6749 u4 4) u68 68),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),Z7541,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z429,(R Z4183 u14 14),Z429,Z429⟩,⟨(R u27 Z1396 27),Z5521,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,(R (R Z6833 u4 4) u68 68),Z2430,Z2430⟩,Z3203⟩,⟨⟨Z710,(R Z4748 u8 8),Z710,Z710⟩,⟨(R u91 Z1580 91),(R (R Z6006 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2587 98),(R Z7070 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3312⟩,⟨⟨(R u65 Z866 65),(R Z4850 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1897 101),Z6366,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2829,Z7317,Z2829,Z2829⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1238,(R Z5108 u14 14),Z1238,Z1238⟩,⟨(R u37 Z2284 37),(R (R Z6768 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),(R Z7599 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z506,(R Z4322 u22 22),Z506,Z506⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨(R u44 Z2448 44),(R (R Z6869 u4 4) u68 68),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3246⟩,⟨⟨Z728,(R Z4771 u8 8),Z728,Z728⟩,⟨Z1623,Z6034,Z1623,Z1623⟩,⟨(R u116 Z2684 116),(R (R Z7105 u71 71) u85 85),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3375⟩,⟨⟨(R u27 Z945 27),(R Z4896 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1985 101),Z6488,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2862,Z7367,Z2862,Z2862⟩,Z3642⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4030 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,(R Z5189 u14 14),Z1307,Z1307⟩,⟨(R Z2350 u38 38),(R (R Z6790 u4 4) u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),Z7679,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u44 Z578 44),Z4538,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1513,(R (R (R Z5957 u4 4) u68 68) u71 71),Z1513,Z1513⟩,⟨Z2477,Z6951,Z2477,Z2477⟩,Z3271⟩,⟨⟨(R Z774 u71 71),(R (R Z4800 u8 8) u22 22),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1652,(R (R Z6118 u71 71) u85 85),Z1652,Z1652⟩,⟨(R u101 Z2732 101),(R Z7164 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3445⟩,⟨⟨(R Z1066 u22 22),(R Z4914 u14 14),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u57 Z2083 57),Z6706,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u116 Z2891 116),Z7403,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3746⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4110,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1379 91),(R Z5450 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R (R (R Z6810 u4 4) u68 68) u85 85),Z2382,Z2382⟩,⟨Z3177,Z7806,Z3177,Z3177⟩⟩,⟨⟨Z666,Z4710,Z666,Z666⟩,⟨Z1542,(R (R Z5974 u4 4) u68 68),Z1542,Z1542⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z7037 u71 71),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3294⟩,⟨⟨Z811,(R Z4826 u8 8),Z811,Z811⟩,⟨(R (R Z1812 u97 97) u100 100),Z6210,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2792,Z7236,Z2792,Z2792⟩,Z3519⟩,⟨⟨(R Z1145 u85 85),(R Z4963 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2163 98),(R (R Z6730 u4 4) u68 68),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2916 57),Z7442,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1152,Z4984,Z1152,Z1152⟩,⟨Z2207,(R (R (R (R Z6735 u4 4) u68 68) u71 71) u85 85),Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z7478,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z395,(R Z4134 u14 14),Z395,Z395⟩,⟨(R u91 Z1384 91),(R Z5462 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,(R (R (R Z6817 u4 4) u68 68) u85 85),Z2403,Z2403⟩,⟨Z3187,Z7836,Z3187,Z3187⟩⟩,⟨⟨Z699,Z4730,Z699,Z699⟩,⟨Z1548,(R (R Z5982 u4 4) u68 68),Z1548,Z1548⟩,⟨(R u116 (R u98 Z2570 98) 116),(R Z7048 u71 71),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3299⟩,⟨⟨Z818,(R Z4834 u8 8),Z818,Z818⟩,⟨(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),Z6286,(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52)⟩,⟨(R Z2803 u102 102),Z7270,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,(R Z5077 u14 14),Z1201,Z1201⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6755 u4 4) u68 68),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2955 57),Z7556,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨(R u27 Z1403 27),Z5634,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R (R Z6848 u4 4) u68 68),Z2437,Z2437⟩,Z3208⟩,⟨⟨Z715,(R (R (R Z4753 u8 8) u14 14) u22 22),Z715,Z715⟩,⟨(R u91 Z1591 91),(R (R Z6011 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2621 116),(R (R Z7082 u71 71) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3317⟩,⟨⟨(R Z906 u22 22),(R Z4855 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1958,(R Z6402 u85 85),Z1958,Z1958⟩,⟨Z2840,(R Z7330 u85 85),Z2840,Z2840⟩,Z3591⟩⟩,⟨⟨⟨Z88,(R Z3986 u8 8),Z88,Z88⟩,⟨Z1251,(R Z5125 u14 14),Z1251,Z1251⟩,⟨(R u101 Z2307 101),(R (R Z6776 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7621 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4378,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨(R u44 Z2453 44),(R (R Z6876 u4 4) u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3259⟩,⟨⟨Z739,(R Z4781 u8 8),Z739,Z739⟩,⟨Z1631,Z6058,Z1631,Z1631⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7113 u71 71),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3384⟩,⟨⟨Z989,(R Z4901 u8 8),Z989,Z989⟩,⟨(R u101 Z1998 101),Z6606,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2873,Z7376,Z2873,Z2873⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R Z4042 u8 8),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1330,Z5285,Z1330,Z1330⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6795 u4 4) u68 68),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3137 121),Z7770,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4594,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1528,(R (R Z5962 u4 4) u68 68),Z1528,Z1528⟩,⟨(R Z2487 u108 108),Z6980,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3276⟩,⟨⟨Z784,(R (R Z4811 u8 8) u22 22),Z784,Z784⟩,⟨Z1658,(R Z6146 u71 71),Z1658,Z1658⟩,⟨Z2753,Z7185,Z2753,Z2753⟩,Z3469⟩,⟨⟨Z1134,(R Z4922 u22 22),Z1134,Z1134⟩,⟨(R u121 Z2106 121),(R (R Z6716 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2896 116),(R Z7415 u85 85),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1162,Z5032,Z1162,Z1162⟩,⟨(R Z2220 u108 108),(R (R (R Z6740 u4 4) u68 68) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),Z7487,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z402 u68 68) u71 71),(R Z4146 u14 14),(R (R Z402 u68 68) u71 71),(R (R Z402 u68 68) u71 71)⟩,⟨(R u91 Z1389 91),(R Z5490 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R (R Z6823 u4 4) u68 68),Z2414,Z2414⟩,⟨Z3196,Z7846,Z3196,Z3196⟩⟩,⟨⟨Z703,(R Z4737 u8 8),Z703,Z703⟩,⟨(R u27 Z1558 27),(R (R Z5993 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2578 116),(R Z7056 u71 71),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3305⟩,⟨⟨Z823,(R Z4838 u8 8),Z823,Z823⟩,⟨(R u37 Z1881 37),Z6306,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2808,Z7295,Z2808,Z2808⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1219,(R (R Z5089 u14 14) u22 22),Z1219,Z1219⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6761 u4 4) u68 68),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2975 121),Z7565,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z482 u14 14),Z4226,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1423 91),Z5747,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),(R (R Z6854 u4 4) u68 68),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3219⟩,⟨⟨Z719,(R (R Z4761 u8 8) u14 14),Z719,Z719⟩,⟨(R u91 Z1598 91),(R (R Z6021 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2630 116),(R Z7089 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3326⟩,⟨⟨Z930,(R Z4872 u8 8),Z930,Z930⟩,⟨(R u37 Z1962 37),(R Z6442 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2854,Z7340,Z2854,Z2854⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5137 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R Z7631 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z550 91),Z4470,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,Z5870,Z1496,Z1496⟩,⟨Z2464,(R (R Z6883 u4 4) u68 68),Z2464,Z2464⟩,Z3264⟩,⟨⟨Z753,(R Z4785 u8 8),Z753,Z753⟩,⟨Z1642,Z6078,Z1642,Z1642⟩,⟨(R u37 Z2703 37),(R Z7139 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3403⟩,⟨⟨(R u116 Z1022 116),(R Z4905 u14 14),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6654,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2882 u52 52),Z7387,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3690⟩⟩,⟨⟨⟨Z294,Z4054,Z294,Z294⟩,⟨Z1350,(R Z5428 u22 22),Z1350,Z1350⟩,⟨Z2371,(R (R Z6801 u4 4) u68 68),Z2371,Z2371⟩,⟨(R u121 Z3144 121),Z7785,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z618,Z4634,Z618,Z618⟩,⟨Z1534,(R (R Z5966 u4 4) u68 68),Z1534,Z1534⟩,⟨(R u121 Z2525 121),Z7010,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3281⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4819 u8 8),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6170,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7207,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3475⟩,⟨⟨Z1138,Z4930,Z1138,Z1138⟩,⟨(R u44 Z2130 44),(R (R Z6720 u4 4) u68 68),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2901,Z7426,Z2901,Z2901⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1173,Z5051,Z1173,Z1173⟩,⟨(R u44 Z2226 44),(R (R (R Z6746 u4 4) u68 68) u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2944 121),Z7531,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z406,(R Z4178 u14 14),Z406,Z406⟩,⟨(R u91 Z1393 91),(R Z5503 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,(R (R Z6828 u4 4) u68 68),Z2420,Z2420⟩,Z3200⟩,⟨⟨Z707,(R Z4742 u8 8),Z707,Z707⟩,⟨(R u27 Z1566 27),(R (R Z5998 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R u98 Z2583 98) 116),(R Z7065 u71 71),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3309⟩,⟨⟨(R u1 Z836 1),(R Z4846 u8 8),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6338,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2815,Z7304,Z2815,Z2815⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1229,(R (R Z5101 u14 14) u22 22),Z1229,Z1229⟩,⟨Z2276,(R (R Z6765 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R Z7576 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z498,Z4246,Z498,Z498⟩,⟨(R u91 Z1427 91),Z5751,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,(R (R Z6860 u4 4) u68 68),Z2445,Z2445⟩,Z3239⟩,⟨⟨Z723,(R (R Z4767 u8 8) u14 14),Z723,Z723⟩,⟨Z1620,(R (R Z6026 u4 4) u68 68),Z1620,Z1620⟩,⟨(R u116 Z2675 116),(R (R Z7095 u71 71) u85 85),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3341⟩,⟨⟨Z934,(R Z4887 u8 8),Z934,Z934⟩,⟨(R u37 Z1972 37),Z6463,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,Z7351,Z2858,Z2858⟩,Z3615⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4018 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5146 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R (R Z6785 u4 4) u68 68),Z2325,Z2325⟩,⟨(R Z3101 u108 108),Z7665,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),Z4518,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,(R (R Z5953 u4 4) u68 68),Z1501,Z1501⟩,⟨Z2471,Z6915,Z2471,Z2471⟩,Z3268⟩,⟨⟨Z763,(R Z4797 u8 8),Z763,Z763⟩,⟨Z1648,(R Z6102 u71 71),Z1648,Z1648⟩,⟨(R u37 Z2719 37),(R Z7160 u71 71),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3420⟩,⟨⟨(R Z1036 u68 68),(R Z4910 u14 14),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z2060 u100 100) u102 102),Z6684,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z2888,Z7395,Z2888,Z2888⟩,Z3742⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4094,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1358,(R Z5441 u22 22),Z1358,Z1358⟩,⟨(R Z2379 u102 102),(R (R (R Z6806 u4 4) u68 68) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3172,Z7794,Z3172,Z3172⟩⟩,⟨⟨(R Z643 u14 14),Z4662,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1539,(R (R Z5971 u4 4) u68 68),Z1539,Z1539⟩,⟨Z2541,Z7025,Z2541,Z2541⟩,Z3291⟩,⟨⟨Z806,(R Z4823 u8 8),Z806,Z806⟩,⟨(R u36 Z1773 36),Z6190,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2781,(R Z7225 u85 85),Z2781,Z2781⟩,Z3508⟩,⟨⟨(R Z1142 u85 85),(R Z4955 u22 22),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2160 98),(R (R Z6726 u4 4) u68 68),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2905,Z7435,Z2905,Z2905⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5061 u14 14),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2230 44),(R (R Z6750 u4 4) u68 68),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),Z7543,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4186 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),Z5538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,(R (R Z6834 u4 4) u68 68),Z2432,Z2432⟩,Z3204⟩,⟨⟨Z711,(R Z4749 u8 8),Z711,Z711⟩,⟨(R u91 Z1584 91),(R (R Z6007 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R Z7071 u71 71),Z2594,Z2594⟩,Z3313⟩,⟨⟨(R Z878 u85 85),(R Z4851 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1901 101),Z6370,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2830,(R Z7320 u85 85),Z2830,Z2830⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3974 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1239,(R Z5111 u14 14),Z1239,Z1239⟩,⟨(R u37 Z2285 37),(R (R Z6770 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7606 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z507,(R Z4342 u22 22),Z507,Z507⟩,⟨Z1449,Z5822,Z1449,Z1449⟩,⟨Z2449,(R (R Z6871 u4 4) u68 68),Z2449,Z2449⟩,Z3247⟩,⟨⟨Z729,(R Z4772 u8 8),Z729,Z729⟩,⟨Z1625,Z6038,Z1625,Z1625⟩,⟨(R u116 Z2688 116),(R (R Z7106 u71 71) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3376⟩,⟨⟨(R u27 Z954 27),(R Z4897 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1986 101),Z6510,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2863,Z7371,Z2863,Z2863⟩,Z3644⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4033 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1321,(R Z5208 u22 22),Z1321,Z1321⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6791 u4 4) u68 68),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z3117 57),Z7680,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u44 Z584 44),Z4539,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R (R Z5958 u4 4) u68 68) u71 71),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2481,(R Z6959 u85 85),Z2481,Z2481⟩,Z3272⟩,⟨⟨(R Z775 u71 71),(R (R Z4802 u8 8) u22 22),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1653,(R Z6122 u71 71),Z1653,Z1653⟩,⟨(R u101 Z2734 101),(R Z7165 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3446⟩,⟨⟨(R Z1067 u22 22),(R Z4915 u14 14),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u121 Z2093 121),Z6710,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2892 116),Z7405,(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3747⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4114,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1380 91),(R Z5452 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,(R (R (R Z6812 u4 4) u68 68) u85 85),Z2392,Z2392⟩,⟨Z3178,Z7807,Z3178,Z3178⟩⟩,⟨⟨Z668,Z4714,Z668,Z668⟩,⟨Z1543,(R (R Z5975 u4 4) u68 68),Z1543,Z1543⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z7041 u71 71),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3295⟩,⟨⟨Z812,(R Z4827 u8 8),Z812,Z812⟩,⟨(R (R Z1813 u97 97) u100 100),Z6226,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2794,Z7246,Z2794,Z2794⟩,Z3521⟩,⟨⟨(R Z1146 u85 85),(R Z4964 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2166 u108 108),(R (R (R Z6731 u4 4) u68 68) u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2929 57),Z7453,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1158,Z5005,Z1158,Z1158⟩,⟨Z2214,(R (R (R Z6736 u4 4) u68 68) u71 71),Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z7480,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z399,(R Z4138 u14 14),Z399,Z399⟩,⟨(R u91 Z1385 91),(R Z5477 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R (R Z6818 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3188,Z7840,Z3188,Z3188⟩⟩,⟨⟨Z700,(R (R Z4733 u8 8) u14 14),Z700,Z700⟩,⟨Z1549,(R (R Z5983 u4 4) u68 68),Z1549,Z1549⟩,⟨(R u116 Z2571 116),(R Z7052 u71 71),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3301⟩,⟨⟨Z819,(R Z4835 u8 8),Z819,Z819⟩,⟨(R u37 Z1878 37),Z6290,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2804 u102 102),Z7281,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R Z5081 u14 14),Z1206,Z1206⟩,⟨(R u44 Z2235 44),(R (R Z6756 u4 4) u68 68),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2956 57),Z7558,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z475,Z4210,Z475,Z475⟩,⟨(R u27 Z1404 27),Z5735,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,(R (R Z6850 u4 4) u68 68),Z2438,Z2438⟩,Z3209⟩,⟨⟨Z716,(R (R Z4754 u8 8) u14 14),Z716,Z716⟩,⟨(R u91 Z1592 91),(R (R Z6012 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2623 116),(R Z7083 u71 71),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3319⟩,⟨⟨(R Z908 u22 22),(R Z4856 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1959 37),(R Z6406 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2843,Z7332,Z2843,Z2843⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3990 u8 8) u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1252,(R Z5127 u14 14),Z1252,Z1252⟩,⟨(R u101 Z2310 101),(R (R Z6777 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7622 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4406,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,Z5851,Z1483,Z1483⟩,⟨(R u44 Z2454 44),(R (R Z6877 u4 4) u68 68),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3260⟩,⟨⟨Z742,(R Z4782 u8 8),Z742,Z742⟩,⟨Z1635,Z6066,Z1635,Z1635⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7116 u71 71),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3386⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R Z4902 u8 8),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z2011,Z6608,Z2011,Z2011⟩,⟨Z2874,Z7383,Z2874,Z2874⟩,Z3668⟩⟩,⟨⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R Z4046 u8 8),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1331,(R Z5420 u22 22),Z1331,Z1331⟩,⟨Z2356,(R (R Z6797 u4 4) u68 68),Z2356,Z2356⟩,⟨(R u121 Z3138 121),Z7773,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4610,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1530,(R (R Z5963 u4 4) u68 68),Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z7001,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3277⟩,⟨⟨Z787,(R Z4813 u8 8),Z787,Z787⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6150 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2755,Z7186,Z2755,Z2755⟩,Z3470⟩,⟨⟨Z1135,Z4924,Z1135,Z1135⟩,⟨(R Z2112 u97 97),(R (R Z6717 u4 4) u68 68),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u116 Z2897 116),(R Z7417 u85 85),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1164,Z5033,Z1164,Z1164⟩,⟨(R Z2221 u108 108),(R (R (R Z6742 u4 4) u68 68) u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7496 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z403 u71 71),(R Z4154 u14 14),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u91 Z1390 91),(R Z5491 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R (R Z6824 u4 4) u68 68),Z2415,Z2415⟩,⟨Z3197,Z7847,Z3197,Z3197⟩⟩,⟨⟨Z704,(R Z4738 u8 8),Z704,Z704⟩,⟨(R u27 Z1559 27),(R (R Z5994 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R u98 Z2579 98) 116),(R Z7057 u71 71),(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3306⟩,⟨⟨Z824,(R Z4842 u8 8),Z824,Z824⟩,⟨(R u37 Z1882 37),Z6318,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2810,Z7296,Z2810,Z2810⟩,Z3563⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3879,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5090 u14 14) u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6762 u4 4) u68 68),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2976 121),(R Z7570 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z484 u14 14),Z4238,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1424 91),Z5748,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2442 44),(R (R Z6855 u4 4) u68 68),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3233⟩,⟨⟨Z720,(R (R Z4764 u8 8) u14 14),Z720,Z720⟩,⟨Z1606,(R (R Z6022 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2639,(R Z7090 u71 71),Z2639,Z2639⟩,Z3327⟩,⟨⟨Z931,(R Z4881 u8 8),Z931,Z931⟩,⟨(R u37 Z1969 37),(R Z6444 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2855,Z7341,Z2855,Z2855⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5141 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z6781 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3074 u52 52),Z7638,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4486,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1498 u85 85),Z5871,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2465,(R Z6893 u71 71),Z2465,Z2465⟩,Z3265⟩,⟨⟨Z754,(R Z4787 u8 8),Z754,Z754⟩,⟨Z1644,Z6082,Z1644,Z1644⟩,⟨(R u37 Z2708 37),(R Z7146 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3413⟩,⟨⟨Z1026,(R (R Z4906 u14 14) u22 22),Z1026,Z1026⟩,⟨Z2057,Z6670,Z2057,Z2057⟩,⟨(R Z2884 u52 52),Z7389,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3692⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4062 u22 22),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1355,(R Z5431 u22 22),Z1355,Z1355⟩,⟨Z2374,(R (R Z6803 u4 4) u68 68),Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7786,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z639 u14 14),Z4638,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1536,(R (R Z5968 u4 4) u68 68),Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z7011,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3282⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4820 u8 8),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6174,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7209,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3491⟩,⟨⟨Z1139,Z4933,Z1139,Z1139⟩,⟨(R u98 Z2148 98),(R (R Z6722 u4 4) u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u116 Z2902 116),Z7428,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨(R u44 Z2227 44),(R (R (R Z6747 u4 4) u68 68) u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2945 121),Z7533,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4181 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R Z5505 u22 22),Z1394,Z1394⟩,⟨Z2427,(R (R Z6830 u4 4) u68 68),Z2427,Z2427⟩,Z3201⟩,⟨⟨Z708,(R Z4744 u8 8),Z708,Z708⟩,⟨(R u27 Z1571 27),(R (R Z6000 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2584 98),(R Z7066 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3310⟩,⟨⟨(R u1 Z842 1),(R Z4847 u8 8),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1895 101),Z6346,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2821,Z7312,Z2821,Z2821⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1230,(R Z5103 u14 14),Z1230,Z1230⟩,⟨(R u37 Z2278 37),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R Z7582 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z501,Z4250,Z501,Z501⟩,⟨(R u91 Z1428 91),Z5752,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2446 44),(R (R Z6861 u4 4) u68 68),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3240⟩,⟨⟨Z724,(R (R Z4769 u8 8) u22 22),Z724,Z724⟩,⟨Z1621,(R (R Z6028 u4 4) u68 68),Z1621,Z1621⟩,⟨(R u116 Z2678 116),(R (R Z7096 u71 71) u85 85),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3372⟩,⟨⟨Z935,(R Z4891 u8 8),Z935,Z935⟩,⟨(R u37 Z1973 37),Z6476,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2859,Z7362,Z2859,Z2859⟩,Z3616⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4022 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5168 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z6787 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3105,Z7673,Z3105,Z3105⟩⟩,⟨⟨Z565,Z4522,Z565,Z565⟩,⟨Z1504,(R (R Z5954 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2475,Z6924,Z2475,Z2475⟩,Z3269⟩,⟨⟨(R Z771 u71 71),(R Z4798 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1650,(R Z6110 u71 71),Z1650,Z1650⟩,⟨(R u37 Z2720 37),(R Z7161 u71 71),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3441⟩,⟨⟨(R Z1063 u22 22),(R Z4912 u14 14),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2061 u102 102),Z6701,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z2889,Z7396,Z2889,Z2889⟩,Z3743⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4106,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1377 27),(R Z5443 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),(R (R (R Z6807 u4 4) u68 68) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3173,Z7803,Z3173,Z3173⟩⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨Z1540,(R (R Z5972 u4 4) u68 68),Z1540,Z1540⟩,⟨Z2548,Z7029,Z2548,Z2548⟩,Z3292⟩,⟨⟨Z808,(R Z4824 u8 8),Z808,Z808⟩,⟨Z1791,Z6198,Z1791,Z1791⟩,⟨Z2783,Z7229,Z2783,Z2783⟩,Z3512⟩,⟨⟨(R Z1143 u85 85),(R Z4959 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2161 98),(R (R Z6728 u4 4) u68 68),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2909,Z7438,Z2909,Z2909⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z5066 u14 14),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2950 57),Z7552,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4194 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1399 27),Z5568,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,(R (R Z6836 u4 4) u68 68),Z2434,Z2434⟩,Z3205⟩,⟨⟨Z712,(R Z4750 u8 8),Z712,Z712⟩,⟨(R u91 Z1585 91),(R (R Z6008 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),(R Z7074 u71 71),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3314⟩,⟨⟨Z883,(R Z4852 u8 8),Z883,Z883⟩,⟨(R u101 Z1902 101),Z6378,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2832,(R Z7321 u85 85),Z2832,Z2832⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3975 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1241,(R Z5115 u14 14),Z1241,Z1241⟩,⟨(R u37 Z2291 37),(R (R Z6771 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7607 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z509,(R Z4363 u22 22),Z509,Z509⟩,⟨Z1455,Z5832,Z1455,Z1455⟩,⟨Z2450,(R (R Z6872 u4 4) u68 68),Z2450,Z2450⟩,Z3251⟩,⟨⟨Z732,(R Z4773 u8 8),Z732,Z732⟩,⟨Z1626,Z6042,Z1626,Z1626⟩,⟨(R u116 Z2691 116),(R Z7107 u71 71),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3378⟩,⟨⟨(R u91 Z971 91),(R Z4898 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1987 101),Z6512,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2867,Z7372,Z2867,Z2867⟩,Z3654⟩⟩,⟨⟨⟨Z247,(R Z4034 u8 8),Z247,Z247⟩,⟨Z1324,(R Z5209 u22 22),Z1324,Z1324⟩,⟨(R Z2352 u14 14),(R (R Z6792 u4 4) u68 68),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u57 Z3118 57),Z7685,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z592,Z4542,Z592,Z592⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R (R Z5959 u4 4) u68 68) u71 71),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R Z2483 u108 108),(R Z6963 u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3273⟩,⟨⟨(R Z776 u71 71),(R (R Z4805 u8 8) u22 22),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1654,(R Z6126 u71 71),Z1654,Z1654⟩,⟨(R u101 Z2738 101),(R Z7171 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3447⟩,⟨⟨Z1068,(R Z4917 u14 14),Z1068,Z1068⟩,⟨(R u121 Z2096 121),(R (R (R Z6713 u4 4) u68 68) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2893,Z7408,Z2893,Z2893⟩,Z3749⟩⟩,⟨⟨⟨Z326,Z4118,Z326,Z326⟩,⟨(R u91 Z1381 91),(R Z5457 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2394,(R (R (R Z6813 u4 4) u68 68) u85 85),Z2394,Z2394⟩,⟨Z3180,Z7811,Z3180,Z3180⟩⟩,⟨⟨Z669,Z4718,Z669,Z669⟩,⟨Z1544,(R (R (R Z5978 u4 4) u68 68) u85 85),Z1544,Z1544⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7042 u71 71),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3296⟩,⟨⟨Z814,(R Z4830 u8 8),Z814,Z814⟩,⟨(R (R Z1814 u97 97) u100 100),Z6234,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2797,Z7257,Z2797,Z2797⟩,Z3522⟩,⟨⟨Z1147,(R Z4965 u22 22),Z1147,Z1147⟩,⟨Z2170,(R (R (R Z6732 u4 4) u68 68) u71 71),Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7458,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26737 ok26737)
