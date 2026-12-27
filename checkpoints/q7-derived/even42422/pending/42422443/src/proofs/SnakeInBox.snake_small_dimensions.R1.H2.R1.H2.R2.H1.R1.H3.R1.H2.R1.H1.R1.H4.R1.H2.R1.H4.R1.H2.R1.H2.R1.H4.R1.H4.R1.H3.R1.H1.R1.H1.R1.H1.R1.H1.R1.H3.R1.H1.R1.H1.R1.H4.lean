import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 94568469331996) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 140746884644876) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 114361826410556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 756688309476966532) (lf 3260747) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 125357748158536) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 8781641049076476379150) (lf 7449731087) (lf 7449731087)) (node (lf 8523735147) (lf 8707908152260916215888) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671562903) (lf 3375485) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 8412580083304722071596) (lf 3825541145) (lf 3825541145)) (node (lf 53332555817045) (lf 7231916398394055458848) (lf 53332555817045) (lf 53332555817045)) (lf 16980549861)) (node (node (lf 103914654638221) (lf 1035935128356700206) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592315) (lf 8191147077034557440008) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490641) (lf 1622086) (lf 141302345490641) (lf 141302345490641)) (lf 9335178535360133824700))) (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929608) (lf 109961766567966) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 963880284776317062) (lf 8707800028486463782924) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659657) (lf 8117504248913009967172) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 139654889193596) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 120956211920916) (lf 14430134419) (lf 14430134419)) (node (lf 8657952877) (lf 140753461313646) (lf 8657952877) (lf 8657952877))) (node (node (lf 88520954929301) (lf 13087752250) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414197357364871227) (lf 9150593972437638709312) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 139103053766869) (lf 114359947362336) (lf 139103053766869) (lf 139103053766869)) (lf 1153058410180968632)) (node (node (lf 12819112095) (lf 1135014320964337722) (lf 12819112095) (lf 12819112095)) (node (lf 12819226783) (lf 8781532959386884407304) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 1933420) (lf 15772459235) (lf 15772459235)) (lf 1153061709118554334))) (node (node (node (lf 1105927) (lf 3506473) (lf 1105927) (lf 1105927)) (node (lf 3154485283) (lf 138549740404776) (lf 3154485283) (lf 3154485283)) (node (lf 128106595147973) (lf 87970459942926) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 8781713136357328388164) (lf 893035) (lf 893035))) (node (node (lf 1728659) (lf 3375461) (lf 1728659) (lf 1728659)) (node (lf 105564995961000) (lf 8265096191712208519192) (lf 105564995961000) (lf 105564995961000)) (node (lf 134704470204565) (lf 8560172037099036901396) (lf 134704470204565) (lf 134704470204565)) (lf 8657903665)) (node (node (lf 14698373277) (lf 1116999920173121560) (lf 14698373277) (lf 14698373277)) (node (lf 68723839311917) (lf 78074452492296) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 8707863089876363362336) (lf 69825364418591) (lf 69825364418591)) (lf 17114816699)) (node (node (lf 53328528793625) (lf 1117009268907638868) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744829) (lf 9445723832432693313544) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681093) (lf 7231970450385677025328) (lf 130307497681093) (lf 130307497681093)) (lf 8658067577))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 102266661453876) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 103363622961166) (lf 876623) (lf 876623)) (node (lf 68726792478821) (lf 8781650087062056714310) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117108525703317) (lf 3457393) (lf 117108525703317) (lf 117108525703317)) (node (lf 319511) (lf 8265006121918684200988) (lf 319511) (lf 319511)) (node (lf 999917328870719638) (lf 130851816718356) (lf 999917328870719638) (lf 999917328870719638)) (lf 1859795)) (node (node (lf 51129237020685) (lf 1116999921246863400) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 8707583853505326350344) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 107764756545596) (lf 1843297) (lf 1843297)) (lf 139105067180221)) (node (node (lf 123708011454623) (lf 1144040762276560998) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 6936696424625011425292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208364209916567142438) (lf 130853695766576) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 141304224751841)))) (node (node (node (node (lf 548871) (lf 3326217) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 109961632350236) (lf 15503532199) (lf 15503532199)) (node (lf 1026930679425286276) (lf 8117360102938608271372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274537) (lf 129754989428796) (lf 7047274537) (lf 7047274537))) (node (node (lf 900812294652502150) (lf 3244369) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458762415) (lf 123159530176596) (lf 131404458762415) (lf 131404458762415)) (node (lf 15034097864) (lf 6936696429023057936404) (lf 15034097864) (lf 15034097864)) (node (lf 8523735119) (lf 129757136912476) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429642899) (lf 3359103) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9150593961442522431532) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 8707655924293503942688) (lf 68725987057749) (lf 68725987057749)) (lf 16443547829)) (node (node (lf 121506572181645) (lf 878304193998700596) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 103363220307976) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 130855172161606) (lf 123709890896033) (lf 123709890896033)) (lf 14093889002893577404478))) (node (node (node (lf 1409359877) (lf 3408153) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289447) (lf 136350046027806) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 129751768203276) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 120959433146436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1216014783430770703) (lf 3244381) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35737416605737) (lf 6346436649659320827928) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995624981) (lf 140747421515796) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449944145) (lf 9445777922907221852254) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715631349909) (lf 14362894422) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 9372062987713613070400) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 9445669802431304302624) (lf 139103322218653) (lf 139103322218653)) (lf 2056315)) (node (node (lf 122606352326799) (lf 963877535526600768) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356162593) (lf 8560181037701221892104) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 127558113624156) (lf 15772442787) (lf 15772442787)) (lf 1148555359906676926))) (node (node (node (lf 4764803079) (lf 3309873) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 107761669537806) (lf 128106595147913) (lf 128106595147913)) (node (lf 876643) (lf 8191291226307494019142) (lf 876643) (lf 876643))) (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460663054356) (lf 6346436651858344083484) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1098995421161226388) (lf 7674737328758622568468) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13577380159482921549872)) (node (node (lf 119857371906194) (lf 1026927927893983260) (lf 119857371906194) (lf 119857371906194)) (node (lf 68723570810909) (lf 5903624711100845686792) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862875) (lf 8781695102167609573408) (lf 140202833862875) (lf 140202833862875)) (lf 2072701)) (node (node (lf 53330676293661) (lf 1135024766928781398) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 78074720927756) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 8117450194722365145136) (lf 134706081079493) (lf 134706081079493)) (lf 8658067521))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754184654988) (lf 138550545711156) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 8781713137456840015942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525670533) (lf 3473779) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515671) (lf 8412616109902717845544) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 8781713109969049321492) (lf 8255152219) (lf 8255152219)) (lf 8121131109)) (node (node (lf 10805813389) (lf 878300894926897196) (lf 10805813389) (lf 10805813389)) (node (lf 106115557073053) (lf 107761266884616) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329681) (lf 127555966140476) (lf 70925010329681) (lf 70925010329681)) (lf 141304224719037)) (node (node (lf 123708011454617) (lf 85772107743256) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 8560009903114404757516) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 8781641067768174051376) (lf 131407277777095) (lf 131407277777095)) (lf 1157564759124410592)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 126454307012636) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 7674728317161321299980) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258153) (lf 8707854098070271393852) (lf 7047258153) (lf 7047258153))) (node (node (lf 147337511018500) (lf 3391829) (lf 147337511018500) (lf 147337511018500)) (node (lf 855780697969049742) (lf 123159664394326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15034097864) (lf 8560009907512451268628) (lf 15034097864) (lf 15034097864)) (node (lf 131407411994799) (lf 129757271130206) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 9371972904725949218860) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 8707709967489032486944) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 13872528070710125199416)) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8707709954294892953608) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 122059750096976) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304358985951))) (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 98967321215016) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874311) (lf 8781641047976964751372) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835670185) (lf 130855037943876) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11678113926) (lf 3162463) (lf 11678113926) (lf 11678113926)) (node (lf 11215908654132681343016) (lf 6641602569237720039448) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879364) (lf 7231970434992514236436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7449747505)) (node (node (lf 720660063086346376) (lf 16644595832) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311931) (lf 9298167936022699835476) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 129753110380576) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8523833451)) (node (node (lf 122606218043535) (lf 1116999922857476160) (lf 122606218043535) (lf 122606218043535)) (node (lf 35737953509409) (lf 120955406614536) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930430971973) (lf 129757271130206) (lf 59930430971973) (lf 59930430971973)) (lf 70927023841377))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 7315365933) (lf 123156845821996) (lf 7315365933) (lf 7315365933)) (node (lf 128107132035209) (lf 120955809267726) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 120959567364166) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524820) (lf 7084324429206577840156) (lf 103366442524820) (lf 103366442524820)) (node (lf 1540282755446358038) (lf 8781541973183208931348) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1007715)) (node (node (lf 1286173) (lf 1008913529518686238) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 81372987424776) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612375) (lf 107763951239216) (lf 140202699612375) (lf 140202699612375)) (lf 68726792364093)) (node (node (lf 10625756967207516225564) (lf 1135030264486920288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728433) (lf 6493920523659648335884) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099005867797004484) (lf 9445615768031868780592) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 70926620958785))) (node (node (node (lf 9740205152083657170950) (lf 3342661) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 114358739402766) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 129756331606096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465954029718) (lf 8486529186987256873000) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846135515) (lf 114359947362336) (lf 16846135515) (lf 16846135515)) (lf 8389566517)) (node (node (lf 12684861589) (lf 1026927928967725100) (lf 12684861589) (lf 12684861589)) (node (lf 139100905971885) (lf 120955406614536) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 114362363281476) (lf 53332555735073) (lf 53332555735073)) (lf 139104664527069)) (node (node (lf 1008911880453079196) (lf 105563317338136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1728707) (lf 103363488743436) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 8781695110963702595632) (lf 131407143297191) (lf 131407143297191)) (lf 1157563659344150720)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 92369580261406) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768159698950) (lf 108861046964236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 7674737355146901635140) (lf 8121032777) (lf 8121032777))) (node (node (lf 10470137988) (lf 3359063) (lf 10470137988) (lf 10470137988)) (node (lf 8781505959783715618958) (lf 138553498501216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 107762072190996) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 130857453863016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 13087604776) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 8117450185926272122912) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141303956283577)) (node (node (lf 52228882882575) (lf 1144021519816441908) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 107761266884616) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214430625952) (lf 140751448047696) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358756543))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957384) (lf 123156577386536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120437257) (lf 81373390077966) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129196200) (lf 8560289157077627813956) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 9297933715856727310360) (lf 106114751766697) (lf 106114751766697)) (node (lf 117112149942421) (lf 8560136008302017871892) (lf 117112149942421) (lf 117112149942421)) (lf 8657936465)) (node (node (lf 828750302635262088) (lf 878297595049787416) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570860077) (lf 76974940848136) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034719) (lf 8560280130087163756576) (lf 53332690034719) (lf 53332690034719)) (lf 16980599003)) (node (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268019740704) (lf 130851011411976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13134568226422340206660) (lf 130857453863016) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 70927023808577))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 130851414065166) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 130855172161606) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (node (lf 134153036538004) (lf 9297933718055750565916) (lf 134153036538004) (lf 134153036538004)) (node (lf 122060220809414) (lf 120956211920916) (lf 122060220809414) (lf 122060220809414)) (lf 2007267)) (node (node (lf 33537319477261) (lf 878307491728326696) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665309) (lf 6936696422425988169736) (lf 103916399665309) (lf 103916399665309)) (node (lf 1008928926708973726) (lf 120958090969136) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224768237)) (node (node (lf 106113677910173) (lf 1135032463510175844) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 8117234002149041668108) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 120958090969136) (lf 61029942616135) (lf 61029942616135)) (lf 141304359002305))) (node (node (node (lf 92919001325701) (lf 3342663) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436111) (lf 136352327729216) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 127552879132686) (lf 7449731143) (lf 7449731143)) (node (lf 138554371817644) (lf 8560280156475442823248) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 1827035) (lf 127554087092256) (lf 1827035) (lf 1827035)) (lf 16980582645)) (node (node (lf 14832607389) (lf 1144021519279570988) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401697964) (lf 130851011411976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12987084341976450695200) (lf 129755526299716) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445872513900345131228)) (node (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 11953940565910847266882) (lf 1146892) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1071984270166769830) (lf 8560172059089269456956) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 95667980976156) (lf 6912548903) (lf 6912548903)) (node (lf 117111478853765) (lf 6936768482219049484300) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498665) (lf 120958896275516) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900803497552822404) (lf 3342667) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524477583) (lf 126457259802696) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 8781650056275731136526) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 8781695128555888640080) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268893319) (lf 3391869) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 9298023798844391161900) (lf 8120639529) (lf 8120639529)) (node (lf 53332555816989) (lf 96767761055776) (lf 53332555816989) (lf 53332555816989)) (lf 16980549845)) (node (node (lf 121506840682637) (lf 1116999921649516590) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 8707655911099364409352) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 120959567364166) (lf 123710025113761) (lf 123710025113761)) (lf 9445872510601273245884))) (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 117658348077086) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035937878814244998) (lf 120955675049996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659625) (lf 8560226106682844512324) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1215997190170861574) (lf 3539287) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35737416622121) (lf 6346382606463792283672) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 122055723565076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449976913) (lf 8560289170271767347292) (lf 7449976913) (lf 7449976913))) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341499) (lf 9371954901322555981888) (lf 12819341499) (lf 12819341499)) (node (lf 139103053766813) (lf 8117504229121800667168) (lf 139103053766813) (lf 139103053766813)) (lf 140754200461496)) (node (node (lf 14966595743) (lf 1144021520219095098) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 7674737322161552801800) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 1949806) (lf 15369789603) (lf 15369789603)) (lf 1153061709118554302))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 7181033517) (lf 139649252048936) (lf 7181033517) (lf 7181033517)) (node (lf 110514274869385) (lf 6936696425724523053070) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960547) (lf 9445795923012080205892) (lf 7449960547) (lf 7449960547))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 105564995944616) (lf 8486529178191163850776) (lf 105564995944616) (lf 105564995944616)) (node (lf 1098999269653364932) (lf 8707745989688981749780) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7047094321)) (node (node (lf 12550660243) (lf 1135014318682636312) (lf 12550660243) (lf 12550660243)) (node (lf 68723839311901) (lf 7231763262812585050120) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186958) (lf 8781650066171335786528) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16846250171)) (node (node (lf 53330676293663) (lf 1135023667417153620) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 8560289124092278980616) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081112293) (lf 103365904662576) (lf 134706081112293) (lf 134706081112293)) (lf 70926889590881))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 105565196386356) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 8117414147233648443406) (lf 876635) (lf 876635)) (node (lf 8389501029) (lf 9445732873716808532038) (lf 8389501029) (lf 8389501029))) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (node (lf 1396149973103722518) (lf 9150620974244193681436) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1794139) (lf 140747421515796) (lf 1794139) (lf 1794139)) (lf 137455329886418)) (node (node (lf 51131384569877) (lf 1135014319756378152) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138605) (lf 9445453616455050592264) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051153) (lf 108864268189756) (lf 53332690051153) (lf 53332690051153)) (lf 139105067049149)) (node (node (lf 106113677893785) (lf 1135043458626453624) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 7231844329804901122060) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777123) (lf 140749300564016) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751809)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 116558702215196) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 8191147079233580695564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 130854501072956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900812294652502148) (lf 3260753) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221903) (lf 136353669906516) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034097864) (lf 7231844334202947633172) (lf 15034097864) (lf 15034097864)) (node (lf 8523735087) (lf 130856648556636) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 9298167914032467279916) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 103364830920736) (lf 53332555767837) (lf 53332555767837)) (lf 16443416757)) (node (node (lf 121508719730837) (lf 878307492533633076) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 8117414143935113560072) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 140750776959046) (lf 141302345474209) (lf 141302345474209)) (lf 14093889002893577273406))) (node (node (node (lf 4630585349) (lf 3490073) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 139648580960286) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 130851279847436) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 122058944790596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105864873598982) (lf 3277149) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288703017) (lf 8412471985918548705304) (lf 3288703017) (lf 3288703017)) (node (lf 64327672045637) (lf 96766955749396) (lf 64327672045637) (lf 64327672045637)) (node (lf 7449944113) (lf 8781713150650979549278) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 8412670170690432434248) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 120957017227296) (lf 139103053717661) (lf 139103053717661)) (lf 8523849851)) (node (node (lf 10671546511) (lf 1008913531800387648) (lf 10671546511) (lf 10671546511)) (node (lf 35738221944865) (lf 8781541966586139164680) (lf 35738221944865) (lf 35738221944865)) (node (lf 8634112179769926238370) (lf 129757136912476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2105473))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (node (lf 3288702989) (lf 105564659515436) (lf 3288702989) (lf 3288702989)) (node (lf 128107132035269) (lf 108861181181966) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007723) (lf 8560226107782356140102) (lf 1007723) (lf 1007723))) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 8486258964412544385052) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 108861583835156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13577380159482652917808)) (node (node (lf 119859250970780) (lf 1116999920441557020) (lf 119859250970780) (lf 119859250970780)) (node (lf 68723570745373) (lf 81372987424776) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 8781713116566119088160) (lf 140202833862871) (lf 140202833862871)) (lf 70926889492573)) (node (node (lf 53330676293657) (lf 1144031966183538774) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171361) (lf 78074720927756) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041039229124) (lf 8560172052492199690288) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926889394241))) (node (node (node (lf 9740205143286557491204) (lf 3195205) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877965025420) (lf 105565599039546) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 8560172033800502018062) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 120960238452816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136348821) (lf 3506547) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564839) (lf 8486403086197690269736) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 103364830920736) (lf 8255168603) (lf 8255168603)) (lf 8121131093)) (node (node (lf 12684894365) (lf 878304193461829676) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472877) (lf 108860778528776) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332689952801) (lf 129754989428796) (lf 53332689952801) (lf 53332689952801)) (lf 141304224653533)) (node (node (lf 864779649745649816) (lf 92369177608216) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 581699) (lf 8707583855704349605900) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 8560289146082511536176) (lf 131407277777063) (lf 131407277777063)) (lf 1157564759124410560)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 136349911810076) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 107761535320076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 8781641074365243818044) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 147337511141389) (lf 3473749) (lf 147337511141389) (lf 147337511141389)) (node (lf 1071961176731410598) (lf 139652339056726) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 8707583860102396117012) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 130856782774366) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 9372062976718496792620) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 8781496943784004911136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1693423836756607032)) (node (node (lf 18144022421519) (lf 1035935128759353396) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575611) (lf 8781496930589865377800) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564941984) (lf 127557308317776) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358985919))) (node (node (node (lf 9463472261) (lf 3211553) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 105564391079976) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 8781650055176219508748) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 140750642741316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11678236815) (lf 3211615) (lf 11678236815) (lf 11678236815)) (node (lf 97318524526761) (lf 7084324427007554584600) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509879316) (lf 7305757411287486660628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8657936489)) (node (node (lf 828750302635278484) (lf 16913031292) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 9298185950421209350228) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 130852622024736) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8523833403)) (node (node (lf 122608365592719) (lf 1135014321366990912) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862469153) (lf 122054918258696) (lf 70922862469153) (lf 70922862469153)) (node (lf 64328745918533) (lf 130856782774366) (lf 64328745918533) (lf 64328745918533)) (lf 70927023841345))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 125355869110316) (lf 7315234829) (lf 7315234829)) (node (lf 1044949476249747652) (lf 122055320911886) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943843) (lf 122059079008326) (lf 16040943843) (lf 16040943843))) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134153036562613) (lf 7379472334386467536924) (lf 134153036562613) (lf 134153036562613)) (node (lf 1540278906820018198) (lf 9445624759837960749076) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 811091)) (node (node (lf 18143888187405) (lf 1144021518340046878) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 8117233999950018412552) (lf 106115557187741) (lf 106115557187741)) (node (lf 122610245099679) (lf 108863462883376) (lf 122610245099679) (lf 122610245099679)) (lf 114852675792889672658419804)) (node (node (lf 10625756967207516225560) (lf 1144037463741677664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728417) (lf 6936642381429482881036) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 108863462883376) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 8657838145))) (node (node (node (lf 9740205152083657170948) (lf 3162439) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288719375) (lf 117660629778496) (lf 3288719375) (lf 3288719375)) (node (lf 7449747535) (lf 8117504219226196017166) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 130855843250256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 9150611973642008690728) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 1310752) (lf 1810651) (lf 1810651)) (lf 7852564565)) (node (node (lf 14832345237) (lf 1035935128222482476) (lf 14832345237) (lf 14832345237)) (node (lf 139100905971869) (lf 122054918258696) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313249) (lf 1605700) (lf 70925010313249) (lf 70925010313249)) (lf 139104664527037)) (node (node (lf 1008911880453079192) (lf 109961363914776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1859779) (lf 107761535320076) (lf 1859779) (lf 1859779)) (node (lf 1071984270166999238) (lf 8781713125362212110384) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 94568603549726) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 8781541968785162420236) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032745) (lf 108864805060676) (lf 8121032745) (lf 8121032745))) (node (node (lf 11543879812) (lf 3408215) (lf 11543879812) (lf 11543879812)) (node (lf 1071961176664227982) (lf 139653010145376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 108861583835156) (lf 14698586323) (lf 14698586323)) (node (lf 139654017663150) (lf 140753058660456) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 31338296188937) (lf 13087637548) (lf 31338296188937) (lf 31338296188937)) (node (lf 9150449853405299277976) (lf 9298023806540972556346) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890978005) (lf 8560172043696106668064) (lf 123709890978005) (lf 123709890978005)) (lf 136905641238713)) (node (node (lf 10551960982613844549654) (lf 878307492936286266) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819325103) (lf 8117450172732132589576) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 1802332) (lf 6913040483) (lf 6913040483)) (lf 140204578824415))) (node (node (node (lf 13221601413) (lf 3408169) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 125355600674856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 81373390077966) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 8707908145663846449220) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1220755) (lf 3375457) (lf 1220755) (lf 1220755)) (node (lf 864788446912544936) (lf 8412526029114077249560) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 8781496937186935144468) (lf 134705007206597) (lf 134705007206597)) (lf 8657936433)) (node (node (lf 10671595667) (lf 878307490654584856) (lf 10671595667) (lf 10671595667)) (node (lf 35738221977645) (lf 76974940848136) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 8707854082677108604960) (lf 69825498701911) (lf 69825498701911)) (lf 16980598971)) (node (node (lf 35736342749213) (lf 1144024269602144328) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228420168508112928) (lf 140746616209416) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13134604257418583777348) (lf 130857722298476) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 8658083937))) (node (node (node (lf 13355835527) (lf 3309885) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 139649520484396) (lf 59927477723149) (lf 59927477723149)) (node (lf 1044949476249747592) (lf 140747018862606) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742821) (lf 140750776959046) (lf 7315742821) (lf 7315742821))) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 516153) (lf 6862999529118679597084) (lf 516153) (lf 516153)) (node (lf 122060220809366) (lf 122055723565076) (lf 122060220809366) (lf 122060220809366)) (lf 2007251)) (node (node (lf 51129505521677) (lf 954870334661230632) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021045) (lf 87970057289736) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621479582) (lf 122057602613296) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224768221)) (node (node (lf 123705863954589) (lf 1144039662764933220) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 8559955859918876213260) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808365639) (lf 122057602613296) (lf 61029808365639) (lf 61029808365639)) (lf 141304358969569))) (node (node (node (lf 110511187370117) (lf 3162443) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243471) (lf 138551351017536) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 129751902421006) (lf 5302181903) (lf 5302181903)) (node (lf 138554371768492) (lf 9445723872015111913552) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5838675991) (lf 3539321) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 1794259) (lf 129753110380576) (lf 1794259) (lf 1794259)) (lf 16712114405)) (node (node (lf 88521223348365) (lf 878300895061114926) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808194401697948) (lf 140746616209416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025212113) (lf 130855037943876) (lf 123710025212113) (lf 123710025212113)) (lf 9445872513900345131196)) (node (node (lf 811043) (lf 138548666662936) (lf 811043) (lf 811043)) (node (lf 11953868501719538221060) (lf 120955675049996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071983720075411622) (lf 9445615774628938547260) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 98966515908636) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276696404162) (lf 7231916387398939181068) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121032807) (lf 122058407919676) (lf 8121032807) (lf 8121032807))) (node (node (lf 900812293645844612) (lf 3178833) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221927) (lf 136352864600136) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 8781695092272004923406) (lf 6510223433) (lf 6510223433)) (node (lf 8523735143) (lf 122060555403356) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 8265096202707324796972) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 8191147090228696973344) (lf 68725718605909) (lf 68725718605909)) (lf 16980549813)) (node (node (lf 121508719763613) (lf 1135014320159031342) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592287) (lf 8781442887394336833544) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 122059079008326) (lf 141302345490593) (lf 141302345490593)) (lf 2089087))) (node (node (node (lf 1089541) (lf 3326229) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848227336) (lf 123155906297886) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8486466154191170060422) (lf 122055186694156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 8707800059272789360708) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1216014782356905990) (lf 3178845) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288719401) (lf 7822122132363240767512) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 129752305074196) (lf 1744981) (lf 1744981)) (node (lf 7449976881) (lf 9445732885811436437596) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520954929289) (lf 13423370312) (lf 88520954929289) (lf 88520954929289)) (node (lf 16845873339) (lf 9150620994035402981440) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218709) (lf 8191291205416773091360) (lf 139103322218709) (lf 139103322218709)) (lf 136905574121656)) (node (node (lf 88521357582479) (lf 900827140743299136) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 108860778528776) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 2097280) (lf 15772475619) (lf 15772475619)) (lf 1153061709118423230))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966160048162) (lf 95669054717996) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128107132035271) (lf 96766553096206) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255299691) (lf 9445804930211334963268) (lf 8255299691) (lf 8255299691))) (node (node (lf 15944596496403) (lf 3424613) (lf 15944596496403) (lf 15944596496403)) (node (lf 1387172460931514421) (lf 9150611964845915668504) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 990909030104334484) (lf 8781532965983954173972) (lf 990909030104334484) (lf 990909030104334484)) (lf 8657707057)) (node (node (lf 14698373279) (lf 878296495806578716) (lf 14698373279) (lf 14698373279)) (node (lf 33538661785629) (lf 78074452492296) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 9445732852826087604256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16846119099)) (node (node (lf 35736342732825) (lf 1144030866671910996) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 8707908112678497615880) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132933) (lf 7305793455477668479024) (lf 130307766132933) (lf 130307766132933)) (lf 70926889590849))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 22541666164743) (lf 22541666164743)) (node (lf 103365905588364) (lf 123157382692916) (lf 103365905588364) (lf 103365905588364)) (node (lf 1486246157188972610) (lf 8560136005003482988558) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7315693613) (lf 8707908146763358076998) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 8412580081105698816040) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 8560280123490093989908) (lf 6376104027) (lf 6376104027)) (lf 2007157)) (node (node (lf 51131384569869) (lf 1144021519011135528) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138589) (lf 96766150443016) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329693) (lf 1540156) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719085)) (node (node (lf 123705863938201) (lf 1144050657881211000) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 87970325725196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 8560280138883256778800) (lf 128108608643271) (lf 128108608643271)) (lf 141304224555201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 123155772080156) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 8707655913298387664908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032805) (lf 140750105870396) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712328) (lf 87970862596116) (lf 1712328) (lf 1712328)) (node (lf 61030076833839) (lf 140752253354076) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429708439) (lf 3408255) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 9371954890327439704108) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 8117414157129253093408) (lf 68725987057693) (lf 68725987057693)) (lf 9298276040562678857908)) (node (node (lf 121508719730829) (lf 900827139937992756) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 8191201120230085984264) (lf 4228243487) (lf 4228243487)) (node (lf 141302345375905) (lf 1704016) (lf 141302345375905) (lf 141302345375905)) (lf 14093889002892771967038))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222793) (lf 94569274638376) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259987013) (lf 140746884644876) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 127556503011396) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911367) (lf 3293533) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 8486258962213521129496) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 8117360107336654782484) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657952849) (lf 9445804944504986124382) (lf 8657952849) (lf 8657952849))) (node (node (lf 101715631349897) (lf 15302418532) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 9150611991234194735176) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520916) (lf 122056528871456) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8389615723)) (node (node (lf 12819095695) (lf 1026927930309902400) (lf 12819095695) (lf 12819095695)) (node (lf 70922862567473) (lf 114358336749576) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 130856648556636) (lf 1876069) (lf 1876069)) (lf 70927023841401))) (node (node (node (lf 4764852231) (lf 3391797) (lf 4764852231) (lf 4764852231)) (node (lf 7315267629) (lf 109962706092076) (lf 7315267629) (lf 7315267629)) (node (lf 114912455598217) (lf 114358739402766) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 8707800060372300988486) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 9150341751067296202780) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653250196) (lf 8117459186528457113620) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13577380158383141290032)) (node (node (lf 119859250954386) (lf 1135014318951071772) (lf 119859250954386) (lf 119859250954386)) (node (lf 95509714830349899919622172) (lf 6493920521460625080328) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025162911) (lf 9445804910420125663264) (lf 123710025162911) (lf 123710025162911)) (lf 70926889492541)) (node (node (lf 10625612834976808796184) (lf 1026943873429831776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197728441) (lf 5903624713299868942348) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008067021611234) (lf 8707746005082144538672) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 8658034785))) (node (node (node (lf 9740205152082650513412) (lf 3227973) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129754989961356) (lf 123157785346106) (lf 129754989961356) (lf 129754989961356)) (node (lf 15705260226) (lf 8781532962685419290638) (lf 15705260226) (lf 15705260226)) (node (lf 139104127639781) (lf 122059750096976) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 9150485872852442087464) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 107762877497376) (lf 14967087323) (lf 14967087323)) (lf 8121131061)) (node (node (lf 14832378013) (lf 878307491996762156) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472861) (lf 114358336749576) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329633) (lf 130854501072956) (lf 70925010329633) (lf 70925010329633)) (lf 141304224653501)) (node (node (lf 1008894837821505688) (lf 94568200896536) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1614019) (lf 9445453618654073847820) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 8781650074967428808752) (lf 128108608413863) (lf 128108608413863)) (lf 1157564759124213952)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 138548935098396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 8117450174931155845132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 8560289152679581302844) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206988891270258692) (lf 3490133) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071953480082833550) (lf 126458870415456) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107603027) (lf 9445453623052120358932) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 140752387571806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619768329) (lf 13087506460) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416524441) (lf 7084387492795500675124) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 7674728328156437577760) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1693419988130267192)) (node (node (lf 34636831121423) (lf 1116999922052169780) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575599) (lf 7305793433487435923464) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005126304) (lf 129756331606096) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358887647))) (node (node (node (lf 10000343173) (lf 3277089) (lf 10000343173) (lf 10000343173)) (node (lf 828759099802173576) (lf 109962437656616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729259986953) (lf 8707908114877520871436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425576) (lf 8560280149878373056580) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95668115988614) (lf 3277151) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783085) (lf 8412490000317058220056) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 103364025614356) (lf 121510330785989) (lf 121510330785989)) (lf 7315726417)) (node (node (lf 828746454143238280) (lf 17047249022) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860085) (lf 9372063005305799114848) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471708) (lf 140748226822176) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 1144021520621748288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241712) (lf 127552476479496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 107598678076773038304280644) (lf 140752387571806) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 8658083961))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 126455380754476) (lf 33538393350157) (lf 33538393350157)) (node (lf 936859236700815496) (lf 127552879132686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846282987) (lf 127556637229126) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675520925844) (lf 7822194192156302082076) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976631495) (lf 114359142055956) (lf 122609976631495) (lf 122609976631495)) (lf 1666398940121808978)) (node (node (lf 33537319477269) (lf 878300894658461736) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472891) (lf 8781316786604770230280) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 114361021104176) (lf 140202699579551) (lf 140202699579551)) (lf 114852675792889672658419772)) (node (node (lf 10625756967207516209176) (lf 1035953271707844708) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115288670369) (lf 7231790286609372577804) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008067021611204) (lf 114361021104176) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 141304359002361))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 5436465167) (lf 120955809267726) (lf 5436465167) (lf 5436465167)) (node (lf 138554371817700) (lf 140751448047696) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 9150620980841263448104) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 120957017227296) (lf 14967070931) (lf 14967070931)) (lf 7852564533)) (node (node (lf 12684861581) (lf 1116999921515298860) (lf 12684861581) (lf 12684861581)) (node (lf 139100905906333) (lf 127552476479496) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010214945) (lf 120959433146436) (lf 70925010214945) (lf 70925010214945)) (lf 139104664395965)) (node (node (lf 1008911880453062808) (lf 116558433779736) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1613893) (lf 108861046964236) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 107764756545596) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 102265185058846) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023044231) (lf 9445624755439914237964) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 8560181070686570725444) (lf 7047028777) (lf 7047028777))) (node (node (lf 11544002701) (lf 3424599) (lf 11544002701) (lf 11544002701)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 114359142055956) (lf 14295916691) (lf 14295916691)) (node (lf 139654017630382) (lf 130857722298476) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330428900450345598996) (lf 13087653934) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 9298059838636526469184) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 8707745996286051516448) (lf 139103322218715) (lf 139103322218715)) (lf 141303956185273)) (node (node (lf 10805829783) (lf 1008913531397734458) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 8560172030501967134728) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 1818718) (lf 7181475939) (lf 7181475939)) (lf 140204578824383))) (node (node (node (lf 13221666949) (lf 3424553) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 126455112319016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 8707529813608332689422) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 8781695121958818873412) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409704) (lf 7822284261949826400280) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510330671253) (lf 107762072190996) (lf 121510330671253) (lf 121510330671253)) (lf 7315529777)) (node (node (lf 12550660253) (lf 1008913529116033048) (lf 12550660253) (lf 12550660253)) (node (lf 35738221977629) (lf 8117197971152999383048) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 8781641058972081029152) (lf 53332690001951) (lf 53332690001951)) (lf 17114816747)) (node (node (lf 53328528793629) (lf 1008922877850550356) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421873) (lf 8560280116893024223240) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132963) (lf 140753327095916) (lf 130307766132963) (lf 130307766132963)) (lf 8658083905))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 105564793733166) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249731208) (lf 7231916388498450808846) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501035) (lf 8707854103567829532742) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321931657349) (lf 3375473) (lf 86321931657349) (lf 86321931657349)) (node (lf 466983) (lf 9297969746852769595420) (lf 466983) (lf 466983)) (node (lf 118211594469526) (lf 127553281785876) (lf 118211594469526) (lf 118211594469526)) (lf 2056419)) (node (node (lf 51131384602653) (lf 1026927928699289640) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399599773) (lf 8117288043145546956808) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144037465621446814) (lf 129754184122416) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224768189)) (node (node (lf 106113677910169) (lf 1117019164512288870) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 9445399575458545303564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 127555160834096) (lf 61029808136231) (lf 61029808136231)) (lf 141304358969537))) (node (node (node (lf 110512261111941) (lf 3195211) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 130851414065166) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8781650092559614853200) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 3187075) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 2056411) (lf 130852622024736) (lf 2056411) (lf 2056411)) (lf 16712114389)) (node (node (lf 103914654638229) (lf 878307492130979886) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401632412) (lf 96766150443016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490653) (lf 140750642741316) (lf 141302345490653) (lf 141302345490653)) (lf 9445872513900345000124)) (node (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (node (lf 11953940559313576148996) (lf 129751768203276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 108864268189756) (lf 1908841) (lf 1908841)) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3227913) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 105563585773596) (lf 11745435815) (lf 11745435815)) (node (lf 954873085387358340) (lf 96766418878476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274569) (lf 127555966140476) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793297612932) (lf 3211601) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 138551887888456) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513262256791076936) (lf 87970862596116) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7449927727) (lf 127558113624156) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 9298113870836938735660) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294557) (lf 8560081971703559094304) (lf 51133398294557) (lf 51133398294557)) (lf 16443547861)) (node (node (lf 103914386137229) (lf 1144021519413788718) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 7231970428395444469768) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 127556637229126) (lf 141302345474257) (lf 141302345474257)) (lf 70927023726687))) (node (node (node (lf 872488965) (lf 3375385) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 126454441230366) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 127552744914956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 8781587035567761784900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1216014783430647814) (lf 3195229) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362477615) (lf 7822131139562495524888) (lf 4362477615) (lf 4362477615)) (node (lf 51132995625029) (lf 130851816718356) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657952873) (lf 8781695135152958406748) (lf 8657952873) (lf 8657952873))) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451705696443) (lf 9298276011418640646208) (lf 137451705696443) (lf 137451705696443)) (node (lf 123709890928797) (lf 8707800039481580060704) (lf 123709890928797) (lf 123709890928797)) (lf 140754200363192)) (node (node (lf 105014166282383) (lf 954870336271843392) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 8117459179931387346952) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 122060555403356) (lf 15504007331) (lf 15504007331)) (lf 1153061708313116862))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965370924) (lf 98967589650476) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912455614601) (lf 103363622961166) (lf 114912455614601) (lf 114912455614601)) (node (lf 909419) (lf 114362497499206) (lf 909419) (lf 909419))) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716799950966136852) (lf 9150620972045170425880) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269653364884) (lf 9445615752638705991700) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13577380159482921549904)) (node (node (lf 102265185861778) (lf 878307490923020316) (lf 102265185861778) (lf 102265185861778)) (node (lf 68723570810925) (lf 8707502788712033533960) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 8707908125872637149216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9372081034554964132026)) (node (node (lf 53328528777241) (lf 1035945575126450262) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 9445777875628221857800) (lf 141300197744801) (lf 141300197744801)) (node (lf 134705812644037) (lf 107763951239216) (lf 134705812644037) (lf 134705812644037)) (lf 8658067553))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754989985965) (lf 136351522422836) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794243) (lf 8781496933888400261134) (lf 1794243) (lf 1794243)) (node (lf 8389500973) (lf 8781695123058330501190) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516339626117) (lf 3391859) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515687) (lf 7822320299542938452008) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 8707863083279293595668) (lf 6241869907) (lf 6241869907)) (lf 8389599349)) (node (node (lf 10805813397) (lf 878297596391964716) (lf 10805813397) (lf 10805813397)) (node (lf 139101174472885) (lf 103363220307976) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051105) (lf 120958896275516) (lf 53332690051105) (lf 53332690051105)) (lf 141304224719069)) (node (node (lf 123708011454621) (lf 1144052856904466556) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 8117288045344570212364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643239) (lf 8707854091473201627184) (lf 128108608643239) (lf 128108608643239)) (lf 141303956119745)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 125354795368476) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 8117414146134136815628) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 8560280145480326545468) (lf 7047258185) (lf 7047258185))) (node (node (lf 147336437276676) (lf 3375445) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458745999) (lf 139652204838996) (lf 131404458745999) (lf 131404458745999)) (node (lf 1835217) (lf 8117288049742616723476) (lf 1835217) (lf 1835217)) (node (lf 69826438291503) (lf 127558247841886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 3441023) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 9298185928430976794668) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 8560136014899087638560) (lf 68725718556701) (lf 68725718556701)) (lf 1693423836756607080)) (node (node (lf 8117414157133615890572) (lf 1008913530995081268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341871) (lf 8560136001704948105224) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 120960238452816) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358985967))) (node (node (node (lf 4630618117) (lf 3440927) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 95668786282536) (lf 128105521225897) (lf 128105521225897)) (node (lf 40136939708425) (lf 8560280119092047478796) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 129755526299716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10604372102) (lf 3342685) (lf 10604372102) (lf 10604372102)) (node (lf 4362477609) (lf 6420241640352802766872) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045589) (lf 8707655917696434176020) (lf 64327672045589) (lf 64327672045589)) (node (lf 8657952817) (lf 8781713156148537688168) (lf 8657952817) (lf 8657952817))) (node (node (lf 6789122479188201341064) (lf 15436636262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026781) (lf 9150620998433449492552) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 127554087092256) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8389615675)) (node (node (lf 14966579343) (lf 1035935129564659776) (lf 14966579343) (lf 14966579343)) (node (lf 70922862567457) (lf 8560226073697495678984) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162520133) (lf 140752253354076) (lf 59930162520133) (lf 59930162520133)) (lf 8658083965))) (node (node (node (lf 9597689991) (lf 3473717) (lf 9597689991) (lf 9597689991)) (node (lf 4094009357) (lf 116559775957036) (lf 4094009357) (lf 4094009357)) (node (lf 128106595131529) (lf 1163278) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726115) (lf 8781587036667273412678) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 6420241642551826022428) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 8191246162823429537812) (lf 1761367) (lf 1761367)) (lf 958563)) (node (node (lf 119859250970770) (lf 878296495940796446) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115557187765) (lf 6936642379230459625480) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 103365904662576) (lf 140202833862815) (lf 140202833862815)) (lf 70926889361469)) (node (node (lf 10625756950164884652056) (lf 1117015865977405536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557105825) (lf 81373255860236) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062977070778040516) (lf 8781532981377116962864) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 8658034753))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965025420) (lf 138550948364346) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465223) (lf 108861181181966) (lf 5436465223) (lf 5436465223)) (node (lf 130307900350637) (lf 127557308317776) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 8412670153098246389800) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 108862389141536) (lf 14832853203) (lf 14832853203)) (lf 8389566565)) (node (node (lf 10537312397) (lf 1008913530458210348) (lf 10537312397) (lf 10537312397)) (node (lf 103915996946589) (lf 1114120) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010313297) (lf 108864805060676) (lf 70925010313297) (lf 70925010313297)) (lf 141304224522429)) (node (node (lf 8265006124671624773784) (lf 98966247473176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 96766418878476) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 8707908134668730171440) (lf 131407143526599) (lf 131407143526599)) (lf 1157564758855778496)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 139648446742556) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8560172032700990390284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 8707908141265799938108) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 94568470126724) (lf 3539285) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071961176731410574) (lf 136354475212896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107619411) (lf 96766955749396) (lf 6107619411) (lf 6107619411)) (node (lf 139654017663206) (lf 129757942218856) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 18143619751945) (lf 13087522846) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 107762877497376) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141303956283625)) (node (node (lf 52229017165839) (lf 1135014320561684532) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 7674728314962298044424) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564843680) (lf 130855843250256) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358887615))) (node (node (node (lf 13221568645) (lf 3326241) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432255142) (lf 116559507521576) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57729796874309) (lf 8781695091172493295628) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 8707854102468317904964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 9150359763266782461976) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 8117414150532183326740) (lf 121510330785941) (lf 121510330785941)) (lf 7315726385)) (node (node (lf 828750302635278472) (lf 878294296514854936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064438813) (lf 9150621013826612281444) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 8191345248612301635616) (lf 1826911) (lf 1826911)) (lf 16980599019)) (node (node (lf 1318945) (lf 1008916280780783688) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288176160) (lf 129751499767816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13134604257418583777378) (lf 129757942218856) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023808609))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 136350985551916) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560226109437932765320) (lf 129751902421006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1126030764565946594) (lf 129755660517446) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980840616371656237060) (lf 3244397) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134152768102548) (lf 8264916049926136627228) (lf 134152768102548) (lf 134152768102548)) (node (lf 122609976533143) (lf 8781587009179482718228) (lf 122609976533143) (lf 122609976533143)) (lf 2056437)) (node (node (lf 51129505521685) (lf 878304193193394216) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399665325) (lf 87970057289736) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144037465621479638) (lf 1441840) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 114852675792889672658288700)) (node (node (lf 88521357631641) (lf 1117018065000661092) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695665) (lf 81373255860236) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 8781587024572645507120) (lf 1892455) (lf 1892455)) (lf 141304359002337))) (node (node (node (lf 110511187370119) (lf 3227975) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060943) (lf 126456722931776) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 122055320911886) (lf 6375989319) (lf 6375989319)) (node (lf 130307833233580) (lf 8191345275000580702288) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 6862999537914772619308) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 122056528871456) (lf 16846151899) (lf 16846151899)) (lf 7852433461)) (node (node (lf 14832345229) (lf 1135014320024813612) (lf 14832345229) (lf 14832345229)) (node (lf 7084401006900703232156) (lf 129751499767816) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12987084341976450695248) (lf 122058944790596) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 139104127525053)) (node (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 114358605185036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1044962122311188646) (lf 8117450201319434911804) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 10920940896786848227366) (lf 105563719991326) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1035945575462789314) (lf 114358605185036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835916005) (lf 114362363281476) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 94568470126724) (lf 3473751) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941189365801) (lf 139654620758136) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 1212436) (lf 14698602707) (lf 14698602707)) (node (lf 7449976937) (lf 140753327095916) (lf 7449976937) (lf 7449976937))) (node (node (lf 10330428896601853558792) (lf 13087703092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228358203) (lf 9371846814931498893376) (lf 4228358203) (lf 4228358203)) (node (lf 123709890977949) (lf 108862389141536) (lf 123709890977949) (lf 123709890977949)) (lf 140754200461544)) (node (node (lf 10805829775) (lf 1116999922454822970) (lf 10805829775) (lf 10805829775)) (node (lf 17114325179) (lf 8707745983091911983112) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 1900648) (lf 15504023779) (lf 15504023779)) (lf 140203773386943))) (node (node (node (lf 882786900221427845) (lf 3457321) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1044936280432255112) (lf 136350717116456) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912455614661) (lf 8781316789903305113614) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 9445777908613570691140) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237139) (lf 3514795) (lf 1237139) (lf 1237139)) (node (lf 105564995961004) (lf 8412580072309605793816) (lf 105564995961004) (lf 105564995961004)) (node (lf 134705007206549) (lf 8117450179329202356244) (lf 134705007206549) (lf 134705007206549)) (lf 8657903697)) (node (node (lf 14698143901) (lf 1035935126880305176) (lf 14698143901) (lf 14698143901)) (node (lf 68723839311925) (lf 8707493781512778776584) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 9445723845626832846880) (lf 69825498701855) (lf 69825498701855)) (lf 17114816731)) (node (node (lf 35736342749209) (lf 1035944475614822484) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421857) (lf 8707854069482969071624) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425541) (lf 140753461313646) (lf 128108474425541) (lf 128108474425541)) (lf 70927023611969))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 116559910174766) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 7674638246268285353998) (lf 745551) (lf 745551)) (node (lf 7315742765) (lf 8707863110767084290118) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339658901) (lf 3441009) (lf 99516339658901) (lf 99516339658901)) (node (lf 516135) (lf 9297996768450533867548) (lf 516135) (lf 516135)) (node (lf 122060220711062) (lf 129752305074196) (lf 122060220711062) (lf 122060220711062)) (lf 2056403)) (node (node (lf 33537050976269) (lf 1035935127954047016) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 8560009900915381501960) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144036915530088606) (lf 130853695766576) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 139105067180253)) (node (node (lf 123705863954585) (lf 1135033563021803622) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545776) (lf 87970325725196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208364209916567371814) (lf 129754184122416) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468943) (lf 116561655005256) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 8560280120191559106574) (lf 6375989263) (lf 6375989263)) (node (lf 7449960551) (lf 9445732879214366670928) (lf 7449960551) (lf 7449960551))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 9297996777246626889772) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 140748226822176) (lf 1810525) (lf 1810525)) (lf 16712114357)) (node (node (lf 121506840682645) (lf 954870335063883822) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808193998979228) (lf 8117360100739585015816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 114362497499206) (lf 123710025212065) (lf 123710025212065)) (lf 9445872513899808129212)) (node (node (lf 15167963299) (lf 92369446043676) (lf 15167963299) (lf 15167963299)) (node (lf 11953940565910645915652) (lf 130851279847436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274597) (lf 8191246184813662093372) (lf 7047274597) (lf 7047274597)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p34256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236c437506589fa0c9a831c00f20c3067c057505fa086052282ec73f0f49416e0278035010141663cb828f0d35415e8098530a0ab1d3c744505384ce026a828c4bf0dc640a41f9846c919f23d4467504f8fda1e0437c87eea09b1264371504b843a3bb2824c03902de02ec07a5047816a005c0a75045829e410e00b80aea083030405f84dca07f1cec0a6503d87da113c7e2503b805e16c477d503982023f02039c8a7110d01c6039800100e140de2258488a06b2044819c83503a940c608684dc904323b4410489d91ea2272817c20705253fa62bd848e9f333fa43ca8f989f5f13b47d7502d809e00cc042483790ba20da815c46d2053195432986e2a04f0eac0e8502582da14c27cccf990aad393e0d780b29c93408c727847d1c91408e23984711cc140862768fe91eea156a80fc589091540762c1848ea037007c2364fd18b0a3f4280cc79f0ab5405e3ca869aa02b02ec0a650138e760c9a808c3f30dc5403e0198098a01b0c441ee500b8aca1452804c1690131401e2c6848ea00b049c04150038b12123a800c12905e13ffe1f6844d1f893ff602780b09ff7003c7fcc1af015d3fde214848a9feb0e6c7f9c743064d3fc62c0848e902b217440a4fef8f1e1a6a41ac8db1069229e47f88a69fdb11cc72c4feb89da156a7f4c4ed0f2a15f42ad4fe78e061dea7f2c15d0a293f8e05d87829fc3013c0574fdf81763f7627c81489fb7060c04c4fd9804e02427ebc5610a613f562ba8e8c9fa7009c0364fd18f2a156a3aec75d0ed21b8a456c8d911590f1e1e383d905e13f3e74285711a593f362f484410845212645b88489f9706a42ac4fc9911a22bc243845f0a253e560178f94813f004404f4fc79d96108a7e2c03d097a101a7e1c02d02a6023a7e0c08501060c540994fbf834a069c1784fbd84063ac246cc8b711b13eee18a81369f7311ac2ac4fb78212136a7b1c39f1ec53ed61ab82d29f671cac3d7868b0f110b5606f830b05a93ec60358817902e23f44014faf8afe14c2441c88308c93eb643588869f5700bc7d4c091090e3e9e40a885d11193e961cc83de9f470244407806d100f23b44034f7b8522084434b49099ef6242246ac8ff11a93e861298dde9f3f0c64774490b921624227cec1e707c53e6e40c886b91fe21aa7cacf95011d133631884cc9f3304347cbc49909b93e561fd8f93902a21744384f9190ee23b440d486590ca219c4834f8f819e0b1a42cc90b10b13e361d082909f1708242fb4f83872a3e0a7c4c5bd0dc53e1e7b882c69f0b0c5c7af4f83840e0adc1484f81840e0a6a7bfc3a30d3122663758ecf0e2a3dec44c4ee1843e0b8c770883890a31c1416b47ff8ffe2142448c9051121047e3fe811e9efb0d9c183870505a9214e171871510a63dee48588ee907f238c41f4f7990c623ce47a88f29eef1c043be47fd8ffa23e27bac7350ef53dce41f88e311ed3dc642688f09edf073c7b6c80d11fe20ca7b5c7050ef93da63ff886491a3227c47188d09ecf1bec7b282e70e41239637f830d0e41200640088e50da920a642688289ecb167c2fb484d920a21327b1c7410f493d86400885305c520f647a883c9197242c4654827823a0b8c77088269ebf1be439048e191c623827aec70905ad3d6e14282f09eb31cd43bc825f0ef920ae08882f08ffb1ff44154f5788562da27aac7410dc53d4e6e6874b1b913d466ae825317dd3d3e465890b10713d364858898852f1cd43d14295852a0bac14b482391b6208a7a5c49909911e0e27981488eff1e0c36b877e9e9304147a3c49909b53d1637d8f189e871c0c3c045d587060ee41718ee110bd173e10685a70be90f9e36b86df098d04e62e786d90ba904c609c82e902610f8e1f382e507c53b7e23280951dbe21ea7a0c3171e7f1bf43924f3d85ca0bac11d4f3b82fe12f42974f398176052279bc1831e6b00ec04c4f338fbe3cc61cc87a49e5f0c5411e4f2d82f63cae01c80989e530f5c1e282f091af235c436c8ed10d93c9e17583de9e4b00e40c480989e470c4c3934f2180761022211c3ef08453c7e01d809a899b0c5c39344c5898a1b6c2664f1d8dae1b7c2614f1b820a04da11fc2090bf108e611c82e7047d3c6618b87249e2f0c643934f1586321c92789c2111e23167c2fa4f0f8df61c7a786c4db0dbe1e92785c0af01620214041810d07420c547654eed886a3bb2784c3e90b6200ac1fe4f07822e338a782c5151e072044780c8db11553bfe026847b0149211e38086e28ff31fe44234efd8c9a11b277dc3fd0fef1fdc4364ef989ea1b8a77bc64d0ced211647f88449deb0134779c277014d3b4676888449de313e42364eef8ea219aa776c04900d93bae323827504893ba637c87229dcf08c40424ee5862e08d2473c4d10daa226c48288e68fef1fdc407809090e723f44394ee385c6212c770c90b10a5210e4218edf91fa202a76ec04d014d3b6e01780909d9b0e9439a8ecc9db311841224ed790163b5647e88169da704941784ed191fe206245ec8bf11793b3e24984d09d9b153c3eb87a481b3036406e80229d9708241784ec98de6199475d4ec7862a041426e813500aa01fc2114ec5870a070c1dc4ec38d2a3b0610885fa9d7f17fc3088af49d7b08242fa4ebb8bfe166c2db4eb985ea0cec1624eb7820a136a75ac22f04520bc2759c2f506560ed2758c59b0bbd) (ReplayFast.packedGroup 6 0x105c23b84d0a0ff11e48574895835a41fa36ac8950da9469e8ae846ca34b124c2cd84b30b6e22dc449489b84063d3c7de48918926134425988911135468e724814ea34304ac847519fa0523bc242bc11b10ae228a8cec3ef1df9466e8c89199839e465e41a881ca32b048c178519380be0bc28c8c47f232127a609889e8a323065c0525181885a46028c7c0a51dae023a8c6c771097e14ca8c5c64d1de14626299814d230f0e74809518584a623128c1c04300d5460601785b122ff458c047517d822e01aa8bdc4151f2202928bcc5c51e4145de2f48636a2eb098404e51739f2642ca8b8c823102144fe37f913ea2df17148504fc781da1c2c07744259f8e10928b6c1a91fc145ae5688fbf1fc145a62c58530a2cf0c2416951658122458e7c983fca2c320648afc80d01214576328915b8c9e1b8a8acc0ed01de1c2c16951578e120b628aac41504e2175c34c51538496191c7ec9151902a220a8a7ce7d0dc61944236514d8c8e21528a5c5ad07f945261f6846ca28f17d48a2c6e109b5450e10b806ca2831934851513f861a1c8a89ec0bd094503de20a8f911db903c607b801101e144ee7ec906d1fa544e612486768cdb19b4236513789f61b8a89ad02305162b440d381a51f7e3ad41ea82c0a267166c10185df0de6233646688810b6d44c633a906b8ee21d7c73e906b0dc544be0cf90c4a25b0e6c809512ba24e41a2894d06d011d449e8368fd8a24b05842568f94a247202c890ced52209447e76b8edca1e300dc878511d91fe020288dc7650dc544663b5867491db204c40587f91daa23b288bc8431dd53f1e3268055006e110c8788407010a108409681251e923f1c3cf82890d35109602a83ef006e110c87890a1080e021409385c10b8a089c2fa8424a22b12b41fd5113a20a20644068092a223127c2a884daa21f098478f510d8e9219d2885c80b012944263f887ef0e6a1ea2883c39f0e821ea27c4c5c31f1121f62db88b710f944161398edc9db33b647f75103890209fc7f751019f7e02bc0598057050e0bc287fc0af00ae0bc2867c481219d43f62d68676a1f7087421d806d213e0fea87cc4e50a253b4e0968ed291c72054047442591c61092844d08910e943de381877ca1eb21cc40150f38b8a19da878c44321df015404150cd9fa21e5486650ed8f2a155a875ced5014943a60d0814d21cf0c9c80986df0dae132429950e58dc2174a871c5e9083d438620390df8e0e173286ec4a50819436e13990d91032029a86cc8450c8209cc42a800b0489435e84f83fca1ab10bc1fd50d3914a144a868d08f0101433e0218ef2a19b11ac34b50cb8f521faa864c3db03e5431e307861100d943160b38f38a18710a404250c184620b0220cc4cf083142fe1438326a17b139444150bb89721b8a85cc161005a025285bc03d0819118e23185149df7059c77d50b589f23f42859c4ad07fd42c627287f4a15f176420a50978786425a856c027011d42ae01e84bd081942a614580b0a14f3ad416050a588823f12851c5e90d31423602180a4a07709647ec500182424002811c28b01653fbe02180a69e17016c05a4efb817603ba10ac5eb04293b1e3208273048d3ace2ad8e498e820e7c193490584ee3b72481c5e9084523fe113822d05e123f602d80ae91eb010c4058ed5014d23b60538007048923ae013908c91d3013c78548e389323b1a463c02f1df523161f4903a918719547f743fb87d20fea1ffc3e907fd0fe61f483f887fb0fa41fe441987d6106220bc3eb082d10561f5841488270fac20948bf87023aca433ce4908de408a416c8671059217647a88c48ff721743fd482590ba209240fc85d103d215647f8854801b23fc00648a1917e228244ac8bf112922de47188c6916324144814881920a230a42dc8b710b521de47688768feb23f43fa47f391fa1fca43fc8fd11611b5647586d490fb23a436a44659102119243dc87f08c9215643e84648feb21ec23242e390aa0b8a006c7f500191fee3fd800c8fe71fcc0064edd88f63b72850c03708113ece1c78fb29f6f12847db4f678c3e3d9a784c43b1e11109e1f78426883f0fbc20f44a387e2128a75cc6f51d7110961f7842488430fbc21045ab87e616aa202c3ed080910361f6840c88170fb4205440987da10227e2c3ed1f893d163168f449e430fb479048db894a14ba45ac8db1169427e43588049cfb13c473e509d85060bc284dc5bf0b8e1b8a7e5c4ed0afe3f2a84cc28b0d31422e093908aa12f0f548475095809a0fac402881910ea01ac03680a5014e104c07d838d040242320f6c805103201ac0528113032207b2847c051211d424e1e18289058142462eb8636a11f014c178508ba11603ba846cfd300d63b861808ee0a117005c0404f4f9e9e087a404c85d10114226406808e811708c4044c089001e022a843c7010ef542162c3848ea1071d4428a508180923f4a568c059051a02c2567cad1054e2b3a83fc1ab05e139f627786e29c93392423b84791cf941f6804826aa0f71a4c23650799d8218d2456c8ad0cd541de11982f090af0b8c4338856a0eb0c3c1ee50738c7618e42cf85faa0e31c5c3f8506f88aa18da203c3ed080d417e27c81af20bd01c610e8070a0db2014406c8ff101941ae1f8846ca0d3009c8254dfb876638326fbcdf70e9637ea833c9ab136a1edc4d848ab9156)) (q (ReplayFast.packedGroup 6 0x2bae57a8aed0c0a2baa57ec043248e01b257dcafb04af4c2c12b4afb95f6094c1288c0295f74c0c6064af98ece41c257bcaf716062bec1958afe95ef2bdc57e833515f12bde198833f15ed4c5e9898e47262b10e470d5313885e10cc70f53119c5e395c2178bb6a1af00ac86b930ea60b039498240ff820603fc011530f887200ac0354fb188ea029a70cc475172f010c7d880a6972b2e5470c8b96a61b1dbc29a530b84b24c0a984c5bd1cf945fe017917ea60f21b41fe41098212008a982c70b05ad353e12d8d4ea607357412a8d6a84af095c5fe4107820e008a486c043014522ee39592910eae22c448645d5921622ea151c2a304021752980c475015102ae026847b0155386621d84351c312e5621b8431087a2e52979c03107f52ba69798ae884af096412b8bf095732ae43318ab4a3c71bb48f152ff91e6237a597c85912012bd630d8609165d181e30386190c3a2bd23fbc02f0fee0fea97ec04300d94bee02e8422a1f700ac87d48c787d2231a97cc43317694bde76a8edca5eb18847b252f38c3218743078af2965b423c0434ae995d2184430d8b2c95d32bb43068ae8a5e3202c04850eb808643ac40552ef83221562976c161256e4bae7818512a5d34aec21592e7910e4b964359114a5c713942388854a5c3203c406886d110e0fec24384a50ac214d296fc04d08294b7614f8fd8a5b7042c0808082a5b300bc92752d79e0214627f9c1af1fe6006c05752d58066475a969c18d25a3097404e52cf80220262966c31504754b2e0268412a23b3b4c88e52c98ea2145a963c8ab0a2d4b16223848aa5870fec960c8ab0a254afe0cf8fe0a57b0a0c76950e9a1d2052214fc02700863fbc0528fd300d60e3407c829f040223aa95dc42b24594ae616580eca56f00b40b0808ea56b012420952b3805e023a958c6d70e454abe3188f18a55b1ba438752ab885610bc5d652a9842217d2799c7350a963cca953c4f902951ce6011820b05e11cde39b873908d94a961c78788a547180475852a1851e069c059529f88920154481529d8856121a94dc1830a5d3d067a28f4108154a663f787ed0df23c6294bc3e90872231a94ac6ed0e294a4e02d80b0a5231cac3c442d586e60b52931c6eb0f72498c389528f819e0472946c64d0cf14a2e39a87a4a01713948055279901e2034436927907f94a26276846ca50f1e5434e5285874a1ea2941ced723c14a06251915aa4ff18f43a48678a4fb1b2446f889d919e2274369c5df0da6134293dc1f9040a09120fdc1fb03f220ea93cc049100a21d4035806d082a0c0444d52778c9a19d2273c04909ca139a8eed1dd1e7120ee10f883b0b6d49d6024912900560fa44028875110e01ac2098487022a15ac0e3808f1f2a203c448886d0de60ff28c4d189029149ce28083faa4e311ac33b526f82da49b6279852ea4d73aec41dc881107549a6235852ea4cf015c79452658e22498e7bc83b4a4c315f4876525f8072062404b525d82a2145292dc02922f94966328864f2177130485d524b807609842e2924aa4af13e492ac16f1e71494e9288fa724594946013924f82b6023a915d22b090d49360c19174a497025c206852b0cf54926279814ca48f43ac401524588ca3c04288524382ce068c79c515b8cf619dc39b915aa4831714855523f8b8a3bda91ec1a9015d48ee3b5858b0a6211ac33a52398dc2195a91bc887090d48d6328864f097612d437152339dae440a918d0eb110948be40f888ca45b15c4243522b9012223290cd219082948862379220a4530124894c0272251489e3b5852ca43f11bc013915f243d489643b8888a43f01244028875243d488e0398518a4430124047880b101e21cc403921f882a1824840521d8052201c8be521b805a024290cc6031dd9485e2cf8422a42b11fc0cb80a8a4270c2c09952119daa3bfa907c4f90369483643583faa417193434d5209903e220a903c02b08f610bc84692059f360ff27efc1af1fbd480e38482d2a403085c15e514d88f245328ffc80900d906c60d880aea3fb001403451fb8b3e1b8a8fcc4f709ea4742473c5a3041607fa274c6410fe9139e27484e7005610bc209806b01f60fec1fe8413082a12ac2cd88e6a3ef159c0e851f58c8221528b7c44f22dd47ce22d8fc4a3e315142678420a3df09cc8f6c641048947ae0a69187029123a602a842311d21082779c4811de547a60bb8098a3cf12b488a88ab21f147963a585730a31478e17d8710a3c309fc76e51afa35e1e0a411c86f10e2208c40487418e8203528efc5310a5e1c0c39b86e28e830014035439f8e820e7c3d1509f808600c48be909f222947761ce814ca22b00c488a51db835e3f828ecc8b10ea9475e130809aa3ab065c2b3919aa3a713f427d91d09fe706bc27c80af016611b400b82871fe6053a8e8c5c10b921b8a8e7c049005210d483f90f522f947367808464a39743e48c8881f115d47260c880a8a07340e404151c7841a169c0ff51c3809e427447f91c2a38b0bc48e1c12b20b5470608684dea0ef08ac83b51bf901a3f0a8dec47d0fe94276057909d016146ee8b18094a3730a3414782f0a36f12dc8ae51b5836206cc178509d8742427287cc56721f146ce00280d4a36305cc80a51af835a46b62368ff3029946ae276852ca353201440690ac9097212c162512982a644a48be50af882a) (q (ReplayFast.packedGroup 6 0x10e486b5221804e48829fac4511dcd4b2e23d92ca9ee30bec7b8536f8f824fd2838c03120e14be6013936e9a9f10c497c4aeb84b2353a303c60715d5487e21a921ea24b0fa48924ec7849a3b1a859c031216516a62d4946ca7f317fc9fc52df88f64b7a9eac38b27a94a5617d9294a16b068c85a4fbd8c063ef29f7c36727dd520e3f08f9ea90300ec20342d58e0a0b52082c1051f2d51fe54f8a7d0f8a2a82a3ec3cf058541fe216907ea8f73eb41fe5479888a12328e4d1c91e7151de08081b4a04b13cc81254759f3e18eaa39c77728a551c60ce81eaa8df111c246546d8e86195aa35c68b0a8d51a611c831aa8cf00d40938efa9eff3dfc34b53e388a2022c11893e3092151960d083c303e1518e223901e9d7b167c3118ebca2e700bc8b992b691b74dac46d92b2a8c30fa47ca545f8076025a069c11701a53f8e0b98fe2a8bb110c850545b889a4282a2cc049261d515e973922ca8ab11bc2199364a8a713cc0bc8532a3cf055c8f3545182d60c8c0d08146a89f068c27c816b02915136131809aa0af159c27292eca00b15ec82b4f91806a401277ac04d08f63e4477a544b9f2642e2a24c3190e45511e01b844f1dcd511632d87f4a6b300cc02a844726b1510e1388fee83db010c0f6544181b6008aa1fc51d08d950f675a82c2a87711c42b18486a87312943fb541588e25052a1bc043232150d62728514a867096446251ff88da40461f89010a35f10ec10e91ff1e1120960bb84f30132004400a91ae8e8315c421c802b095a045c0ab8fc9101220943a0543182de3f7aa17c43f091950b637e871ea8574554401502b87da12d428d902aa40309c4900542984da2932a13c3eb09ca11dc3fa50bf89fa02cc85f9400a84b1a6434e83a50caa508e2a787a4a84316b4202524389f2490aa0fc44b0b8a1022a0ec4e50a2d4cbe28984711e024cba8f8c47f23e1506e01b8443080d506643488711daa202405382a500d9505e88a811ca82b15ac24352cb885e4b2aa09c4752459504623f80a4a81f00e404b51ffa3fe21c2a06c49909b1502e0278fe1006e113424581df0105502627291bca80f10d483f5405889a1232a01c04f2151466e0cb919aa7e30d7c8964f71a7e23dc48f154018176051a3abc72f0ead4ffe377872f0cc61d529fec6f5058d4fee29e9344a7f308143438eb098070c146014843908647b2932c2fd0c361bb43e79264a7ef1bf495753f58dce186c38853f38de20b1a9f8c6ed05894fbe18393ed8e0a0b4a9f5c7e306263ba29f4c0df02654d0e3769342a7cf1be438f53e58e0a1dea9f1c1e905854f861d187a6a7bf0e6c34d50eba1d642b29eec90b0f114f6e45888f0a7b3094c6d053d78ede14c29eac7330f154ef69de83b8a353009c02191a900d94f4e1848f5ca7a316b48bf53cf8c2245fa9e6c44512054f2637f93c8a7970e5c1f04ed990163b5440987f91db14f261868724a78f0c3437f82d2a2ab11ec8aa53c584e20b029e1c76d0cf14f063bb8678a77f094c04a530586164c129decf790e25444e1259112a7770fbc1f89322a77324ac01153b786261f747d253b58742020c04292db207204ac10382f0a7671bf478a4f919f2241fa9d8c81f11714ebe2668f1701014eb61b483e2a757056c049538380664e0a3bac7750dc5011e27693aa808b011402353ab8af6156a9d4c16f1e554e9e0d680bb23594e962c1848a85a30c2c16853a383fe008a9d0c05501094e7e026907e80e701cc28a539d88d2008a9cdc28b2525012e02581930149491e923806aa733064408981eea72f02ec86284fb0f063f1c26180eea72b00642e78422a72711e49b25391888e4e3e02a8422a71b167c2f9538b8066026a87ac049086a3bb487a907ea71305dc8075387817e06740a4538586120b429c1c181012d4e060ae9026a6ff09cc053527588de49d2205c03708154df618580e502694dee1b5877ea6f3065c57e537780b617bc21152198056221c442888910d621cc403921907f9406e27e832520354bbe23d92eea6eb092c04853738c7e191443e5155809a3b544399155014d4dc6131809ca10705742b384e521054dbe0ac8094a6db00ac21c83faa6d700bc1fd5369889e42829b3c43f080947c6272887f1daa159c8c88197008247c2977c8731daa013496580a5099e4bba93dd27b1d614d960248414a6c715ec245536184b2024246dc15111b54d7e1fd88ab0a214d7608684daa6b710fc2035359810610840828fc0a6af056c471c51511c622ba9aac11303e94d4e06084a2a6a31604244534f8e06131a9a6c1a911f94d2e3b6867aa69313b42be9226a68f4bac049528f85f24a3a9a2c0fd1d9d4d0e17d8712a32701748c9534182ee49b299fc04322514cf621c804308ea202c4078ed5100e029c052806d261e4cee07c838d04020c0441353398076103299bc04308ea48ae915806aa66b0124217806a808f011c7b0533388f2104a998c49309654cbe4458486a65b0fbc23648538c2a0864429532b808611d48468817261d4ca602d8420a64f0b2442688f125294c9618883e0a647041426e501ba0360532990c439090d4c7e2148404a63b3dc4164531b865a298a98cc47b25954c2e23a8486a0e3057c0474c0d8ee21d9c74f4a099412282c1fb8a0e98071bac3894b038a4a1c0c3bc4aff8a9e0e943d34af5831a025a576c42309b9) (ReplayFast.packedGroup 6 0x424c7ad559f820207c2acec2532b0e231463c559b910a2224acbced5100e0a7aac3cfd12b0e565aaccce6b095a3352acbcd8d08a2563aac3c3db1fa208c41618249218209c4017958d189d240e2f4890325f6561c75a4fd19fa22dbaacac4812b2709fc476c8ed0121564689b814eab1f163424850b188fe42c2ac6c4752a9b0244409880b0ff23b54aa6558b88a21242aa6d54d014d562631b85d725bd560e0c881f0a74311249d048d78c82235a7e8d0072b123f42a22d5850e0218ea7e8d583200e313c129804307d23f6446387f7101620344438d8d0d464c2ca228fd10a0236b2a22c47528893f4676a84752616029432d81910fea138c28085391fa23a12ac1c2532b05481601784751fde1994902520d894a4832ac1d0072b06562621c8d8c920717a4481863925f6017c38e82f12b0f0a243cb869cab0b18ec31c859f0ba5560e62783db0b165606017809110163b544078807008601ac089806d042e07cc160957f832209c4486557d832207ba140c0f9071a0a044755553805e554aabdc47724f15526aa487eeaaf3203443588daa78b010c40288191fa63fbc10b93c4aaef094c04840a38322028aabac02f0a5a14c42528151299955ce27981790a614ed602793b4aae3161c24454fb82e653ea8d5c57b235555be0cf81f0aadb18bc22e54358ace50d2866c1a9219955ae12c8da0aad31a8c6d1556782e63f7a986c18b2619524e01785b129254b2625684e5259155961aa9012a7df4fbc0785563885e4202063c0c700d555865d1955daaba231aaafc4eb1001074e2b683b303a555762d88d928c8b191427587f4aab708442fc555989e6053aaabc7010ba51e2e48487888bab1e2c2ea8578aaab21cca2a555388de49e2aa8c1850a694dce3219372aa9f0c1c1784eab88e23aaaaa6c00723d9552e05e84c2aa931a5431a554780662dba831d06320115516057801701da0c1c0f554c980664022a0bcad125420c1c7df48a3a0ee5322416c8a3105a505aaa1c3130c6955063ec8296aa7f081c11b553d872a0f7aa9dc3950525235e1fe88d70cd5502631f9408aa7306447f155378ac24d02a9ac4210c42109aa99c11719a954c61f4887309ce1fd2a97c63f08f21fd2a96c63f08f22152450c8a12689208e0158117222a12b40ab88229f7b13948fa4f4f9f7a080c08d8f4ea4f73b3c468927aaa571904a1352d7a22a12b40ab92d710dd54a621084270bd21172a5ac5f1084d44ce024846f0056221c4428889296a21ac439880726da0ff49b2913300d9549e2568d2aaa4b1af46d04f1b9f6e03d4077830b1e35548e10c88ccaa43124c36a9330aa3f0624299471b8e3618d2063c0c70fe540560b79014919b166c46685deaa3b54646c6551b9cda33548f38e6aaa33543c6d05517872e0da41ee55158b6233e2a89c33f1ee1544642291ecaa1f1af46ab550da22a366aa85c12b05e154260c68266aa0f061c04b550582e20532a81c10105e102e609180b9022137c635a86a31be154062b58fcea9ff0e6c1495045835e4112a7ec0bb02e203ba869c4e50ace055c25690d2a9f713cc29954f982ea099aa7ac15729e953de05d816f01dd53d625690f8a9e705dca78c4f3029543fe27c90fe9c97477c2364baf885639525d1cbaf085a10ec5d14baf9c9610bc5d753b59fc24ed47fe54ef82de5002a76c4371769525e3269496a74f13cc9d351b189e646c2a75c573075e0742a74c04f00b61162a73c28701660e5c15f54e5829a03048ae54e382b2059469154e1a1fe063aa6fcf03012906c602b81b0a9bb05646864b93849e2e4aa6dc3ef08ae2492a6cc3cf06fd535e2358678a2034404a6ac2ef00b24272a69c2870165534602d88fd034a427269ec05b084d3436686816502c23222686cd0d02be323a689cd1302ca34f2960c4ad25824452a67c4990985533604a8f9307f535b61278d6c834f0a1c0d380b4a99701f404454c99da60222a63c3d5045e0b0aa54c12720b5512e12f8ecb8eee19ea5b1d44b22292d765b1856f16b935163bb94a9297934e66a685691a8532462b1856f1a8923a669c81611921041e03e9293050e522c8e1407da5260a1c47e804f045a041c03e8423084204347654107845a08c49498287050623f41f79403009e23a4a4d84270b9e041aa62c04f006a530e2298084a9833234a5fc15f1a1552f612f93c0a977056c87c54b98cea11ac29654b788f24ad2a5ac46f00924862a59c24f171d52c61278b8aa8f751eca0a51bd89ca191c8de4603901e201c405887308ee42043019364a95f012483f4ee7809e00d477354ad8a2a146422f83f7090d3a962b585751d4952ae05781ab2139410e0b6819f20861e0a89bc4fd226d52a62358530a94f00bc9ba53a79fc605cc9d354a5a36e14caa51c48d0c5e3bdaa50c2111dd218d2a4fc45d084552760d480b2a1ff02ec0a750998dae1b742e84fbf9f7e43fa085c28b0c9a4264854869b057a0afc059810b074a0c3c765549b821a0bc2a4cc379027a0dfaa4bc5e92131465615e82bf061e08ea868d19521a152563bb81851f5d524e21683fc820f013c47f807d020d524638085d0a91f0f24161548d88a21232a45c12320b55226a138884a90f0ff47d6943aa90b0404099539782ce4e5a151c2fd0545498e17f9262a1b3093486c5265855e49929bcc47f26f14aee23792baa1af)))) (q (q (ReplayFast.packedGroup 6 0x457e017915ea8530e740da52798eb61fb2322c2852b19118612988c71c165214322927904a600bc23083fd10e2205404a81532b56523464e4461a4f208c423080ab0b5a56acae98fe108a250a2ae9d4851b1956aea42927908c2013c01a93f51b19521693c84610d465116a018da2a85318ec04483192909191693c823108c2500c12980ab0cb20fd467e86a319e21144322527b99c24a7c665446188c256aa32dc1711e71118693c846104a619641fa8451046219162488089288a1914463446184a650a46c68253005e024440588731daa204c3fc87f7118e11842fe92790d46313c32d8da3253e49ec6c05595805e5652ae8c3d10585531608394c4a907064477f5445a9065112ac6c28905e155eea098fa79f4e4b62aa9c15302b22d3aa94cedd0d0e4b7a93dc47b009a4b7c98c91e10096464493d52979d6a0af293ccb6f03f346140fc51879dd21c8c37e8532950f0f24160484196c633d236acfe32362461ca7d46458cc62a1a2aad10319c107e66cf825303f249e42aa848c8af3056c0a98ca08aab02ac67984450aaa44a40248d808aab02ac679802f0122203c4368807101621cc46385af0b661fdc14e8659011a11146c08641009242040358217022a155413686451b4615e41458ad11b3a02cc16083c92369191643983e908f254bca5b88412a62125499886450da915562d682bd0586198c1458a591b464fac2aa527983f200bc1298091118e16b44078807101621cc76a829d189e010c7e9821724f218dc2eb92df1b02440c2f48da2a4f300bc2228d81050249e20fcc1f92b554816048880d110e202c76a847522ca42347d1c1c126152106439863f08f252dca98889083f307e46c64579805e55ea2aac6350bae4e4a0fccb6f04a600bc351829d0bfa0244aa981f91b0114e60558d1e8a0306bc74941f9805e094c048880d110e1184a0a81f900b61a8c1fa85011e16368c2f495290d3a15546ce45018516368a230c0ab19e50e261e882ba83f336345b785fd053a00bc1f481f908ea010c9028253252e45947ec87f70d723eac7d183011016205432d8201043e3b544418841014a140445e8539038215e20dcc475110e2214444880d1daa201c856908d0372460a0fcc1f90bfa0a7401782530d460244aa98c4b04a600bc048880d110e1a8c0558c4118b250542f48c530d3a1e54ac341f9ab1a2eb4ac682710bfa00bc638804304a645947ec88131016203c3fc8ed5100e3fbc486846101f209c414e91ed048e07e41c488eaab1b57445a0802f04e25632ae8c271240a313aac6c2532b1948160178475240a23d404855c182a645fa5d4c437085610e45d448d782d607aa055c0ab11ae067c811529986323efa46bc8d71b453c6688492991e321b5c3d4510ba37a059488548d791ae5584adcd0071b4956de18c9072aac31a8c6c654cb87b60afa46bc0ab2b82235ca65828b28065582a65c0ab257e02ac46b95c12996558694995b8a99710a4adc8283269a23f402d9329084606948a348d781564afc05594cb2b820fd446b828b25263a9e22c848c91af532cae0802f04a61a8435990032b6e3a9c3a588d69b0f04b46c354cb8d7202acab094032995558612986b92b8202acae8828b25265582ae8c6b929971a846cb412da99604b4a6855cf976610bc72955cd8a0e0feaae5d1351b45572695583f52b8f4c5c5d255c59cda10e45d955c3a182077405a55c1815644d43508da2ab7f067c47e4f93a1723e4c85955bd9d0e10b472855bb88763a1aadcd5b92b7610b45d255bb976a56e621d842f1ca956de2d88db8ab3b10ec6cf4f0d8bd2438c97d86971efe3c32055d59d015610a424885830b12094c320802f01220fa44058d9b189e42c46ce55b588fe1fd2ad9ced52206368a28bce9b17764a7c72d446588ca3c0428b55b18dbe1de2ad6c281011d464e8c984d7084d55fe02191831fa6044c10b957f03d5491e0219246815702acad5c2532853231c705c5b11b3d0a7e4028819053d02ae1298c4f015656746d2829d285256ac8018e0b079e368c2408b6f278b3f6440693c49c1719643bf86a11c1556aea14823108a212440448589024e1a846538b631b5950a6ad58f5b053a50a40be95ad10e22054ad7cfd916dd56b633e85fd005e0ff41fd85ad094a2dbc7ec916524f2044c6c080f1088a17a489f8632a85319f42fe829d0cb202345b78fd924f236042229428ab57400c64f95a996c6366a7adc23108a212440448125025a07a47ad90c0a2ef11148bb4e0b9c1617f43a68bb91fb22a1c93c84451cb149e60179278ab4f13b4977559d81563634ac3c6b91b4955761e7826ca4f311ec93c51659fb241b48c150c98b5a45927e8c4371b1902ae05595871b3e10dc214958f1b192ebe5d78d879cde10b472340ab9fa2561caae959d04a60f6c2c6958f088e00bc6c385b107fa21a44388ed5102a02540a881f503e2049c03f8191058209c484280ab1b062d8c64d4d87ab1e111c2c683db005e432403f82c104e202444058ed51dba361a864c3db005e07d48648151032202544058ed51dfe361aaaed58704a65574ac0c6b51b3d028eac0824905860afc10b8271014556969198fd8ab4721c440a95a184a63f62140c4810086202c4078ed5100e0294053828100d5567eacf81f4aaff55fc15d40a3808646a47e98151100607c476a80a29eb7) (ReplayFast.packedGroup 6 0x3c4a6c85890e06130c370829b0ba23bda5c5c24928fa33e214fc0a316c2090e1218b91053e05440be8bbc853f2e441218249053e51445c58bbca8a30924a3e8bbda2fe092414e85ad1dee00bc5ab95ad19f90a7e5c8908b048609245de829f171708a45c54bbd9722422c121824928fa0a7e67a802f16ae2ef42d683fd10d221ac76a829f220611ec23f8cfd19de33dc940c64d240313e49964bbd849200bc1f48ef70cee33f431e84812b9a0a7a5c8c461172205f467d4b9188c22ef405d8cfb079e51441148eb5200251c2121c24302fa3102121c24308c2315c124822918822e2e1e7947929460afc14d82ed07420e6c03081eb03e20df41bb80e30b061d843b980e501b6137c80883890b7a4e8a1c4d2712501090e1248b8a8147028c5c882430712480470354a58d5a3832900cb611cde55ec900818b1d0d48067d691c9aaf63a1a7d6c02f1f5a512a1c4c24908c200bc1c48e012af638248e4815122fe023c2d6880d0cf6221c98585751c1a1dac70151c9aaf6380c017824909e63f8c8d8839d239216b41fe886d11124c2c2b085752bce14c28e4d0130cf50e269ec817107123632845c24929493f5623495dd0a650e26124802f295a0e248bf808f0b5a203433d88870eda504c7ea930a871300bc12494ad08ea08c401a815b211621a44368ed511124c2c2ba81bd015209c41c48e8ca11702ec1fe83fb0b5a1294938867b029a310e1ad80f48a07112421042439722028c12185031ad1141ea9493fa8a07364c6978475049205f409383cf03d607d40c885612616221476a80a904e20afa121c2490462090c70084751a1600d40178127057a02041388041014e2064406886b011e0fec0a884a52115090e1188249048651f46784243846209240178c4328fa090c8bf808f0b5a2034765867b110e1db4aed424384620924621947d08ea00bc1f48151295a33d49008507110e4c2c285856f0a060fec43487f504864724a6b876d1a69141e0a8824907d221ac1fe83fb0b5a141c93888550486472279cc1911e7152b67658fad9a8a16b42b083fd1f5a4c2a900c8191daa21ac44283fb0a164c2a621c231177b0924230947d1a612e465c88c55295a31825c8c0a318aa00d412482311722310c0938081212e0b0a5c8c24904622e2ea3e8c40814700bc0518b8b172238045c78c6508ea464cabe4b919716028c5c88d9304925764af08475005e45fc04785ad1016203c4068ed5100e221ca09944b24022ef2af0d19316e92e4662a8b8b814657847008249005e311c23a8b912bca45fc04785ad1016203c406867b1daa201c443920128264c2c5c585752bcf1dac70655e596ce464e23a802f0372560c9904b919c0211848c98b90abc715d498555e1a95a3634124802f2bb2574caf0917f011e16b44068ecb0cf6221c3b69413261615d45e055e1849205440ad94a516e1577625b914eaba7092423a802f0372494c99d930b07fa560c2d6808f1d962034ae955d988c22ddc8c9c47508c200bc0dc930b2326560e0de81c7248d52b6124846118ae560c8bf94ad0b5a3b2aac1c24902b63144abfcecb0eee52f42e191b728a535fe3ac86e28147028c6bf8ceaa67721a44388ed5101248026bfc0a31c02311c6b58b6708ea030c01780431afe0ff486b886910e23b544048fef014a4cec97e4d7f88ea00bc6bf81512afb023c406829e9aff09242d692712afa010c23a802f1ace0a7c406886b011e0fec2858d7f1e7155f62d6923b849248ec77b8e0d0d5a35b26b5c4611ad5028e0518d9e9b6f460c23a930b014a044c2b0957c96c311846db40a3814657645b0957f16bb00bc1fe886d111221c440488691daa09248bf815119e200bc23a930b0ac235149008b5d07a21db43f882c30c5a19ea900d2fd24023fbaabfc249079e0afc138802f02fa0ff4438880910d23b54abf886d11122db4693c475261602a42b0958296c300bc1fe8871101221a476a824908c257745b08d272bbf010c97e84752402029aaeec02f07fa21c440488691daa0924230817d079e55fc5bb55d9805e0ff443688892bba31041248c4d2bb23144921943b18a557660be94a59d9652f43bb85c308d65292051c2490b5a578405195df0cf63b2c3a4876d005e023c40688872bb233c4aedccff2bb633d2aecc17d079e5762aefc461005e464e6ca8475011e2034aef40a3abc216b412495d70cf649c4765876d02a2028c6788cff16ae33d423a856f1e72010c6bfd30b032248c2051c151079e531c16182bf042e09c40518b7b16da2dc42b784752616221476a91c8814709c40178043014601b42b08803100e3b544448fef1dba4c2c240847f1afe365c6c885e90512464c32255e18b5a092423095e12bba3b2ca5655e18b5a0924aee927102a231041e780bb270e0b0ca288eb4abbf0a7c5bb55dd88c2315aaecc02f011e203444395d916f62db45b895db8ade4c2aaecc02f011e203444388111e02203c403880b1daa46a48c195d9042e044c0c882bb03de09c42b08fef2616117c28a8d8ea95b00bc047880d110e204478085ad0492315c33d87490eda31346288c5b0ade52b2aecc043121a01b413882170575575e2308da0abab200c84055cd90d6573442a55d3853e2dc2ad5c1971dfd468601a808523420222ac6c31902654fee96f93191dfe3b741028eb111a24feaa42c3990d35)) (q (ReplayFast.packedGroup 6 0x1dac5c98b538d5a43223f9c15f16cd0326230802f07d20a7408c804308ea00bc1f4815102be03242d683fd21ae21a40628ed50fe609047f740c9a476575a006c1b9224a028caeb8b4f15fa2dc40068afd224a574c67a400d95fa44941e78bb1049200bc1f4804322b6054469383fb019a03248c1800d1c312d3e8928b4f18e636dc1248b52969f2d3c8928c41049e318a620c249188245fc2d6867b1dee1dac12794a518cd31060af8c4696a70aec5a94b4fa24a2d3c6288b53a89616b48bf815318812d3e892824918ea0aee1e787772896061494685c329b24f4c16b82bb16930b9c70a41b99cde575c051909719aa2d4c0dc8b4908ea323cabd8d0d267906e623a8249005e2d3c99d83fd0b5a19ec3b590c9191206e4af14c89849e32225a9cafd1f5a2d265a4957b16a53eb61248afd08ea00bc99d83fd0b5a3194acd930b191e55ec2b78c94991f11d4647919326792bf6a258afd1f594cf6017957ca393192c43e515b88ea46a4856821710160aec76a9442a12f06dc84b915b19aa00bc65a8b5119b2059499e90aca2b7425c66a83cf036e00bc23a8b5119b24cf4acd808f261605442858d2707f5425e84b9133849e32d2868c67b29ae2bf429850c9849e38325a7c24f169d425e0c28fad193939be0518c3a9b7311bc990846f005e221c442888910d6201c89983fd07f654c437984a726e536de1278e0083f7093c70440c7a2ca010c06392fc823345fc7ca808f101e201c40586f3008646a48c180c78232031a006c8050482003208cc11903f5349e021886910e221b476a8809111236da450c0cd07f5028e01780a32bae313c69388a1219236e4230946f0fee00bc048880f10da0ff4379880b10e63b5472a92df1dba08145c588cc9bff01542238f909b7336e46418e6f239234ba6dcc7f7094a519a450c0a3005e43246938c4f2bae028c0618db9005e02444058bb51daa010c45083ef212e440c8c58e989b73030c6dc901d005e02443fb880b1daa2ed40218e8f1bfe11fc33a80a508d606448624dff894a40742478e8f08fe4f140f38dfea183010c84bcd2f23223a3a6dcce6f16c22ed2693cd27291a349caeb8c4f014600bc6dc90c9005e425c86090d122b63804a718095101608c4723887325be175c31a8ed51dba09c416093eb23c249dc739515b805e0244406888717223944a098d1ea1a3430484b823104be319433d802f0122202c76a887321a2391c76e92df04e2175c15d93eb0c6943465c890d11a3d430611880352741425e1188035024e020402093a1005e02444058ed5212e43041388edd014e11d472350d1805e024440688872616429e2ba8e5aa0f319ec33b8ef705860af432793eb20f1385e2ba8e949a4f575c62780a31a4e385ca3c802f0122202c5d28ed510e63b7496f82710bae4244851c64d0d3142468f08bb89e7315ecad34ed99f3e4fac0fa4e179a4e313c05180c328f2228601791650fee3f644058ed510e6203c4038d8105c700bc97e8301008611ec96593651dfe3b7407d8203071a209c171919111413856172829a9a4f575c62780a3018636e46938e17175a385470bc02f012220344438b611762504c5ad4d27abae313c0518d271c2a2eb2413c30100863fbc0528201104d385601791650fee3f64405880f100e21b41fe85ad25fa0c0410b887308c238541fa84552b12391a70ac6f31fb2202c76a829d220639cc32690a304e207ec76c4e0f8df21df2693cdb9189e028c0618b61005e024423a8fab0ac22034443880b1daa383c1ed816728ca349cacf8271214d383e5dd856f176137fe0179165278a044c9f74db9814600bc8648c832bad36a601a867b27d618d410890d09ad708c46b4c25f28f9343e12f867b0ee6456a67cc17d079e07d2675c74f2015320e8d88fe3073a512c19390130ca219d2632c25f26953186235853298ab11cc6414bbd8b5a42425c8c02f0122203c43683fd101a221c40588731daa1fdc283930a9717191caca4b619fb200bc902933c904f03e41c688268147093c0518d64848711fc92340a38146090ca468d9e95fb05449e8424384860924017829d15fa2d845c58b9122fe023c2d68ef716ea00bc1408db897230fd40a8815b049236a45c7c777289652f4a6b864f231a17425c5cafd18a92d865b08afda7b2313c5b78243049200bc57e917f011e16b44058ef72b652bf6124957f02b6366a121c0a30492090c57e8b8b1a1e08c422882bd05860e548d04b8b84924f8c6b44b5f8176059c0764afd84862e2c67580a31c0e085c124802f1ad64074a3c8c6116be2d9c99d83fd0b5a49c401791a915fa054479c4b8b84862e2c1218cea9717028c1248461005e0fa45c48b8f18ca385c80e82bd200638541388e0f08fe13947f7933b10320ff442a85ad0c7a19da5c4c24905860f6c1e182bd04e2531c0178d6b28f24074623829f0b5a0ff44348ed516be3fbc5c44b5f88f611fc6ff429f9dee19eca50829a8487028c121829f1716089c5af817d0492049c1e781eb03ea2d8415f83a1053612343268ef7251a111c7b28ecd0d2d2e2e124947d16bf33e414fc035049208c49fa82c3077a0f2484742438146090c14f817d19f10a7e0518243053e31541218249005e2e2c10b8b9116be4bf4402880310d63b541fe85ad1dee440c6a44b9187ea0f3c15f82071e7a08ec18a82cb03ea) (q (ReplayFast.packedGroup 6 0x328266ac29f045a0924096808b07ea3354229807d171233242cb4cd58eee08c4664859721a10a7e1168cf31ffa0a1c141812d01160fd402794031ada36dc14f9133020e00d422982310102522ca85429f88e60a7ca2b8d9a853f054c8bf85ad053d08b68ed822c971f097c5c7422d845a33cc045802f28063634048880d110e505474786a91d2508b60278ff904592a16a4591c4845b500c0458cf3025a1124433804f1b1a08b4542876b015e00bc3fb80911f5612949708561027e14b25c7c18b171d2d76276857d16b93336338875f0ee247fa664c25f2ba1318ea938c8c96c33e9c95d48419082321a542c7751f5508b6a808faa834b1aa435f8dbe825b04b4542822d009e02bc0d28c62950b04b40448ffd009e2d8251ac14f029205ac193412d825a022ca018a3500fa08fc6cf8a830bfe18145408f45150928d6096808b07ea500ca628cf31b3e363451a8c8f0d52329a647c153279d322637085f498e718446cf4baf8116575a5c4c7772ae52d763b59574825b013c1188089025a069c95e812d0462022402795c2825b022c2308ffd05063684118804f010a00540448ee7280602bc0808b8902664ca4adb408b885212347e88d9f011610a40278ee7046202240968b5d04be0b0c1e48bae96bb10a411880891dce022c1fa8b5d11fa4ca408081330632561436d81af09b51dd62b58e168ec71d8c3ba4c71829e05241a9835d0585319e2b88ea4972715cc73b412d885208c40448ee7011602345c9812d11fa09b4080813306220b0a631c04f2139311e3bd8c418db2195a0fdc25303f504b6214823101123b9c045812d0852022c141804f04620224773940320e60c645d7c133020202ba5c9c429009e08c4042801501123b9c0458b5d11fa4ca45c4c10102660c4418c82c30c7619bc236849f0aa6136a096c04f02592d766c6842b1b0104b605a82c102020c44099408b88522d645ae8b590852013c096808b2b8610a40278b59025a022c5b0c1a7257904b6214812c96bb17f421b8d86825b04b45d74b59885212325a9cb5702b62dc25a7c819103621ac4038afda18e0ff246dc70709861b842e848518086496a3fdc3af06991fce907814c8aab0dbc0794517895a3a221bbcf390af6202c43488da85c70b8c0ac81651a750b8e688815b1c2100360068d9e8577093c703424180aa111c21041b987fa16b433d40a3830a0f3c12f877706fe512c9e9947c801b0034a4680a2818f0bbc17381328147028c62780c70372090466a8c8d2af632820dcc0c7189e0034aeb80a303720aec6c6802f0122203c43683fd0b5a203444387f7094a4c2c2b094b90ed600bc048880d110e4c2c5c8806319e615d428b8b8b1d410aee15d8db704923b2c2d6917f02a633c214fc249053d0aee57e82bb0b5a45fc0a994c08577092457e829f9dee19ec6b6876b16a506e6aeb800d018e313c051802f03720244405829f1716335c326929f22aa332214fc02f0122203c43683fd0b5a203444387f7094a4c2c2b0829ba9721dac646857519c506e68998afd1939031e627800d2bae028c06381b9048344946cd41b99ad644cc12040c7abae0034627829b037236340178091101e21b41fe85ad101a221c3fb84a517224c2c2b094b90ed6031c2248d80837335ac118802f049206e42d683fd10e220548388d648537028c64f4241993a2e445c5927a8373531c33d82bd05861dac1e1829e823311bc94e40c7846251d404540c58e72083c178400d989e031400680c7224a2ec2063d12508c200bc14e80432252031c12481190372057c2d683fd10e2202497e82171ace51f467a40c7805e0fa404887f7101e031c98341b9808644a489295d70146118414e811902be380c0a882491dee19ec695824928fa531c1e7822910a20afc1bb832305350036627800d01460b8c0518b4b04920314627800d014600bc0dc85ad07fa45fc438880925fa085c120947d0af2321a120c2411a1a53740ad8cb6848300bc438880925fa085c1248b8928f24cec0b2847b199906e612495d7014644cc77b802f07d20a740dc8ca1190e329c1409250837351f480e821719464bf46508ca7237a200a062cc4f08c200bc1f4829d0aaa031404887f7101e21b41fe80c716dd03162aa8c4f2bae00340518249018a09042d6917f02a606e415d8b568373057c0dc8b588483512c5b340c588c200bc1f4829d0086046489487f30b5a0ff443488711daa20248c180c50ff609047f7847f1b3a407467947f3a896400ca604555989e003405187f305c72d440178091101e21b41fe85ad100e202c4398ed50fee459497e82e3042e15548bb8cca8aab3b542aa47f381462d2c01780a32bae1fcc2d683fd10d23b541248c4f22661ddc94685548fe7512c89941b9971216243178490801b06e45d687f3037200bc0068091101e21b41fe87f7014611841f4829d018e33523f9cc7103730034230829d189e2dbc0178091101e21b41fe87f707d2031c5b040c98ed6162ca5c40c78de602444078807018e202a006c00d1b6e003405195d703722d3c12480c90576512c2d695c116b903268928d8e801b06e405195d7169e003406487f316cf093c5b34b59aaa6057c5ac47f388c20a740218119225252fa064d125019252c48928461053a04640af8d66823300bc1f4811881930924aeb80c90fe645fc2d6867b1dee) (ReplayFast.packedGroup 6 0x75c6b042478d4638ba0fcc40f00fa47ca0ebc647009211e4013824f25f2204c405880f0ff221cc403929d26ca01ac2ee811511d609f418f824683730a6c2ed81b90072075a0dcc5db0c8e00ac217829b08f20fac44781f904be06e42ab8bfb24ea21ac1fe85ad18ca1ab46d741b98056062c3bb81b910d221b43fa888909c63f5c99041f9885e01f424a889116c207e46d544958c8e1aa4015842f018611e41f5807d09fe4aac0fc927510d621549b683fd092a1bcc2599567112636c445b94150b6e22142cd9554911f191c23c83eb17ee2a944478d8e954b0a6c2ed8bf7005610bc0c58aa504be1ddc0838875295e06e443888150122422c6c94aa5885e0fd403e8aa503f23652552caa51841223e9e892508bb70a6c2ed8f250072475c4478647085e11e41f58db7245a221c442888910d62154439880709cd36de3518daa911f176c14d803923ae0fd49f745db8bb6223c4488b6120b6093c6b348918c8e11e42ab8bfa911f191c23c83eb1c022fdc6db92f91016203c43987f5100e21b42738d8e8aaf10bc2ab922c8bb713fc2ed8bf919aa416a2edc4ff0c8e00ac21780490536030c23c83eb1c022fdc0ac8f95256645fc405880f0de621cc3fa880726ca52dc24a806b0bb64cc408a888f2abe224282dc02b085e024440692749ff705dc8f484f3002205240a6839d21cd0a6e6798d8d0536399a5bac6a916e90a6e6c692bf00fa0a6cab08ffb20b62da48878b76a0b7416c64c910f1949416e219804908f2496c4038889245a35d48878daa9ff701f482d8b4b20b63634215956105364afc03e8b7716e209848f3809b1ff62dca82dcd8d2ac20a6c95f905b085611e4650922d0c8e155e44388850aae222282dc04908560fd420781171046496c86b8803100e16b4439888928aa50542eb807d1b56369c13081b120de539c75a455790d6201ca98429b9b1a01f414d843316dd0a6e81692bf1b1a416c351829b1932492c66f429ba57e363482d86a30092103c015829b110e22244358807194a0ff403682610b5a085c83c429b9b1a00ac95f905b0d46012423c867d090e50542b0829b100a21d403694b7042e133c652826101360af4161801505060a1c65184ed0362155c23686511e521e8a14dc561005621ac9b683fd094a16b414d8ca4a0b74afc82d940782ee3cd282dc11700fa416aa01c42b08622e725e0c5750ae22f029f7caa51b294f8e0d780b4a7a3202c40788730fea201c43684e6a3eb139c8fa53c589f206bc2ac53738eee041a5e2c6a30d522f1299ec7490a314cee3518bb6a3ff01f491d91ff17314c4e024842b110e2214444886b10e6201c1fe945500da16b42eb82170c694c1e2d694b8a57f363403e8b6f17f210cc6799229193d4af63b5867aa5571a8c614529d8092501a93dce7d0afa14b43f684b50f221b8a91dd22d1761483e03e8b3aa3ff0fb403e91ff090e50542b08bb3177613b43b591490a5a193c25d84b5229d47fe2148d4f177617143b58405238b48d433a51c3863a053a8c9c5c50809459612f85c51d95456e03e8baca28b10cc91450c9885e48a284bd2f920da496a7eac7770316097c76594bd29ae16f42e18fd4a0e313e40d78148a0b7103c0988455262627ca552caa51ae64ea4816842f08c22fe2816c07d16dd3fce05d95048ff71d343fd4fd184ba05d404e4aa5954a33ca7d6c303043d3a060b18e658ea21462552ce651d0201f40988d7317f2327c03e8b6f022e3e9c6cd84c523ce055c2568d9d154a05d47f94fa7a5a62092773c75125ad3a968de88a528693a0603e84291d0212349554e818852123470f4e6580fa399474084611a2d3a0668b842f16b5399603e8e6508c22e649148cbc9ccb01f46b9842f16dd381e0b78f3480fb51147328e0700fa502c6b94e778b9e07fc8a284269cdf168432b86d70b99399603e8e071cca35ca703cd8d1c0e399e3548d9e9ccb00dc22693b49c9b1a7c6cf4e1784a62fca70ac25b1ac138461278d609c0f01f402794471ae5361e12f948e950b00b464c41d784ba541a03ec07d03ae3ff49c58283050e0acc54241d783ae01f42148d872059075e70381d700f9381e03e8c9f009e3fe46ce8cf323ce4e246cd41d78066013c9c5900f1ffa3f8415981d7010136a621584371ccd361e9c582b31ff935166a28e81085a39326a2c42b086e399269dcc19085a309a693c3f308d219e4a48867680fb01f45fc4c33a5aa2fe25d7c47308e230ca420c6790cf6193c2e8407da57e01f47f081ab1ffa0a1c8e1408b8202456203ecbaf07ea349c03e948d28063ff42478287011633548ed8d450b25022e693808b1a7621026a2c3d1199231943b68f452132432a69dc02f0af20254407886d2a1a327a693d4031b4601f4842948d1b3e34463538da499af1ab474f48d7833e235a66ac24f1ac9323e18d82f0853f1c7418d82d90dae1c14865407d809e418403e422d8d5a3692096c787153501f603e8bae820f00bc43581b880fb013c7fc822d049233cc7fe8287025a022c01783f528060a7c03e810708a6219c118905b19920b0c0958597147236a42d683fd10da22246c69501090d28e60c58d4480fb33cc0458cd52a3633542c8829f19e63ff4143812d01160fd4a01950119ae114c6cf807d199228e43d38c8f1536329c65487871945335e2248867090e221c40692d91f86))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8e37b8b22950b00bc54240b980a202e28f4c00f23d14dbe181936ea12b11ec84a500589da401290cc43b243149d65b09274a3bf11ac8ef50db849a436a57ec80710da2bf2acac73d08d94f8657f93e10165563621695d6ab1312ac4664f3b8972426a77dc4f3007a12f47f18f3b03be3bea94dc4ed25354fee76a887327f548c623a804324624c82abfc53d1c0955f6026879501ef1a6c34b82710bae03da004c47f1daa1fd40049190aae72b449508fbeaacf1604702552f87d654baaafc80b101e21cc43692df0bfe0ff25c8c42b17212d9e2de8b66aaab00ec7eb55538ed6535c8b455518882240a94bd0a900ae0a2ca739296a40b009c9025267a1522b44933554d9f9a003c7eb522b88de10cc91555319efe0a42a93c6971efe4172a8dc03b283d544e78e90f6aa2310bc8aa550d80a60144044958d20e5542e37086d9098d541e787942d216d541601e935aa9db112c7e24071887601c205fc2532b25017602e80bf084204343c154e3883e4bec7a352eb895a058497590b8a9bb0abc5164f0594b2198c5294e4387ee293a71fc1611e0a42e26e8cdd11c76390c3608dcc9ba338fc6e586b31ba138fe35d86b71c7d5316977880aa9830e8c3d153038022005c0424aeb95d64c0aa5fc4ad193d52ce12c8daaa9632f6c14954af9c1636820f9c395074207caa3fcc1304a638ba593d47f0f6a1ef43d78b26a95b371c6ec84ad1955529615b830f2a79498e1c39262a94700d49cb51d582ae4752a50c56125d946fe8df8818a91f10a4230548b89e605cc297547d8d2208442ee5475a976056c8e588af000251c640a924e954b13f45525217a8ba110c02a921721bd3dbe0a98f6f1f85310e6219452a8cb05dc130945ea2d31dac8b454578b5a4ce2964c1632591514612c82732a99511624c8420a88710a49a85411a46a4522a05c05508463af40425403889a4e929f7c00f00be3c4420453d1889a4d8a140c80b1daa433c14053a382ea417a795c1871e554cee02c94ff01651fb61e887eca66306bc2ad531389ea13dc2358795251a19dc34b876523f54c26131876d2519437ea2e90df283521f62bd84ed0eee062c298459d8b3a1984396887ca5f3009c04a45a7841a169c2fb52e98126204c40888d91e02118e231866a9887062c05d8c4323614b8603e800c966b0c4c37d87e70e452ca63e2951296470be406782c896432c8c5948b210f7a2cd2594c7bb0fa62ca2591c7cf0f9a1ed459152bf8202040c0574e75a57e3a342b18e74a57f15942b48e6a9cdb3a54736856f1d094aae32785aaa4f3544440c524ba3a251727ccc42d1de933962768f9897d30fb49444bdb81620e8405748e997b623a45f44bdb97b630bc0a98ce497b7055c0ad8bdaa48b10cc2379252a477010ca0852118dfa1c8a907ca33054e28ba8ffc24b275547ce1cc83930e8d464e02d8422a2b7000c775510b88ea3fba873c7772aa143362eb90cca14709fc053508b84962e2a837c18126e1416e3269288a08b01f4a8e4fd78b8a11042044fd58eda09927cac7a90fd13d5e03c807500453ade017917f012205449704e7f80564c4a73dc5c50ce93996021937e9b6f15c40189457095a117c9614d958eda19d26c9c46f25d1353e019944c9843045c4f54bf78866496a531ca6314d60cd453d4bc7849e2e2a5e2d21110152f0e220919297830a2c8514b8f89f241125c6c263012d2e1e077830b01e92dee127910a96eb016c1f7932908463edc2f693a296cf170c8a74b5d85ce0bac1f0429b88720a6a5a9c43d1d0d2cfea768b98967b3adc213488f89ae13542f285ed111d2ce621c846095f3202c96c4aa581760c94a824a3982ba3992475c75d1121224e02d8ff891231fc43f6871d0f320bc2447cf290afa2be4371879124f117762d285f48bb7136c08688fc8aaf1c2437144b39cf6159c73f429b887a38b2123c157182907e6405957683af33cc0dcc1f9053606e40eb86a30072475c123431f80fa2dc20fcc1b9053601f40fc831f0852456c6a7807d0d4612cc2e28bb6896700f4204431f83f206e414d807d03ae2dd401e847900fa0c7c25986a316ee1714206923b094a221c40688a70aae092433d874916ce2d4c6328bc10a322dc22abd3ab16e112ce23c831f007a0fac03e8b3d0ae21a8c59f85c5081a129425c84c10c8e457433a8749248a138c8a4431f80fa42ac2e2933a83f306e403e8b69037207e48ad807d063e2d845b841f983720a6c03e81d703f22da4a018b3b096611845bb86a9171e52ca259c47909661aa45ce44b39f5615d42b586a9178a2f1c5ae8bc283f3075c0dc807d1eae01f414d81b903ae07e4259920f16ce062c84544b380fa0a6c0dc81d703f211e418f84b30aae3f545c345579f5615842ba856b147238345ae8b8c896711e403e81590126203444384870d5a15848ff87f722fe12942d694b90ed62dea18fc1b9241d09f62e1930883f307e4123c07d16ed07e603e8f5700fa2ce42308b6883af456c0dcc1d70536381c0eb829b0072475c0dc8247037235c20ebc29b08f23634219827d17f2494c35481d703f23a1a0ebcd8d17f210cc14d827d007a0a7425985c5081a12e40eb831e8967363424ac6a31b410c7e6878d6484fb36340dc827d0d5238b213ec29b03723634123843308f2304c929827d1faa35d213ecd8d0372304c0dc8433053a) (ReplayFast.packedGroup 6 0xc2c9dd81e903ba04d407180971435143656a850d0eae2c2a286c50f0a1a2c120eec0df06c64eec9c18127077e07740f481b7094651048b88365069e0d9c18582d70dae175250dca1b0a83296452b8a230a8229422eaca1b0baa4a9c3d24a1b94462c1a2eaca2314b2295c52d8a1b14a21eb42ea53bb853a128c06f8365069e0c2c09983e501b60e5c0a34b07a9662fea0decd2b14a228040de8a1a8947510406f830b07a604dc03f807709462c1a75fca2317f52c1e1b283671446366a3abc50b160d179e52c8a4914ae1b9c3ab44a381be0c2c1e9813307821f7c251950101be0b3c06d80e3069e0d9caa7820d2c264e743a390111d7d128e06f82cf01b6038c1a783670c6a553c2f3820d2c264e7425193bb1d7d584e2338022a88313cc06f8367288207a407283650a6558469ec8bf8aad755ac7a8550195e2367aa35c3f32a9e423c0fe8022a883037c1b28367260a14d2952c1ff2881039618580e5026545c606f836306ce19ea579c05915e5288e511946a95e70bac39c80b08a7b39b429e8af31419035e0b092b722e2035a579ca231d092a3648e82a512311756395853f0722175206fcaf301be0c2c54682eb07ba07740f1961292932524011468b8d164a92484c7b712114fa631593c88c2b283c509861513fd184e5268a570c26294a546c30b151a078c9f453d589e614b2546caf32a9e0e5cb0949098e1e24249ea4a2baa0234aa511c1512c222a322a0c7c31d1914f62a0853d145614ec511453d8a7a14fc5495617815e0a42107c395041e553a736ce751cd952d60ee961695c7017ca5a40df95e60c2c16880db01be50040ee8ae32c2d584ea0082d0a7db0c2c9f640bf890218fc05f4e159c5e38545f94a91a7b61d4a512ceb50c7523fe47f91a08a832a6c5488541144938de71b8df71c1138de3a7874d1c6d2b8e03e8136959b2e8cb098e1d0866388a565cacd0c3618145654acd959a18245715617872e1fca251c4a30e8e1b8ab0ac3992a9d55661ca82112a9d51c60f48136966f16b43068b36950755640c7460f8bfe183c54147f38fe6051a75fc20d2c292cde4b0861113ad2bce185839328e20b4a578caf11d7e2bcc59b561584265102b09cba317395846287850d1511583e12d875125d1583602c80aea947016414180b4a8e31b5c193546b951a28342848a0a951b2854546850b15312b66181889895af1a1c4664ad595ae2b642848ad4a883038ca20522182c248827dcd2ef1005197609394a28a2313942b184ad222a21a443794271e021974288448b8a4e122a349c46b0abe3ee434983a30b021e8a7facb8f1fea02ca457d471115d22ce0cb84e508ea15c440c88b328d602a28e5c1572395582e2c090368487065c12156099dae46428b0c02f22c24642301c60322fd48ae23d93192afa133c23590ec86ef13b41bb467f8cfe4d92416c46f005610bc02481192456221c442888910d621cc40383fb256a01b425380fb060220b426856079efe4a2a776c6091dd9458e01591631fb158163268ad105162f0497a80b30d363b3433a40f7809a11ec07b56038e3e3c3c37c8674a06b49440ad9034ac0319340bb84f304c2027c8f58678abff11d4434886d1daa21cc44495fd9dfe4c6429e8486abf714241fc55f98dd21834388438f8d161ed41c7871112121e32afbc73d0f4157d6276876b269214c4252815128c146f61f491bcabe712b497651bb805e05948dd4299840e0a62af8c43f174957be21d8460abdb10ac23055eb88961232af4c76b1cf5488e2b892232459579e47e80af00ae137a8c3c313230d5796294836d0efd476637691e323b223c26bfcd7f22ba1d942e1867a9aff19dc33c85c30b7a35fa68dc3ef07da116267dccfb1a3523562d181fe88c7229c46a8462aa2b0fd4a8a8cfb1a8d578e2b9856d1d0957863f38592abbb1b8436c84c295cb18242ff8ae495e718245794adb95b61c42578c61b0c0a183457855dba5fe1c4267dccfb0b6233b2aecc6271f1524463428910aba719f4760441d9f6e008c20e810f09bd24463c486cb11c22442ae8c063026d185e30b8d9e95bf061c56f55c3864e02ec27e91aca35f00ac8d751a787da47e48d340738ae201cca094507a8c245fc40685072b85573677f922f0231570e44381189d6713e487f865b1d65209e413806aa113009c84492deab8319348a455b7807a0fb4226945b080e1c1c8fc84b9234d56ce34d8697042217daaafc03d1fad503e7f191b102e60174a1453ffa46a4ce282bc04924552fa68148be8a0ab11ac8aa4507901621cc76a955f0a0d3c462569056965f0a3c05a4b17893a126c0a64adf84c6503a146c28d11292b7646788de95b74bfc36548658f920cc41da886527fd1a563978755165e0c821ddc30927d90ede34a8f1286970c2417843458c423c4216dc3bb05b60eda19cc3391c121d2c70143398e9a415219bc33706660d1c1a28ade866f0cdc56d834b162d0cde19c833715b92c561a3833916293e1e3768f8723c556b61da8f7923c52fc6196834106762c5a0fdc1fb17e1569e17382ef026d567ea0a922f232137c601b844300aa021a65bc21d1b3d2cfe0ad8153196d0a6e14d8b3e837306dc0dc4d2787da349a5d4c6bd1be12e8e5d48ba2aa2f0764a8b5501836e5402648c5711921488621e9220a29b0fac8a6529b8afe4a6a8eec0bb23b9)) (q (ReplayFast.packedGroup 6 0x4d72758c201054a3eb2347c2050d1e3ac2947c397036948be3269602a1fb11d4052922f282522a625683e90a26229445487f510da18f487e90b2a4ff229c42a927f0a29484e015804900da1824a2a51ff8ac61394997505590d2415476951ed8462424c02845358c7e11d4129827f11da000c000853523d946be2529420a34f13944714afda206206c013804308762bf28c6c249171545c640691fea2b705cc897c4f31fc647740da50dfa49e380a85fc54704e21e1434d508f806e502a827c6c30d6a370c96a8e08a06748d488c502b88ba4dda7f9c8851daa4dfa7f5c56103d93f360218475005610e4a0c4f5da25e067c0b390be9ea31f743d14f4b861e081c11a4ed786d20f82769c42b10d221b497788890ac2046275fc1792491390e235918d236d34762be95f48b3b1bbc2ce4c15805e305268ac043235d017e02f85f10845233635888cd28a930568aa92f0980b16b488c4be380864bf440b8ef2974708c4a869446972b12ec8154b23a8b6167c86f4b0b891e123414592932c092c16024942b00d927fe22584089003092c8ad93748e6327fc1578a068c87242c39888010c861e22579c7d525152bb618987e724212b561cc905c82970f849e5839302952b361d0950294df1bf4a244829964620a49474a6986e63daa168c07506c60bbc16890012019043e37f830d05ad04260878108909f22dc4274a538dfa3d2a526c2312741228e252945684573c7ca848f3480a308ac0298051114508ae041808504563b4a511c11713e9285629284c291ff10bc9b248f58c8e11e444148e79dae48ea3f9c795209d1d5e22893a48c73016ca4f45cd8afe06a47f545a391ea3f622a8c29301650246013809120da558a2a0c26906f114f621f8f208a6b3b447d8450d900a20349ba43c19e6a3c7c0c0826686cf29a41958a6e82673f34007844121c6195420384090932426a097c5c9234d038e02190d681bf15bc2b98d1480ef154482e407580ea0c2c03b813680f72a5c54c87ad153501de03d80df06c60d941858077012e038c7ae407781be0f4c1e7944100ea04cc097836306ca0d9c9be80770a8101d603d830b00ea049c7ae422780a6021206dc24d04a6301203ac0df00ea0f0403d870906c60d9c185820f211e036a107c3f308d222ea0dec451089a174206dc30b00f63d7406d80e30046168c982813301be01d4986820f07a20d8c1b2834f06ce4a9410580b1296a288c2f381bc841f037c1b183650a1901e63a3901080ef288c2f34075861601ec7ae80db01c64c1403a812f0e12037c1b18365069e0d9c3ab83bd00f201dc31c954f211e08349ce84070cf2285203bc07901be0d3c185836706ca0d8c03d870900ea3d7407180db0eae01dc22782bd041e4e7411387f2841f0084107407981be0d3c1b2830b00f63d7406d836300ea038c3ab807900ee0af447383630e120d9c9ce82270cf21732113c3bd28d501e61de88ff1eb901d603d870901be0d8c1b3830b27a601e403f8075044e4c1406d84071082188c11883e50a6a174c33c88d5273914d61cb80df06ca0d9c09993050a6a585424886e115da157429e4841908204e2113c2eb044e0f9250dc451089a04e250ad585027128263d68a4291770fb43f9c6790ba5184e63093c083bb1eb452d413383d20c2c09980df01b6038c1b2834f061607722f3cbfb04963562107c395041e1ce2205c3990fba0f92123c40b17c6091c5ea412f80f64fa4097407ba60a01ea251cacd17462e5203dc30b01be0d3c1b2807b01c6036c0eed4011fe652d444a846715e501ee185813301be0d941b381e91446037c1e785e72882128c06f81dd00f651041b18365013a184c2028c148c2729347218a528bcf51048b880df242607a41b28367144636aa286c033012d128e1268d588817102c65f81531a31102e0ad81611915035e01680d683bb0c2c28681e9026e037c1b3836506c60774251850d03d2158403d9171074e044c20585e7150a184c334c15b02c2321a309ca15141e28240478669102240cc68e45e780f6037c1b2850d03d20d3c07180db276a52d4a0045d58cd238ba251ca591402143c52741dd83ba01ec06f8363069e0d9c1948ad50c26295c5298a590f82128c52b450d83ba01ec06f836306ca0d3c1b383290baa14343098a5714a6296452887c30947128c2f345d581be0d941b38a2315a9128e9ed92ac83bb01ec097c6ff01be0c2c9e4872307a60f0409981372a9e08ac8d0407ba88245c406f836306ca0d3c1b383290616077437f872327921eac1e983d10fce1f74312807b012e04bcab5850d14a629645248a5b14aa1bbc1c58685117504be04b8ebe80f70c2c071807b025d0776a2080df06c60d941b3830b094617540ee94710a8107762ea84a301be0d8c1b2834f06ce0c2c0ee850d03d204cc06d8a1b077a01f43f94a1b86161d5e1f28397280107762ea81dd288245c406f836306ce1d5c7828de68eaf128c2ea807b0eae51048b880df06c60d941b383cf143616642a04a1b8852575ca2d8d748eaf037c1b18365012e510461145d583ba128ca2080df06c60d943ab85d5143601ec04b8c2315ab51048b882531b55286ea2080df061604dc1e78d588eaf51048b880df06c60c2c0f494710b3201fc9c584511ea20af4aac95008bab037c1b2836714450776251944122e2037c1b1836506ce) (q (ReplayFast.packedGroup 6 0x596484c8f31203a0f82b1ec4690d2e58f49468bf31ded468e6d287c10c3625745f98962a187369435f83ed1ae12fce23483f320d61cd47bb439dac4e0fb41ce90c304c22fca861c3ed002a026c5f9498d87da35ea1cec39d07da35821cec3ed073a11a46d28d71234619e433a85c312660fb414e85fd1ae20fbc6b782491b4a263462489a516d208c4237801500361d3c6ba964d150a430c3e38fa8934b009c2198fd9101a42524c6c3ed07de35bc03e94e116d2596421993c70c5626344dc833f1349468e23483ed07de35bc23783f320d635d40b2856f2cae468c624807d16d2009cb2751a388d20fb41f78d6f08ce007c049880b1daa3b7477f86ad04e206446bd91a30d35595e1f68e109c431cd47c440df81be38842ba8d18ac9f10cc7d4564d9b4a005400f9651278e1c8c18c817301d947ce2348467062647cc1f054e180360ad4058500ba016273c3e089d0a0171f1c3e689e2936f26dc3e389b89eb315847d44ccd931e1efc4cc439d802a475c1ce496d92f21ed44ba439d873a0fb460949479eb21ef43e789e4873b369423383f107de25b44a38e4929c2333480982ed073a1374247855f0b2606dc80554e188d219d4b2687c10f5e53844f2564d88d219d44f387b513c65386315848c96bb1ef43e489e6928f25b46d284672c9a06dcb2b8ccd2c9e251c5ae87d30f7a1f3c4a589cf13ca3b34a704b5d8ce62d74b2e8ecd091d5976233801f029d2d766d283f307de3d6415a82b9241618d45ae85fa9eb326d43da89b0928f593c0db80151b4a0fb41f8801f278e1be47ac965b27d6130c7cf894701e6063ab2dc7bd1269595eb2b848cacb359644d987c1136159663e787c913c5595e23486750c56594ab2ac7cf139d594e6d2965192621f04499564d92da3694805964d08d219d4233801f091e1234315965102a20532b28d6510f821f244a581e7136159464a689e303ce1f3c4d9500b8492006c00a93f51b4a119c1f68749199a593480e964f20162da2a6fd4df0a29593e233801f02a247aa805c3ed1c52009c1f6809510223c048058e2aac9b0fb468b496d9b4a11a41f683f10cee19e47c487351c2225e43de87bb0f6a25b44b78b3512e9592e1258090a433012490c5649832e463ab21c24b2c85591e23d86cea5e311a497856458e0e249ab21d1231db558662339618aa533b544399528ac8317f41f983ed2c82257c308861b13aa4f3c4ee5161809a45825cbc027172d59061f983ed0c0a18242ff8961279e2572b1fc6050c122582b1ec4690d322774159963b8c36257a9e7c6fb0ba1187630e93ceac7308242fd5637925e1a1449a563590d23b548f05633802a026ab18c467003e251c1a491eb1365266e4c58335133558be29380e1098958b64ae861b13ad25a6196832b12d158ae00a809b06d20262b14c91f0656248297bc42b005e0fec3fb886905424bda283c42b005e141c959562788d2097c97856258492531aa6dc3ed07de128e25194daac4708745f156218042005400d801f2771587e1f983f10ec54ebe00a801b275d1c4e67181611d19047e07d8305023e1c4a281c0550a05587613f9300ac3713cc8ce5619803e05241ae814eac2b11dc0268197014a465c813554b81e2552c07656098872521a87dc4db240213725ecc04321f52f36272856526bd2cfe5e68b3f02b205740aa8bd8ab3308447b28696a42713940b088e2962710f49094b0dab32387a584cb13161a1ed458456059b9e09cc63655f59c1a09546f14b138f761f345895379843a4de2522ca2d054a2912ab5c2eb0bee3dfa3cfd1f9081116962fb85f90b4a1e7c34d455581e615549e350db88fe139486d5559ac123f0aa84c029095a10ec96155038882438a9e0c3152781343639a86f90faa1dea5f3c3a7055e483a5e6cd0d167e2f340b18be6a23b1cec3c04c0f97a2055c6044be185ca0b9c174911c97a726143e28982967f2f8459f8bd3181d2f866868be0a66313e499854b588021c1c28d94b38936130a7a5c397072a02ca56bc20515ad3aee15b8f4a909f0b144278ebaa93f1f2415783b4a8d717fc36554578a563d0a24ec49d093647aa7abc31501fe3d5c09a545186e20eeaa23c1e320194c9e3068f709ef30c1c1b183dc95bb045c99343b985fe0ee47bc95f88d971a1c9fc8add0d95510627685308ffb0c4c391411da52a1ff408e542b860e0d8c1ef53b1824201d2108c69704221a6a5e9c15702ba2f4a459c25d27151a0e2d385f707e6008a340c4e508ea15c445992e30d061a0405493b10a8d414632686969da312dc82846cf84b209cc2ddd4510c82000c00082451da24dfa2dcc5b90d9e16eaa10d56b17f1506601b8406a8174c1477e53b588ce4ed29edc25322c14f5e0ac8d64a783081c5664e43805e4d82309c7772782390c3095259a4b242da9e9c5ad18c94f2e2c587f0a777162c9eb53b5a60a19d29d0c42f2bad392e73e8e4aa73348d473d44ef89de13c484d8405097611ac73e85e50b5600642115383910e09240835377a7320292814ce7d096a40a48a4535d85d20b940da42c781a20b1a997c37915ee370a2aac55501dd310e01e84bd18854c162778b66a3f347e4ae052f18ec219e27c3c2fb1f0d4bbe38184c2a55b1d643b290108ec31d843b99010a54f11bc219922ca54b05d412e945e9fcf1cdc7f34fad85d60b9411e45538aa6) (ReplayFast.packedGroup 6 0x37e6d283ed01be1664b10488191021ae43508e26910338943568e408bab198c4b8414b802a007c2ea9653029629bc07a45d5802a007c076965302970c4c3fe822508d2119c1f68021002a006c00f814d0296406c1a890110df6461c123894d128a17544a447fd802a02623e1c467003e0f8c3e193ad2cad1f0e1128da508d20fcc1f6801b07de1f0c1f282eb072a0e641cb869b016a260c2fd898713021a146e786bb1c811f0e1f182251b4a0c4c18883070f8658ac3fe47c3802a0db404b96110f851ff6b0889770f8225d23e1c3f307da00541f8801f06da1d8c4a280ed048d036e48d83ed01b51d8670b891a85c3007c170876106da119c1aa814c8ec33c8cb2946c18a9e3d8a2eac3ed0ba90b861128da508d20fcc1f6801500360fbc3b086c1091a0b847c594a5057213340588699013638544b3897512e6181486142e19b4a08941f686c1091e1d8400a801b07de1ff471d8e1d1bf21a8471e93cf21521f0c63582e1264a11ec13882b50102026c5ce864104a2305c01388ec8ffb369411283ed0d82123c3b083f307de1acc3538e41279e1f0c17083e1050a0c4c2fb963f125d1f0e1f6801500360fbc0f480811d4d1d8611283ed1ba10b8623483f307de4f3c34c82e107c11b0636086b30d72388a360ce3b0d7e389230bc9631372185c4ec45b987da35e2251cb372c590eb61f6813881b7036c717439d81da1322112c2251a4d0b8617385f68593530c2514225844a11a416486750b861ff423482c90cea170c2348679044a0e7480882e106d2406a170cda52016119c00f83e31f3a0b760f0814885930b2417083ad0556246a164c22527d60e74112836b17e60b8410b86730d8219646d2846907e60fbc31a82dd0bf6482c1ca953d28560bcc188906b126e0b244ed87b513ad0b261f683f10dea16e446488810ffe23c416480c30ec21f0c265c703099524de4ca87b513311f0e4e087b513891d86067871512810b76170822506d60eb41ce846907e60fbc1cc87351d8650ac1ef831120d643dc1528015003e03cc1f6897b12723d7c4bf42258ec2248a110c22505ba08821d6c39d07591d861f6839d1b8e0abc17045b5a9c2278c3e889d0875b0fb46e342e192c20eb437c82e108d20fcc1f6801507e2007c774913f1f3e0c5c49b876120d625543e184c312ae256c079832b019e32c21d6c2e112c20eb469386c10cb2369423483f307de25644a38ec30cee18d431993f128a21f3c1f683f113ae27744cf89950fa6166c17a832b0dea273c2da88c90ffe4ff4061894b13821c0c29284ca9297030c06782c71282252c03f81e50261251e6d2963b128d2566b1d8da5128e258469383f11c410b864b0963b1a4e369423483f112b20b84b1e89470e6a23067c486768823104470d42e1ac7625644b08da505c259344a342e1ac7625844ac9451131619cc4d686f5075a1b0432c8da507e60fbc76183a3135e0a5c945859b0cfa16d446088cb0bbe0b741708a152c9a26c250ac53707da0fc43e689ab0a9626a444c89a70e0628524b0d63b1a4e36944b08c5d2cb125f64f287b313c52586b1d8da512fa25621d6d63b1b4a0eb44ac896112fb1f244b149619b4a58ec1d6895912c21be43de91a312c925864ac87cf12c11f0e23483f30e7641ac70743adac76349c6d283ad0f861d8462e897c8f870eb43b0963b1a4e0e746d283ed0036593c62e8983016a1f0c6e089e30fa21ee44e88aff13cd37066d294e10f8a1ecc57f89e48f8736944d989b10f5a1f0c4da8aff13550eb6b1d8d27073a36941f683ad2c9e31744be8f2713053176234862d0ce9260eb02827f04ea31721d6d63b073a36941f6898312460eb46a8498387da37044918da50f9e0a9c4c1964d862e3ba2b1dcd27073a11a423383f112320c3cb1d964d07be0e641c987471f1219d2b26d63b2c9a5976233801f1b89595e1a8814cac9f11a434c86230ce959362348678ac772464187839d2c761d841ef563d88d218b433b563b87324fac6d289310f6a24d2a9fc7c3135553863e287cb139d3c9e00d80b09a4f1b041f68e2c97e70b9c79347218a961362360c5fd08d2580c6d285fd0e420fcc1f786c12cb2251c3b08bf325e23e2c59b8d2713594bc64ee860d13a91b062fe839d07da369436086a71b9e4f3c39083f307de4bc4173830f0bee58ec4ee53cf88d20fcc1f7956aa5e30e74233801f07be4bc46e2c35106d20532390cda50bfa4f3c390963f0bae0e7423486c10c0a37144d88699061e54fa390c5fd0e425384189860912b14f3e2fe84692c0617fc693c3a71b4a4f3c69354e1862e1c82693c5fd2cb2349c4eb53cf8f9e3692693c6731a4d468e39a90109ebf033c64c4bd38f5a24c24becbd312f937161f683ef1b9e17646e2498587e60fb49e7439d873a3d7c1f783f30be611a44c286752346367c2ff96410c0a3e144eb51a388d20e747af89850cea0fcc1f785f313aa367cb20860d1f0a27724c2cda5073a3d7c69383ef07e617cc1f685d10ce61becb2c91a3057253844c29641218738f413f8c6a930b260c3e089849ebf0e747af90c31b3d468e2348679056a59627afc4692c051c862348f5f0e421bec33a50c388d2589c86185d70d321a5c30486050bfe275c4b082b317e64a32861d0c32c4e0e742348da507e60fb41f7963d1f1617dc59b82e705d608448d189d717e6)))) (q (q (ReplayFast.packedGroup 6 0xb1c39d835b160603d417a89c1132a034419e88972c3e32c2258cda501b60cbc0bf80df02a208941f68015003e26c44da87ad13661cec1ad8b03131603d43b089a682ff05fc833432f81b636941f983f11eaa3d8c19784b10b6a26c4a9f89b28963037c0a8822508ce0fb400a801f06b61c0c07a852f0efe0d7c04b944f048d0cbe06f81510617119c00f814d0d820522163c97d0f8a1ee44f340cd8bfa037c0a8822508ce007c06682c706b60532163c0df02a2036c6d28015003e0b1c07a87030616149419791a302fd0cbe4d587b7234626d2185c0df02a2005400f80f50e060fb41f884c2858f037c06d822507da0fc417a898b05f61bb4185877f06524a54478884d058e132c4d3430b9b4a036c06f815107da0c2c4da87b7135614944d380d12c3e58c4658430b8e6a0544233801f20221c0c185852e85eb36941f683f10f721f0c06f8151044a0fb400a832f0efe12c417a87630132091a3b1c0df02a2119c00f814d0c2f513c7b144b1844a0fb4661877f01be05442338015003e0534191835f012e091c5ea944f04a64a2c4bc432f81be05446d2846707da14bcb0f84b119620ebc19e832f191626644c4857f1ec512c60a88467003e0bd4185cecd02910bd64e280d11331033606f815101b636941f983ed002a0fc400f89b10962185c29289c1019a265407a833d01a21d8a066cda501be036c4d884b10a4a270411283f307da0fc41ad899f065e0bd41858941019a1d8e3b18cb086171c1418582d685eb054400a801f05ea03ba1adc7050e760d6c3bd42f586161c140a882d307da005417a461787da0fc497780df112e1cec30b42f586e2025c17a48979382089406f815107da005400f87790e0a265407a876181a2326230bc1510b33119c00f814c8963054423383ed002a007c0bf89cf0e6a404438187050a5e03d44e089950a160b860688cbe81bf0b8448a80df09624f1c0c5810e8963037c20882e1122a08946d289310f8a24cc6d2852906e61c147ba817e85eb51fc4ba40df81b6369406f965901be104417089151b4a14a410ac7d32ca905fe0bf89d30f72273a0bfc7d10f7e279206fc0df122a0b842948411044a369437c83f307da0fc43b190111a1a1cec6668d61065626743df89a281bf037c2d6841105c224541128da507da1d844cb889b02fe185c6bc83ed07de35bc2d683f300362d7431b87d30cca1ae476189d112ee35c40588527042a16242bd8c49022633b46bb804d233505fe37a841105ea0b8427f89151b4a0fcc1f888c90a4e270c5ae85991392124c25888970ffe3ae44bb817f28923d544a189a106563e3a464cda50fa6274244dc89b099a258a44dc41105ea08946d283ed1af222046cf862513be0abc350889a91031acc6d2476188221c863e48da481bf10441708915044a369439083f307da14a406f9557139a1f444eb40df87e60fc408e89cd0f7e037c4ed4721925a089408e89311b4a10443e289328823036c49142e188220b822ccc3f107de1c82208cda5044a0fb4717874b1ae90b8648a8933044a1dfc1ba83ed0b3208943bf83752c650a1638485d282ff0fb400a801f0dfa270c142817f12850a1618b83ed07e20fbc3939323099a189c4e489b90822277a114c6fd098508564a183ed002a007c4e1817f8aaa3d7a08ec3f307da1bec2e940df8ec6343206dc0df023a079c06d8015013208941f68e1504da246a08ec17f023a0a1406d82251b4a0fb43bf8e3713a21eec4f3417f823a037c10a8183050a123c1128da507da08a4440411d81be08540f181d901b606dc17085fd044a3694805877f02fe14ac7be8761139e263c49e8951023a26f23b0c7cd1261047607c82fb019e0472142c0db044a34341898da508ce0fb4908852d1c6e24ca10ac0db050a0c1c00f821501be4ec400a9158850b3694112848f07da220410a80df1e5a036c00a801f01da03d43b0831114de1c0c3bd873501b608946d285b9050a0f7a10ac0db044a119c1f683f1042a1dfc29787c38e061322142c4690d360fb415a8e15161108a606d84690d3616e41128da507da0c4c1ef82b528fe25bc3dd8978842b036c06f82e1044a369423383ed0042006c8058313091e22049c385b905e20f7c11482850429036e233801f1b8a037cb1983cf044a036a3b0cda5002a007c07680f503d229bc80540df844a037c3b089450f86232424795e50ffa089413648c9844a1dfc4648da512da24e41cc857b25151f0e06f8467003e1f0a4a2d3eb01bd1d8606f82251b4a0fb444085b90ec20c4c1f0836b06da1ff42cc476181be119c00f87610f870d541b6814c8ec3369411283ed110216e423480df0f860b8400a801b07de0f8499282e9045e1d8415a80810d361cd43bd870108aa28923b0cda5044a0fb406f8015126e57943b0893992de1f344ba493788ce007c8f540df81be44fcb2948c987da00541248761813638522dcc46902970e54a4240df9b4a59440a587c3044a36941f6831301be22044648761044a16e23b0cda50d721d82464c4691dae0ad4a42476187da005404d8c1104a6246a2ccc7610b71037e06f831305c21c8c90886d723563cc42cc848d0c4a58dc4c6459988d21a5c312848c81bf1f0c17080df0b320c4c2348467003e1c8c36b848d0c62189434b8f7f1e620f84247854f18e116661128da507da38bc1f686a11c61) (ReplayFast.packedGroup 6 0xa9c06d81bd08ce008400a801b003e1fc49dc81e30dfa24bc29689270d0e14246f447fd923a248c153838301b6006c0de846908ce008400a801f0ffa401c44b87f12772078c34c892f220e1a1c4908dd71bda0cc42b18dc3030a37a244bc0db0f561f6c49886e705fe4ef23fec1bd1a0504467f883ed0036007c1f7845308aa1ff483b807f0a9e152c08848538c5217da3fec3ed07de123c3f8863108a5047e067811e85f70bec98e934289c30fc41f7810d09c11f1e03184588f8b1bc437389948f87005404c962b288d1ede38485d08f5b026c3b0d61112351b2e1f883ef2061175636585d512ed1b2e333866513b106f63b08933037a08c436586ee8d9b17f406d87ab07e60fbc49686330cc617ec33e86c88d9717f406d87ab053a120c246862f0c6218a44968931125e198c36586cd123a237c15b88f312460bfcafc41bd87da0fbc0de8ea729b506f61f783f30ec23e2c497893301b61eac23483f10f6e1eb4842848f091a160426c8929037a24b433a86631d2d06f603f891300c60fcc1f68f45037a236c49886e50e12249c08f80cf123d1ede30285ff1262261449647ad80fa1d841f783f31f1624cc23483ed002a1eb4159891b013619e43338e3b186a351400647ad925e11a41f6801507de247434c86871c7a3a0c6d4800d186e475c09c8eaf0ec7198c4964761853a24644998761040324c41f683ef26de186c477890b04021edc03186ef091a1d8c22c420181b61eac1f983ef05be080410187c3123a24bc49a8ec10cfa4a423b1d36f11f63da447b88e10c361b9c18180db0f56120c247848d15b61b342c0867d0cc624b431096370fbe441c49187ad12411d8606d87ab053a1f142fe82210dde120c247848d0fce1f6c3128923126a1d8449746ef87da0fbc22a8925262e1d8a110c5fd1232005400d8063010a18ac312892d125e1bbc331926b04411f161f6801500360fbc164891907da005400d83ef091a11640408f150df631cc49647c387e60fbc1008203123a3b0c49747bb87e60fb437286ef0dce174c4eb47b786061eda3dcc33f066226223dbc2231ee64dba3d6c2fd07020cc4a4f4763ab922e623b0c72b070e24423a6c42f24e901e61cc80788e4300ac99a4185830a4eea360c61b1d61185e12f93c285f30be47c745b587d623d22ccc44d2be1154e188947086830d0458a450f805e0ff2273c03929ed132e22694188993127c2a944b18732550206dc74901b5117e22f84e6853f0b9414f4411885636e2205c02721290a06013828087c310f45a743df8436214a1e1c47b2af90efe0949544873b15f4672439782ae36da069c02901a50cbe1f5952c858f11aca72422582ba53aa0f1c3f307de57620ecc93301b7369406d965082ff0ae406840db83c605fc114831303b20b1c06883f307de036c8f983e105d60e641c985b9202244fc4cc89a30bf61b9437d8335044a13341a140db84520c4c0ec82c701a211a4194832f0852036c26686250c5644fc39186750dca0d0c20595d72c562fe21a1c96513c2276c4cc866305ee213a197c1e302fe08a416380d1065e2cd4112432f83b208a40f18313081603440bf9627023a0ae6496892507ee249a0f1cda50042005400d801f03c5076611482b903b10b7616389348573079c00f846705b9076619782c708ce0fc41f781d905da0e641cb839300f20efc4e989a312a6156c37f84e11332272c19a957e83b30764b198da5057211a433c961085731f1c4b741d983b20cbc189965d07bd078e3e393b883b303446d283ed002a006c1f783cf03b258cc3fe818323ae0ae40f1848f01020d0c22a89b683b33694163839d07860cbc18981d925623d420ecc32f08d20fbc0ec82b50d323d9c33a955d03b10e763e389d286870d0c3a7874d177e10bc72e43439c1238043a5842b08722e9a0ecc4690cf20f3c19782c708ce007c9e383431c920e740ec814e873b0f3c16384690cf20cbc9e383431c9216621a1c97913320d1c0fd42298452248a197c9310f823692185c20512390b1e163893317a6369203cc46908ce0e4c03c42e18f6a1ebc4f142c781a2369416382e102fe0cbc1a18f23166a27641fb830b13710d0e3d78da486171894185432f8f5e270a185c78508d21a5c6d287af13be1a146d142e18f5e1eec4e842c7845236943d789b284531c84499417f87da00541f8801f14de1bf4908817f061a0e72112c9bb13b60fdc4e2417f87da0fc4293822881eb0d7472440df874a508a06dd3af1a3503466d280d101b62d7420840db82fe1be406f815108ce007c81f901081a30b1c0bf80df02a2005400f80d101ea29bc07640d181b60c2c068898b136605fc06f8151044a36941f983ed07e20d0c71b837b1eaa1bf44d3850f05c10c2e0bf82f58df2468a068c17f01be0544112846707da005400f82c705ea29bc29980f5065e037c0a88015058e007c0bf82f514de03d4233853307da265c4e180d1197e142c18589d085eb0bd406f815102fe0b1c00a801f01da0d0c11283ed065f0cbc717434388ce0fb41f885330dfa1322197cda50e96037c1a182c702a2036c11283ed1bee1d8c1bf82471a3209741d98f5285eb037c0a882c7002a007c07680db07da250c4cb81c501960cf46588c8b0c2e0dea163d13f02ff007c06f815108ce053406f815101b608946d283ed002a007c197817f0962)) (q (ReplayFast.packedGroup 6 0x6f46ee837901ea24c21bcc0cb0c3624621a4c4690cf20eb21a1c933123e0d2448a42858196005400d80810223346c24694da81eb044437d83f307da0fc437190990222032c142862b01e90a1637d801500360214040862b1e29044608884690cea06f408fc2d11ab90446065801508d219d40888329037a088c18993b705ba1f9c08f826b0132545c2348675050a0b463b18932850b119c2ad801b0042005400f8db1126a4ee40ecc53f122d047e00a84690cea06f404d85d50bc1044606581bd08d2044433c811d023e17542478d5d04461f9c0ec4111926611a408f848d050a19d42478561019606f41f983f107de036c3ed87e70446370c16886e30dca1c5c68d806305ee17cc1a1811112ba257c2ff82fd8cc637ba088c2fd135e262c572811085fb1cac06d87ab05fa0e1ca4f885f10c2242c45892910eaa1a1433189d485ef11a400a801b003e0fbc10886830d2d0b460de846908ce00543868746850b18ac4c2422392320abc491411f81960fb400a801b07de1bbc04284530c5624cc3128919123e24b43b1892f05ee1bc4427411182221bc417b80db13aa273410187db0fce088c1a189ad107a0e1c431949e8223198c6ae40f5891a1bba065c0f50196196449981bd022209bc08f411181ea032c32c81bd002a414a07ac0f502223aec10381bd061e08dc1ca801500360a14317850901050a164998763019503d614280f506f2032c32c854a850b24cc0658659037a1d4c08fc667123503d6065811f01ea0dbc32c81bd002a1b320c3c3f307da0a1208fc46907e6175438488ba81eb032c32c81bd270a4ea413740cb88d2061c33a80cb01ea0c2490140f588d2061c49980db05a219d41c187eb0196392434384d9019638040de893308d2061c33a838305a2044406d87eb074619e41f88265205e1e3c7c48239209e367a065c1111266036c1688469030e19d41c187eb07460fbc1f98ec30cf21eac10381bd07e2006c1949617205e1b2c3c780f5023e1f141bd8f551f121424383823900c624c448f8913122a174c0658f86823f0fcc1f8855681eb0fc407a811f1f1208da08fc36f0f8a0ca406d87ab07e60fc418a8f890dc608e43838063023e24841c08694823f24ec4c589b11352047c4d3454b837a1d4c134817506f5061e1f783f3022224cc06d82d1030e0c5c3f58ec30612152a0c3c0150f5a044410381bd046a08dc30c82d1002a006c1348099031a061c0c087610c62020c7e082ed0a111d8649980db09b2044410381bd00361fac3f883a30522585c8da85908ea70054386c35d0d9b02641344619837a099c30c46878f72266a30cc015013617862c2891a85a3044410381bd061e08dc2fe8ebb072a24cc06d87ab08d2005400d85e10cea19e462e862f1262020c168891f0c320ca41a891d90e5e248230cc395002a006c04187c304c917861878ebb072a1784b1594c907b9178613487608b0b2bac5fe454b924624c448f892f0c0a2ca2284c20700364f04b0b44d9891a0fb41f784d908b218c44988111040e06f426c823505e624cc24680db07da0fbc22c863108d218bc33a87bb0a961fac1d185fd210a123c2c084830f561c4447b88e10a123c743d4867d0ec61b1a284c111040e06f426c8235061224cc24680db07da0fbc22c86310c5e152c3f583a307e60fc438686e30f1e0a4a26cc54b07de0fc4247893301b6160426c8111040e1234284908509061eac0de83ed00c6114403f823705ca0bcc18b83090fd61f142c28a1b2132236c32c87a90cfa24c42e995db0d8d174e30289c7132626fc08f893e8b0b044410381bd091a114411b83170a1224cc23486750aee1d8c74b4577a5e217fc30289d68a97123c49980db0222081c2468509037a11a41ca87df0d2e0a4a284c3f307de214a170c2e107160c16399820f8f16478a088c46902221a6c1da81bd126624d448e892f01b61ebc7d9890f119e23cc9fc892d07061fac3f489310dce181438891e3060a247c489870903d2083c03c8f78870718b44c2411182220e6411487990a121f6c49983831245142608883f307e20e6411487930dc61e5c4998897123904460de893301b604443ef87dd0a1109d613a827f18bd142606d87ab003602c423383ed0042005400f891d277224c43738585076a152c49785370f221a1c10286050e1e23bc47888f9119622c445e93f90bbe178449686d10a121214492862f190a38f45d48ed32bf61d4a284c0db0f560fcc1f885770dc61424b2245858dce036c3d5846907e60fbc33e8699041217dc2fe86290c461c3c492892d11ee121433188e10d8d152e37380db0f560fcc1f687a90dae0ed449786870c0a1c3c47788f7119623849fc892d2132174c3178659124a121436343b587e60fbcb1c41119266036c0de84690042005400d801f12462474153858502220e0c0f187db0d3224bc24793b90d0e375c2b58dec87072474153838301b61eac23483f307de24c437382ff076a1a6410485f70bfa18a4311871125fe1b321dac2ff0dce036c3d5910712420cc443283b5125a218c75e88f3125e1814388411187da248c06d83f3002a0fc400d85370f2a1e447f886e3112e1f6c2a7854b1262245c49481110dde0bfc0dd80fd0106249448a962f0c3222644934585837a247449182a71266036c1f983f10ffa1e543c886e3112e161468148979246) (q (ReplayFast.packedGroup 6 0x84066817f002a01d43eb87ab08d20fcc1f883b50c461a6c3ae80d1123e24b448d833b264d03460bf807527e20accb148dc2819b05fc00a80750fae1eac03c822304420ed408e8935123e19f41c083048043005403a87d702fe1c141f983f10dc61cec10a87290f560fbc01088ef121624d434587892ba62472010c0750e0a0fcc1f886e30eb605fc17f87ab07da1c443758f1d124d006e00a80750fae006a00fc01500ea1f5c2fe801b819a24ba00ac0791246008400a801b003e4ee40688075024a1f4408840d19b4a01d4068875b0ece4042068c0d103b2008400f801500364ee404d809900ea123c0de891f05aa514404086ee837b01e449187d31b4a01d400a809b01320dd40de81c90df2078a0dec075002a026c04c8375023a0cac0de8e0083c701e4491807507e60fc46e186e306561cec49041d980f2248c03a801501a2026c04c8375053a475c0ec93c70efe343437c891f0f5624d488e8781091e0e1c490872903c5034603c807507e60fc4068829d1246076437c82291b4a1f542478935070e1b8c956875d0e521cec49081e3123e0c341694187830e24b20ecc021003e005400d93b900f2248c14e807512621f446d281c9123e1c140ec41c980f2248c49882ff0fa24d0c47d8f691d8a22fc48b8921027a24540e4833d05b5078e19588bf1c02382442f86a327b9034603c80d1124506f635e92ad1c11047603a892127e20a9c48e40d183c6369403a92ad00ea034408e837504dd04760f18da500ea0fcc1f882210eba4ab408e8705223a080208ec22107e2078c6d2807507e61d746e192ad037a06dc0688969050a1be408e911d056e25aa142c22107e201e46d2807507e61d746e18969255a1fbc8d18701050a0adc4b88299070a0ee215bc33b0b0a19944c8429992d604f44a74285932a0cec4ba4215870e0e044d141e380f2078c10a892283c701d437c8228837b06f40f18229824a24aa0f1c07507e60fc46d2875d037a01d41f983f103c61cec37141e383c605fc1008221855a246a100cdc312360cb449041e39b4a01d4956826a83b3468c3f741bd80ea1be40de89311256369403c87d1124506f606881bd00ea1c1448f41bd80ea1da40c786f91262030c3d586e505f505fe03c8922823f1ba4300871081a30344010801f002a006c9dc811f024a369403a83f307e21d72092c079124601d43df91a31269047e03c892300ea1da43e98da481a324dc03a407981a201e403a83f307e2249c38186e308ce007c81f40d180ea01e41f683f1124e1c0c29584c2819b0fcc1f782f70be501e603a83f3004200541f8801b003e01e46d280d10e6a03349dc87cd0dc6044637c8930819b01d40688ecd122e3ccc49480fd073201e494585370e6a033410b83f307e21b8c38086f909462b6449840d180f2369403a89350f6a4fac4984079819a01d401080150036007c3ec87e50fc624d49dc89310c360c0c3758079071e242448e8921072a559203cc07903b10336252807507e60fb401080150036007c48c80cd09620ed449a892f2c6e03443d587e50fc6123c9dc89310dd6181438788ef1196242c088892d0e02047c31792ad0b95047e03a8021003e005400d87e5277212c4b1b8925090a39ca088c3b5125e01d4258893500361a3c951891d05be0adc1ca82990f1a01e405740d180ea369406887b512623e14318862d0571033648c84a500ea11a41f68021002a006c00f811105ee1a5c0f186230c52123415c8925019a1f949dc84851c3d04462dc8111061e01d423483f300360fbc3ec928b01a20f9491e8f830d323e2c31186290571044603a846907e60fbc15b869b0d321f647c586230c5205fa07acd6d17fd036e8228c4e8197367c6d185d91b0101e629b853b09c224a203ac07901b64f2403a80f5019624cc11086ee80f303d4164407581b601d432c818705a101d603c80db08ce007c03a836f06ae053203ac1bd01b603d403a8229200e123c2c090851a0604443f5807904921234214846908ce0fcc1f683f11b86377c6ec8ddb1b8e19d48f385ad0e1232ac8dd8f55202a301a088c48d01ea036c0de846927d219d408f407980ea08a424680f501b606f4234867900f21fac9f485d51bbd01e603a8229091e03d406587db040101d606d8075069e007c2338365029901d606d8307037a01d403c9007022101e67d282dc80eb036c18380cb037a0fcc1f783dd05da0bac03c85b900ea1c2437f85fb0c6a0a12088c0cb01b61bbc00a801b0102049403a40f58196246406d80cb04460c1c0de8469151a0aac1ca891b1ef20d8c9018675002a41f206dc3490196088c233801f12320aac48d8dc50196246407a8931069224cc48f81110bfa036c3d583350556246c11181bd0686248439791d90d4a1af41708e01126a1f7c247434381b61eac724893504ce1cac32c91d8866b0d240658223151a0e5448f8933037a11a400d832906860cd44908e49027a02bcb0b821105290d2607a82c98196080648c82011265044607a80cb0222128c6cf4111819606f423483f3002a006c1f78379044624cc06d82c902220e0c04096410bee17cc17782eb04221e54568900d251e58641a4438386f20e0c0658223002a006c088808106220b240de83ad07ba0e5454643ad86d20d221c1c7ab01ea24c448f83431ee10b261f6801500360fbc80382c886f3) (ReplayFast.packedGroup 6 0x35949528d5684a3190412885548b0b13a4452454b9b4233cc6cd804b0b0a1af46b9804d0ae210ac6c992bb2b9a567c4438191114e16e44598d650a96138c92a8c9e8b73325c92b8d5a8b0b120c06d4577a08a315a025c04b1b3d115e1fa8e0b0272115c54045558ea200eca408409094a16b44568a3889b311bc1f584e5241256aa025ccf31b36012c26c8b6e8a971d447f244d9a54e01242198889100e496c2c292a7009210cc444880724b6381c64f441582de090e05d91dd0705070608b8242809711bc679842b1b3615c46c992bb110e22144358ed510e6012c6798d9b0382546217fc64b10a9070695d8889100e2214439888710d6364c2b8829d07d6070433e82ff082a2d2c5a0864125c650c45b9441588560124015905728aa01b47a783fc85ff221c4358ca516ee315c01c802b20ae4db473f92972152044c25280170aa9070695d8889100e2214439888710d6364c2b8846f07d6120c17f81d71b7647d45bc4195a40e0704071404b809a567c87e8edd00964b7c98c8191032a081420a8b4b24ae2dca20ac02b20ae4db442b934485ff2d0461c802b20ae4db4089854a85a70bfc6cd82d325aa309c679841522de4b54609441580fa4b5421592bb110a105432691551795105603e92d52576221476a841517fd0b4e17f8d9b05a62fe220ad1e117910b4e1698d9f19e6120c17084550b7211bc2158d93257610542bb42d39b3e09842378cf305a616e401d85c528be1034790867b02a2129421484d88b7316e45cc42d388de33cc24183f508564aec22a88851daa0b4c20a9091168910564448807009200ac8a1841485a70fd416945b9886601249538889100e496c2c2d3a9193115de9d48b4a85a709842b8848303ae475c04e8025007205441698ba109623312169c57108de0fac6c992bb16aa221c442888910d60b4c93f4415910e2214435887307fa2ef420a4557822e336229dc26102150bfe17f85171b3614ec5fc454b894a139a29fcf89221914ee6cf8cf30c9a11bc6b9803b0b8a48fc73d840d1e42098c3a484a5085235940ae92228a2f368c236c6b11aad0bfe2368d9b17f233cc6c982ff15be327a17fccf305fe0c2495d88850c9a10ac8aa8c4e85ff33cc95d888710d6229c326842b07fe138c2b88d650a2e057417f451780562dba236ccf308da2fe46c98515275232aa28ac6b11b4514261d58dfa89c33be41b244d98e92488a258c11720ad128e27393ed209111b66d686b11ab111a63bb8674877b0a2415e82c1077a09b200ac0150cd9119e00a8e4a88bf00547ab4453802a3f9a20ec015287d031600a80c48213005408440ff802a03fa1ffc0151df90fe600a841c87e70054ae143f1802a462a1f7c01520b50fb600a8b66877300549d343b5802a453a1d6c01520f50e3e00a8736870f00549444385802a1ce21c1c01523590e0600a919e86f300547784365802a11b206cc01501b1008e00a802286c71ddc1a4434f992234fa1a4c46f069209243fb8fab1d6e12942b093068693041c44381190ac243421a1c87510d6143a16ac0151dfa4c1416a433da58e0fe219ac17701824622196c4bb0b8e4ce2190c64d07850c368fc9338861710a425291fe861300547f08efd027e403a182c4e50ac61452181c22f150d09ee00a864d1dfa416c13d93050bc619d488c960720a10bfe1fe851505f716b488642f784ba2bd217acbc10bc609ea170c261247d0b7e442888910e6201c776945485bb0e643ec928a85b717fca2a42d789da498216ac26524e10b4e439880708bd0b4610c88cc859321ac939914c84f70054326940b226109e60218475110a222476a8807014e029497e918304f609e407c8ee08573005405d803d00450ade0b3940085331c2c18482d6841308243118f64850b1584142876b0b82172473e853102da33ca142c5610ed615ac6ce93490e0e35cc2e085c5096a49ec37183d70f221c943f44229989235bc8f08d7a84471dac86882492aea3adc2358c048443438485042158e0e41320dac18924be13cc0da421380560ffa0dac0bb007240540a491dd036a4d740808fc71f6a03b2045d35d011606d2107c6d50eee53ea106c015041a084c01142018c0e3c4c57441e3802a4174aca87a483b306a40f8855902a2138c76f41c9887e10849f7841e837b10d49144187804e2c120bfc15b2c9104960cb8680823f34c4748819718f504762378119244a1052088d43b01a346f444240cd8f223e2203cc51719bd01d65db80219a62045c66f401f993e366c8928bf880371cbc1c08320802b00546d2807900ea248c00d87cf05ea24c200dc0151b4a01e4b2d8922802b005403a83f307e21eac3eb817f0036175c00f82ff00421c1449a9637070e4ab437187290f12243c479811f030d008600a80750fae24d400f801b0bae05fc00a80750fae1eac1c3802104420474399891f2c6e18141074021803e006c3d58021123e033448788f30c0a478a066c17f070e007c17f801b0bae005403a87d70f5658dc49086050f12478cad686d111de0cec465891b0bbe4fc4185402182fe0e1c00f801b0bae005403a87e10f56247c17f83f307da0cacad685fd292215da00fc01500ea1f84498401b802a01d43f08931003e006c4978021019a05fc00a80750fae1eac49a891f12320e1c8f1926511ee0cecb14883f12364fc4360891c819b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ea403684b10592178c128840f0b9633cc046804b0862403c1148b430d2a1a3a17bd3a900da12c416485e304a2103c2e58cf3011a012c21882290aaa3122114d00f081e028417b8607103608a2303c80710ee4e7c662885117410bde026900f0c0e097417b8011004a1e0c0c88eff1036201c3258b9f22fa330a325c7772519181eb008e2e8bc705dc0364251881e023412885cb896201b416493a90a633f6c00892d309e643a228bc17709e62e242988671013e47aa258cd570d8601b40bb951909e6103c046804b22d212763628da4861301b42e58db08593501c036c08d081e01b4218804b0a2210ac6b9406d9b360c2428b806d27520234237840f093a33cc025922d110e21ac164807d096112768318169059245d44368c5711121a8c35c943b18b2316c85a8c528613145c03685e3275211bc24186070d6a15dca648cf3245a221c43582c906121aa424e42c985923122303d3a908de181c8318cf3245a12c632584b11b262da2325cb4b243232622f1c08d081e012c831806d189d145e2f18517007601b43258cf30cc61a2c96a807d18ad1a2e9d491d7194a12c45bb466380da145c2f186630d161b0c3548d5e8d17313c9c5900f061253e2331d3a90c9633cc33182db0d5212c4653466388de4ea43258cf3245a221c453803b0cc62ddc5a583f107fe055c5b984fb09fa43e48e890dc8cc74ea43258cf309621b0c64b464ba0c6315c88786078d8631122f1c6b50a2f0234207804b0a2305a479a449d9af6364c653406d8a221274046840f00da012c67993a91b56328428b8da707e236b477a91cf1ab24b545b84517a752328424e8dab011a103c036804b19e60134ad586c31036356440392d517ee2dc2288c49d011a103c036804b19e6013423790fd245a567c0c8888511123b5443988071dba4c64267804d0d524ea42888bf70a2e178c6dd92d516f1178e2f18db109f21afc2af87951b79178e96a83f116e5145e354851704e6357a28bc2731aba0fc46ad4511994e32941f88ca2893b0234207806d04a31ad4025406d82d209448ba849d0d6a4ea479a806d29922dda036c46f1b5632946bc9219222a1afca1d806c893b094424e84ab82d245d46d0449daad2366c33e81b70d0212740b48f351ae5127688a851101fa21a2128cd570d7a094428b40fd9daa21cc07e425184a212743618d5d27520fc46ac8c971ab600a416fc2df2875127612894c905b71b0c5b2425184a2127416d8dde893b094416d8dab0bc650ec3628db1216a36f2128c49d0c0e12749d4846f04a237346578de709564454243943b0ade01b2128c49d1ab2018c05093a904a1181e32586071af20284345464b8c9635d2303c0630c0d127633194c916ee0b6e0b4803b27520b6c6cf864d0076171473d840d0e0612742634663a992198c5bf86071705198e05094c927521b3433193a90d951b365cf860717351b2e1288b708cc7198c5df46c190061c8234ad1cf18d91a3e3548c3e8d17192c62b4687865a1fca258c0290ae212c21c6c57119e50b6e0c08b8c840b01245fb81171006435c43982da8337232c7a686d281fb3bfc76e92df26320e3410280fd03362274417468389d221a2036c86910e65154015804910e220240368203261e11bc95a80fb16263f34a94927c8d034ea464f466da22a44844344667a5ce50ea325c6c300563f34882936d07fa206c379880710ee0b4497e4607811a103c02593a920c609461288c4e8593445461d4251836e0b2412886071af50b261f5864b0056199c8f0864710324b8c164882c8ccf1964255943b193e44547e68d5f20aa356a325c663169a192cb1a91148cc7441440c92e51695192e5a68b85222a4154aff8b808c5b21a488a461989c60d92255c02b110e22144358ed510e64db41fe8edd25be12ac56b46078c0e50ec985856f1aee0c846be4607910a3b548828d508bc7221476a91051ab917862b18c768a9745ac11994a888d35224a1d433589ee0d92196c4f70caa0d9217ac8a314710b56015947a832b045c5eb40db8c9a0bd41ff82d504fa11a2025cbf9009633cc0ca832d01b601346ce959f0866152a06dc0db189e1554a8740db81b6367c6b98da10c9a171473d93390a563cd2196c0db09da367c6b9803b065a178417b8be9096a0cd22f0c3ef045517568168c4e8827567c6ce40db81b619f46798f25193e104c2a545cb87de368206dc0db0b95174e27683870caa0624768926881b719642418f2501b610ac1fa8cf3090611540988c9f13e6045c5b745cb9b3e09ec6d04555a3d242a20cad5690329104e018804d0856496c08b88051006435c99b886b27f64bca0cacda1009615540ca84130b9635cc6cf916f16dd172e67984330b96098492f9465009a32f492d95291005172e2198cf31b3e17542e28f1f1e6a4ce42e9852b1cf5104ea038d7a832b012c0ca85cb1b4506562aa8cf31b461ac46ab826109fe104c08e92bd0b5a06522efc2051d9e23442ef45d5809a35444828f251036487464c45098a12378c1d78dc28ba719bc9ff45cb8d622dbc2dcd2d51aad15562418c4f1b461ac40eb8d568a974e245b744139b4a15d408e42d38aea15ac75642518d62354208ec049086611bc0158119023a415c4438885022e21ac439936d07fa104c37991a480970b4c5fc8cf30096366c6d0854b1b3e113c35e857104a2) (ReplayFast.packedGroup 6 0x414025843106421afc6d2419b809604763548da28233092493f40fd81fa042c02586a91b36368c1f78d9c8217012c35a8da081fb012c08286a9009a03f4218959f1b36368c67986b51b421934a5e8d65049e042c4068edb243635cc77d8c9e821711bc40c8875110e57f2082c5d501fb355c361804a80db16b4287404b809601b45fc40db89e20d92036c06d053a11bc24180fd085657b40068105009204649598edb01b64b640dc874d023a21ac2ba81c726d6143c364930f11be200c42e88731d924d9206dc06d01fa10ac0068cf3053a57b408281191db64acc0a880db049e366c6b28411079e1584ab740db84920544af68da10216036caa9822d1ad90466215846f1016203c439880710da4d94ab1945926d6143c10183010b361bcc41d410580da03f4215902d001903f6036829d1b3e075c6b980fd248a451408281191fb209241198c9f2482368208cc027009210cc237880b101e20344398807110e4d9495a806b1fa6505424380fb0236080c2ba821f24fa20e408c8f4d092e1342082c1d701fa01b4013804908660a7423795a11016203c0828873100e14dc9b292b500d63f4c35180fb0236080c10f819b10710416219880d110e50546ce40fd80da367c0eb8d7305ee041416885d516de366c07e8253275503f6026846f10163b544398edd1dfe1ae435182710322369407e8da285a30b446ce81052b5620644068d9b09b2197c9d542d1820a0764168864104a6509c18fc80b27550b46629807d16e5076618f8c50820b0bdc237840f0baa01340ec8b6f207a327c0168153231e0644082958683b336742ea804d2b3e55642148fc5193d075e6b981d703b108ce6508dab0b8a496487941d780da0a746798d9f05a208cc219834903ae366c6ce92b72486327a119cb6f05ee113c11983638a6a368a168c06d053a33cc6cf846f05a210cc1a48d9b2876566c4d243498866367c036829d0816269440690ad04a636849209165193e057c6b242d185a20bde5b7916f1b410b465b7844f046655a20eccd7300da33cc6cf82f708de0fac20785d50866009c1688c4f1b3a368489a81a9293a48f40d885c51b46528c143800f1d6a0bc420690790c8e0f547cb82491eb2076217bccf305ee1754219834904920d8c6cd8da108d218f4879436399e6094c1a4c2f70baa009c219846f1f52158c6cd42f785a20bdc2078c4f1b3a36847e5923d036217147cb800f08190bde17b82531b42459466a42f785a211bc2ea8433004e3ea46d0856901923692168c6a32b96313a12ac07d189d041622790a1006e101c25a909b0b7e171c118857d0eb61e4493d855d07ae0f140828b2c846700dc8f640c98b8a40cc064411987d60bda036c06d1aad036e215836280db012c5fc80db00da092c5b78edb101e201c405887308561fdc46386f30d7a0b44ab140db80da012c06d823302320f4c6798b610bcd046612a82490856012c97b85070d8a0a8476e88191daa21ac442850f023216b42858349160d0f4e03686b101b6367c215804b1b46313c2a5801e869336bc9a58d66846701b435880db1b3e11bc21586bd09063eac5c888c70d8a15dc2d6823319e615c46cd4233885611bc7d583491b4a1934237842b1f5615841e9804f20b22b440588fbf04661c741ec954887a710ac2378fab18ea42d42f0434998fa45b474585631d25036e358806d0856012c6cf83d306921ddc3b586c51b7e57d406d8b9118b50f4e35e84832c8615da036c06d1aad0c265c48dc285ef1fd4439867e85931d643f54229a67a19d2047c80d108a2002036c5151aae08140368d730096367c04780db2a49023e047916f2a49023e2378b6f1b3610cc01386bd24a63684679923f04923f647d4880b0d8a158c4398da51b3a43349b2406d989e367c047806d1ae645bc6d082291aad01b6047804b1826012c8b78c29009601b2047c205011e0b246e38b651aba2694124923e85932d9412989a4811f081404782291ae61b146d08da50c9a57a207ec79511861a7407e85d70832157a047c08f1aad09463269016811f367c128808f1ae645bc1148da084a3012c603808f00961af4613804b182645bc61440fd89ea426c9b4408f96de01342378433040a023c0a890ad2352202c4068ed5014e0a94205408f840a009c219950f0cfa11bc04780fd1bce37246f2923f0492094207ec433009a36ac6ba8d9f247e092489d8fd9054a447a047c02708660134237924519e60b2417b943b090e15842b781ed1bc6203404780fd02ca200c6e1806b07a64d5217bc43308de221c4428889101a3b5440392dc8593491467980270866013423782c905ee121c2b081ed101a3f6407e82ab2ba90bde4438889101a201c7ec82ab1fa50b26a1d8563110a3ea476a82a1014d09467ec92051f5220347f58cf2845311bc367420580962fe20ebc80d081501b635e8bee809701b40eb840f011a178c2e5804b201e33cc9d486a917721aa41028ca680db075c207808d0bc6172c0258cf304a212c4036900f2752155411482c904ba192c5a3820518790b26114806d0962178c2aa82512c02315a114c06d081e02342f185cb009610c4679825109620134acf822904ba192c1844229881e02342f185cb009610c4679804d2b3e12c403682512c020c220ebc5e304a2172c16484b109060bdc11481d7013a0984720422985ee)) (q (ReplayFast.packedGroup 6 0xc166c182610ade4a346c2874909ca158ca1d8887114e49748ba42db8d86354a039c3f107c2007c0398b7305b60c840fe830516810b6e00f8073078a2d046cf8b7307c20b6c182cb710ac64674271864d04c245d494681510e920c144528545032e05a45ab43c580e6367c00f83e10a760b6a168d1d3267101ce1f0919d00e617a4339905103fa098477b928d0a86240a0fec32103f901ce03983e11e3e0f8413085e680e7007c1f080731b3e0b443618d5885a3007c1f080731b3e467427182d50d160f142b186c305a10f163618d5a85a3370c1688c9685ab4ea41f042d182c65422039cd9f087a4674271853b04c245d477b928d02a216b43a482f702d201cc6ba8da705aa33d2039c07319da0b44643407380e60f12278c64d06ca13d4278469587c200eca26468f822e010c8ea46738c9a17a4a9345d5a33a4c24131864d251a549c3b985ef226d15be3268365065a09842b7430ba0c60d24679815d26720c2c79044a3894a128a0fed19d09f613f432685e92a4e3e240fe86748b8f39249ef832683fb1d940fe91368643467427d84fd0c9a45042f48f89051e49c433a9051064e171c190919d0b8e193433987650ba9178e0b785e28adf15bc32f467f9f9e158c515465f8cee3ddca6b45e380b6178c27d84f9017600e47e39613238e2cf2324c1632581181e17784db15c5178e815913687a719348ce84fb00760d2420686750e06131c0b785d483fb17bc2d581fd07a5175689b85ef0b56004c04c45c7827e23f22a1c62f0fb20b0a24ec3a525150f861f08d8c8657291c524832b149508963a78225075e06448e1834c87c310c46c0961b07c103260648e5a87c3007c5b78d9b17f210c46c083e10a8612742f3454387c2009c9cd85c708e2158c2a18d9f087a50ec7d488851112092476a88072bbe193462483491ded150e272856308e24504aa685e904e2312482885432215171e1f88d9c893b55346b943e187c210e4013849d08e2158c2e38fa8893b179c2f490511b3a1e5424e45c78496355a24ec49d1aad0f8621c85d50bfa1934013801f2736313c02183e1221609c434c85f10b8e010c21c91630c2244ea2eacd9f292e00322e3c249232915c63e08a968a871e1440e8ed5116a22142a1943b099e10a4871454588ea3b5443f90bf2601110e021817e803f36342e3929f1b3e007c361807d1aad007e00f8d8c886f57740ff401f989e171cb0d85c7253e175432f864d086e4cb427192d500aa0fc42f1801f1d46065c2b58443261610a421084cf0a89110e32f83f10b8e4a7c2ea801f1d4615ac326932d110a3b5443f867e803f171c2ea929f07e23a3c32f85710b8e10dc96a801f0baa4a7c6a785e300aa065c221941308524e3c8f88831114a4e04a7a864b1971110e22188848bc74a7c6ee45d5886e4b542f144438cbe15c443f8ed50b8e193433f932c803f171c21b801f088631a200fc5c72c36007a2a2c5451172207c2ea401f886e171c94f801f088619243478e350ae24a7c96a8dcb0c9a353c1f886071bf2065c0ae9027106220d48f8888b0852504a347c5c7086e110c96a868b8d8635422a2c475032e15ac2a2467f88ea138c0cb93010bc3151c13887852415110e01985e108861e7a2f0c64d265a4b5494f80552836110c24d85e108411926326932d19da474ca2e44378b8e586c62786490cbe171c6cd929f17f255ec21b8d9e8cc700d41ec46498b8e4a04324464b806a192a324c5c70c9235ca303c6071c71197e00f8cf28c97471c1ec464980aa506c22184211e9243c2303c34928b9175613993008b7f15d42b58e6287bb0b9c1ee44d197ea093c6b140b9806a4b6c05c401fa99236342e3961b003d08de0b085be803f13442e382370baa4a7c00f816b006a049c9cb8b5f28ce02ec7e381a1033a0b2ca678ae305e113462e385d5253e01542f384d1003f007c6cf45e79b3e178e3618d56803f10dc00f45d5846e35ca268c035024e2f84268442584ca19ea11bd16f0baa171c22180552836108402f84b5084a08dca4a924b0ebe099494645d58baa171a2f0c05f046f3d246f8823705d2136a2ead45d2836110c02a84210b8208547c883e68b9710c472345c7886236022dfc5650aef1394960456f8c9a4c4c1b2455d82d653622aad09904661e94acc454b89e60ffa285c4f308121014008852b23d5141e46a91c70c6913c61968f891ded13ae252947289bf042426f44e1a2464dd226cc19f056d134605d816722b112c632491c8892f0cb4270446f885a4492234d0bb0819113e9bf8f9b222a3272219c4e50ace151a218c04b1b1910ae11c8a2c8833159cb0a44118f361e3c2c943d98176008a1e9d5310d310f166248c3910462d021a4d1d306c901e603c8e2e867b28ec3068a3e866b1c0c1c7877c85bf0b7c5b6432187e21e940d68b2f002e051a180cc23182612b45eb42ff8f2a16042ad42f78072026a16fccb71aa90b46256833c84670bac7b28f7e845b1644506421fa2ba0d92102c15902a632ea0ebc15b02b2384a0dcd4b10161066e25f91b6821713ac17f4105a5ca21d207ec6510669012e102804b086203f40138105248a48846798c9f24860b7c6ce410581fa012c361921f0d5204146ab8d9b1b461934a5e8cd4820b03f402593d9243d03f60dc810b0336193408280fd009610c46ce943b22aa22120dcc10b0336) (q (ReplayFast.packedGroup 6 0xae602d8fdf05720fcc99484270882173a171c5c90f9d08b617195bf09fe2cfc0c7848311fa06bc1164513864e1d0c2ea422d8cfe08b21f9c03d1e3612e426d42e3807a56fc33e84ff0a2605441f98fd71c120b8c0ae8bea87e73f7c05d805b057200f42e784271e3612e426d82ed03560fcc0a3451380b60ae42898441238e464a289c05b1ff2016c15c867d272a10a423995bf017613fc33f8487110e2034856867d272a10a423984ff0cfe121c44388a700b61f4c5fe87e3094a130425c851322ba18623f1c03d216e235490195a701e51f4e17482e71ced1d1e02d929311fa0a0c0d58e768bcf1cd43e985e70d4631ecaaa86a918f1179e39a87d30d46179caaa8da08bcf1444239910f0e8e1f8c2f3922c8fc71aa46a347d38fa62fe23eed13721891f4e3e98c4f004e11cc323827f19aa23b23e9c6a30fa51f663548c268fab3cf47c047d39cce1cd46d087d188822f0c7eb85c5001e511468745e7910a3b542f347cfa2ba0d223d6d19300b600ec04c91c70f5a23f222dc03d216e101c2e2845a8f8b045c665479ba736012c24187c4890b2034443943b1b650a8e6b981331b4507be0db81ef022601a4151848515c11c9624186131c1904ce241801f1b42012c35a8d811b3e1c9422095030bd2135c26a81330d2e3dfc3cd8eb5213618da392c4412aa21c923e6d3a919c11f1600f8e56882b13e420a400989ca00220d1c16903464b3c7ee47c3873e053a3ddc6b51c590c8e19190008e8b1d141b2464b88924e3c02a864a8f7313a440593be8f5b04ec01147a1903e520a3cfc4711d251dce23887728f27012c64d40ef9f8e52cc0774119823220623c8c475231d07d609381f48f1f012c728478d8096306a3c5c04b1b1117ce9c685f32a1610323c4c08f1c611dce23a8c548ed3162c11145159aae3634a8e801f0a291d6612488a8811f09dc24086470496023c47688190eb11d9e0c8865c8ecb0e647ca4763978a024a3b0d0c70cd507d60be81f48ebf340c5be8117195507b621c81ec8ebb045c65e46278c4e08e22b5c56b1a2d1d6e0258c4a8eb3000477944a1a59222ac88a43998fe20e643f4449f893e12840a6475388fe110a3a7c80b102256d4780866128391d360258e568e8f3a5c21e8bb68e7315ac698473786da051a221c02708851af635e8da08e6b012c6c04733999639446218dfc8e5f012c60c47298ad62f92392c1331e191af635e8d8c8e234704af3470f8fc20cf21dbc3b70fd5088601b94812a160882113c4e502b6159c9a342099eca0824113470d88fe1b3a25fd1c707f1119e25f84b708cd1c261f382148e0b571471546ff8096394a377c4ef0ddb50445e14545a8ba1514a0d46eba8fa2bc2372d60d1f7d1b8e2e486748da705d49b846d1a37a2be2366c02f26ad1b2eafb87a10e7e0d92364c15921591b1612f85728d87012c6b7469588723eaa345c8e71fb1184e3098d8c8ce7007c6d1465f8e9e113a309c01f0d5a368a2f3c04304fe3ec22f1c64f0bf50a969078be705491756832836489671f2425945cb872e332a298c1690a6108062fe820082371bb408d45a585a634e20ebc1d71a250be637b82f887bf1ba41ef411b82362b722b9c18b0c2515c632c94208adf0bac2d244ef888213ba2b6c3db27951516200908e8a872c8c9c8453baa2a33ea27ace0b1ae513c6798814a854b0a9452e4497840e1a72227c16511c50aae36c86dd0ef90a46326849683bb295c0ee8a588297052c148407380e60aac2278b931a4912ce1568de28947318c68b407380e612cc694444f8ada159469142ab8aea32442b48d368543291415582a1145d10c62b88a9887c310ec8b1434186821f3c3de8a9e86570ccc19543d39482282451f43c5874a078a1b3c02f29990d3e0d68b2e868f02ec89b814c85930b2488d87ea86670d1c199931a868f298419d8a6a868329e43da8a7c867b0cf430d861115390a4610882910d350cfe531836706620cfc5304321874a0e8434d4305906e3f2217bc2db15ee0d0458c833316350b6e1d38bf115ed0b565328a51068e0ccc54c901314d901ce633834e803f01cc2e5961b003d07f613982f6803f0f848ce82d5003e098c9848304803f0f8416a801f233a13e40fe401f87c2467416a85e920a21cfc326954d003e098477b928d0cbe1f64481956d05850b5600f8073175a0b546cf807307c24c246cc8adf193a363c8ce84e320de33c40ab85732a121a546b842d580e60f848ce84f91b220c84626847f00860b6c6aa8d9f1b1e0f4c16a8d710876113a190c07307c246746c78e01003e418c678815d07a613e46c88d8f20c633c42b38d9f09c635c42f1950919390bde021847f25fa205c05342db87c20b6c1f080731b3e363c1308ef7233a15bc8ba8d9123a605a417b8d7119e2327421d91e6861713cc1b240738a9601ca170c5210ce901ce1f0801f086201cc56f826305c2360c5b58c9b00520c2c6cf8ef709e248fc2d68d852c1235ba185d3090d7e362a182c4f10ce50b861f0807305b70fc42ea407387c2007c21880731b062dac16d830b18960b846a9830507e23612182c04308ea3fcc2b1943b264210a48bc8d6e85c30b8498a830486170fc41ff8d830c9a36142b184e31ac6418c27e84fb061633cc7c48d6f02ba1d0433a843900564b0c2518c9a85b710c4039801f16d60f846cf843d05b6) (ReplayFast.packedGroup 6 0xb560258d8305aa1b4c74442d5a5260a0c02d8bdb11fa418c0bd83f5090606ac44a8dab04c20274039c13f06ca01cc2ee863880e7120ca1e83d7060e01cc2ca82d50e4905ee21c83f509060e340bd83b4886333a43a08d4a82f74d3491e817b08aa13140078a7f23ae01e21c6c04b1126360a182c11f03320294220843908ba4e6c241848719e60e5c1c684852152015c007801720460644568828b0cb2012c22b929704ba06b444a8eb505820e9c9338307264a4dec1898595060a10c46694487a73644d422b445d80961172242c1af20450c1607680f302a2129418281d088af196422b445da736360a220c0a5023e06640d48d9b07ea1a8c3c5805b252652ac1418437194e1d0467e443780b600e40b780bb170e10dc1ec443d809633cc1cb8cd0876b012c21c9431035e23f42e58cf28353047c831819882f748f4007949d050e06a40bd83bf0dc9075e22e84c516550666627819903ae0ed213ccc930cce35020ebc0a51b36047c0eb82790872327c209d09f19e509e6052811f0d6a068c015843904f236720ebcf2d03ae00ac35a80430872104c13c8cf683af11d4015843924ae0644995908d0226206490684e68333313c052811f1b36075c0cc8439087a34cc1cb8ce08333399c052811f1b36075c21c843d033221b4444941319e506662fe802b087244540cc8c86887b4ea408f427984f250ea0ebd5690955047e24180a5023e2fe421c801f2bad066613c9412823f10f408f80a508722fe46cd844103ae06643c58893090a056c67e4485890a4aca14dc3f509060a120ebc199087211cc9298cf283331cd414d804b033236240cc8487005610e424188930c2613bc95992d903ae350c6a693d3290d13be21c8484890f012cadf8e58833310e4239925319e6012c6c0847309064d34a688613298e092434a85610ac606646da44418882366a14dc3f509060a6a220ce9d087211cc9298d31009656fc72b443d9b46029421c8bf90d52003208fc0a51672047a16bc3870ca6060c94d857f1f5e477c22984d505ad02960528d5685374d3414240a5814a2dba116d279014d05b66798133822e327a052c0a5045a35cca038d9a814b04cc0258e1b014a4e6c099804b0906029400f8e2f1c3605b411680a517f204cc7148441053631a435a843c888317a46348027090611d4021864104a655dc476880b04e23b54846844103223f8c24387051a2e556465e4487a40a345a220d2870d7238ca0b6c1330096386c0998c69045a02945fc81331c52120c00f8e2f0f76094c23a80271fb21ae471989030b160f6c0b684290ee904ce09980a4887b34bc1299204876b120c170c01f1b410a1622e94d123264ca417482e7228d069e2c5819987b6016c9a694d1034e1c7488440a5814a35ca0c2ce110c8e564a052c735014a08b46cd9569030a06645fc8da12b7e0ed43cf82e1050a16921dac4730ad20b8624182e1004e13cc8a483b50a66165c9368151215a20343e99236876b0924337931f1f510b8625d84b5246a0ed48a485c105c107be2398eaa8333061421e84ed229248d432784ed00b64a4c47e947d084e13542a683b50ee214b20c2c44109de1bbc8c99329229217940cc84ef229211048c985e50bda4ca437784d70cae0e3c0c2857d1e5222420ccc6570dbe176a08fcc2b09065582064c57919e9029639a822d014a047c6cd8da309da399c3768da0814b08b4052872f01921d6c02585351cb103260258c6f0e5e1bfc021804b004e032467981972ab21e440ac87328193012c72c878f0e9a1ab4733804b0191029611680a5023f313c1b18bf8814b02940cc81a5023e061666b8e9c823f0694614843d214a13bc0c287390042337c08f8f6f1a610696a5e923528e5066674487d104be1dcc5a981a50332121a0d2c25f0906158433f8e6d079e1db43f893c90ab906663d6850b0e8902966cd87730f9e0694704843d0bfa42940cc87e30ac21ce40f7880b1daa31ec02185e7014a0f6c937816d204a064425d877b0e7653c22f3c1ef0e721584013816d0ee907be2f390ac8333009c3b98e9d18f63a4466f87430d5a010caac90ad231e3a7c698880b101e06440cc83db0b1605b476a880703de442a3f1c0271f52121c44288892b2e315a285c889100e221476a80272bbd10f67338dba834b142c3b981a5004e0a142998249087a3ea2299c76b050a19e4a6b92350a660544856880d110e121c21ec43d1b3d1f4e21e8e990d5a3a6a0d2c1a51b3d1f3e61486ef0fb230aa3d6cc810d5231fa3bac80f100e202c76a804326ee460a3a2cc310d5230ba2b4c569050b15843b58285238a4f52285c4410b8a142c9cc8bc28e531ca461247398e723a422b4c77519fe15a467b44bd897a522a3a1cc290bcf057c66f45d58736144a2e7cf1f1e56099a15cc701216d05267db84db09f60522116cd57045a2dba151cb49018908b66b982a30e6a179c11687ad0882399a116cd730546179c39a82b9045916463a1874485731cd42f388930d46120c39a85e72b7e13fc2c8867f0cfa0ae409889f7004213fc24195bf0cfe164402d94ab079229d447e81ab25260a0c5ed83290cfa1f442e79329084e0d149548c650db2542c3d3871f15122a6c9318a968b9f13fc33f84830b2219f426d86df0dc21ea49548a9b0d0a2a5215cc8fd02e206ac15c43f383fe008a116c6a30459)))) (q (q (ReplayFast.packedGroup 6 0x12c12a4087978e3592025c39708da0a6c1f4804b010e04746ce81251b35012e3548d9f01420b4c0bd800d085201cc356804b060a36046d280550a06108c26b84d50bca17b45e38b8b1e5203346b282490f3203449a5417b85a60a0403983050d5a1aa402584751b3e35bc6be844900aa140c21184d709aa17942f68f29019a1e64164864b0c3e2a146328184810f11b43568323010e1aa439a807300aa0c146cf8da5178e2e2c6b2824902f5021e14b811d03da021a0bdc17b034d021e19182970d52047402581b701420a040398d771b3e35bc0cb823108920154b0e8819103a203441a8fc3193200d404381130246073c0a8912e86470b4c23642978d62355c1c686ad0d5202840398297001a10a439a80551b3e0c8c6d242978d5a1aa414b807300aa0a046cf83631af90e3635686b10d520c140398d9f0b7201cc5f7872f071a30021cbc4830ce60c121c6c449072d0b4e1c68072819b01cc118844900aa0c14281842309ae13542f28f2905e21c7431d80cd0591047667982d3073a0ed408e439d85a60a0424180730a2a04741ce8304823b120c182801f023a367a1dac48300e614541828d6b1aca007c5e38da2873b35ac0258475003e35ec6b78a4d004a06121cbc05506450b4e1698cf2871b30cc182c3051b410d8e22483238846223c210430580e6120c8228c4f00e61cd41829581253e0d8a0f6c1b7050207b2182d51917f256040398033149a1cd216bc68321650b56241851485a72fe4a64807285370a046b9429785021b0a142c6cf1ba50a0e3678d0285030a0c03982810e6a4a7c6cf42838e6a01cc1408483003e17f490b4281809636042a2807284f30f9c263865709360d920d8c21d036108be3558da284471e5480b869d08d6106c8764205853a58441348cb7085507be0998cfc83db15ac71541b180522f8a0c4c5e921c64bec26d407396de01cc0c49524835302bc00783be834f54d4a25418996de0624358807283332f5c2568c228313120c33941839d164494670417b9afe1264a39411f86460ada088c03f0045041e27981730485038e8de90d281a3187c16440a59e5250f204fc281256501ce6ab8073013e3e9c04f8073014a00ac21c848301a2007c07181110096041c433811f0b7e4c84443880d10d60fec1fe84a50b5a05ec9598fc302b2512c36a8cb282f7012c24186131839047e241801f10ce012c0bd8c18820f04440718483003e047c0c1818903320b4c3cf8483003e10e434a93210492221c083880d0eee4acc1dc820483331ab401584390332221ca0a86a91d510666406886b25660ff40ac85ad289638320c4c4830c26120c0db84390b2e0624443880d2af23b6c235827d22710626a0a8e94830705ec2398483003e1e7a08fc0e30222120c3098c2d0906007c5d781b7005610e43b587292642221c446886b106e0fec1fe84a50b5a4464630815111fa06440e7811719062f5a088c0e30906007c21c811119e6219c08f804b0ed2120c3098d8a823f120c00f81110f1a120c67987d90c2630043b5856d0e3a4402088c0e30906007c0888189023e0a6c0c18d490d7e35320c1c483003e038c0888189023e0a6c3568d34823f120c00f83f5023e060a0c4c483003e184c0c481a71a6a00ac21c94d1298e08bc12487f71db63eac252880f0ac221b48a58198834f11cc2388eac833352e4338913106ca17942918ed90c690626241801f034e060e0bd847308e2350a0bdc76b0872088c2b0932127061a52088c0e30222120c1fa8be5023f007c14241118906007c3098111034e2f92088d5bf17d9038e071843902223474449804b0906007c853811f26421a54443824926e6134208fc04b1fd9044602588931831038e2768483003e038c6798fcb0b9a15fca4e81b11f2e14b41439349052d038e9a68cf281a302940688da0813f313c04f811100e602940718f25087200ac08f811710a24cdc402856110d60fec2529340823f010c21c959f1945038e0888073014a33cc1fa8f2d0a61027e62780a500e60444071811f04c2497c6798177013e3f740c892312656158408b851724021e4a071c0a500e6044424a80e304ba11d408f84ed005610e46d1817b0306008499b92470ac2064480c851329e5060e025802b08721ad467981331b3e360470c85e90d7209c49438da482f70cb4276802b087206242e985610afa4cdc76881132a3e4f9407840e3814a01cc0888495023e01cc92f847509da0294015843902f6038c01093372306491c2b08805032221ac1fd84a50a5e14b40c690211a6215d460640e380e6497c09880a524be11d4015843919e604cc99b80e32b0619940bb8aa282f700ac21c817b07f612946998ce1022e54dc99b417b88ea21a4438886d1daa2024444908d23063e8c699411fa49a4b4c0c1929b0afe12949b6886b023e05ec62c86a318ad05ee0c18faf2536114c16b839c823f00ac23a81ec822302945fc8439001a120caeb801f0239034659c8bf880e70664182879b060a012c08f8199014a10e4241817b05aa06a40398cf310ce0e5c916888501a2475c01c843d237a333a068c04b022239a2039c17b01a2098404e88fd25260a0c02d8bdb07ea120c0ba81ab00e652aa068c2d502f610e40f7827901a210c213cc3f50719034613c8397245a0344673438da5260a0c02d84372955044602581111cbd) (ReplayFast.packedGroup 6 0x3bdc08184830b4e11341c780610269040e56a836b03bd01862a190f7080602ec1b883d9041a03b40818060826b08cc00f858d0b0610fc326844b0aba3bdc2e6844d216e103409a8011241608447c681468467007c2c68583087e1934225855d1dee11342c4859704be4a2c0efc2ab2b65052eacc823303c504a600f906f2006401c80e8f2d0c9a0e3c7bb85c71dee40240b494c904c200440a58147026a0c84094419d803e19341b2901d200e120c8378455086e3cb4946867504c2455c2cf86210ba242642aa86db09e2171c0198607201205a411c8011028e0c840ef819d191d052e16e814a8b9b4fc47b1920a8b970e3c12f90931ed640040b380f0893b407400f42898c9a0a2477b8675056a0b749054289886e127422c801f0b1a0a2484c8f30866b1c0ca5941299ef6482a090c01f0b1a1624326848d093a116409081eb02523bdc33a825f0b960cd407845cb871e3daa094c01f091a127422c858d0512426406f41218c9a048409486450d320b042f892cc8513007c2c4864d2416084434b8289200217bc46d87b701e1127600f858d0b1237fc2ad42ed8c9a189431590511efe2bcc33a4135a516127417682e5026a07aa2adc64d0ab6155477b825f055656ccab5928a8a47078c59340338066403c29181e525891726262804b166111d679684748b7f11ec1f587f50c7a45522dcc6db2b61061628a94630309108e2f48422830b00dc6ff81850481169627481f88b2f3cf484944ef8b12041c55284ee8b2b062436d90e480bf111402f85e922ee3b94319458b8c9a0d2429e450b849644aa208c44b0912142c32a84110d350f0e3ca85810785107e2f48445083e1a5c97d9110852319341b2848d091e098403b8ef7251a170c2de862f0c420a4416187e5090501de3268365091a123c13091d708b23bdc946800f0ad6109c34b8f7f0fae01da29ac0270ea21d82287c50f049214d22bfc533101515f668491851a0115e63268f892b3115d63268ef706ea19d22b6c64d0aa90c36326836509da0c342a1c49b0a8515ae380859f0ba115a63268365201e147c22a4563abd6007a2aed59904664a2a2adc64d0aaa19d22a6d5990f4a120c1758f648a8b00f421f9505081212e4171420f89e60d940cd820e8a874d3c37184c6811719341b284fd07e202ec0b785c7011514d62d68ef68a6711fc76a887f0bc202a2045d4ef0642022a298c64d003e562c7c48d950b2514be326861704be343c241928d0e0247ea296c7491c7d148e22390ee8a0716043434257853a095a231c273032e11fc27280a921b22062192c50306490bd6453875105ea118a24fca19055e287a12bc26b04ae292a1adc57b2b150526222818921c6017424f942902910c96279817301763f8c8d891dd07060c94a3b8ed109de03c4a7d858706b5140e2bd85028a2f15ec25e44698caa194c23443c3878648ac23588790f42156a285c03d089627fc79d8406892b1d443a584948a070cb4277c4f31da2522a273c25322c112fe3ca85810fd912ee94f8542877b114411883bd234112d662181068107403c01c948d088e015404144b189fe056c607422da6a2378a0e4c4bf048104be2289570821300eca0f81a6817f00f4a0f40038076507c29e843f26b607249ca84b9021204bc26d4001890209fc05f825300060004116439584fe02fc129800310864eaa15ec4291e71061621f935b030a1022151c2bd05860e5415144aba2ae0b64385933881ff03fc1ec4499a332423224ad5671c190f5ea37845107ad122e96a81ec8303060496844878bfa3fdc006448580c61d7a211c43f0845095e14e8256890711aca9344759e6e14c2239d405003d11c617394d488db13ec9a9445d9616007a22bc489003d1156247801e886f123400f422582ba089220dc64109610fe625d902885bf10a49b141a1871e1de207fc0ff00c101460d0805083e3172426090b6836b33e40f881130322009c923417b84b602520bbc43717f205ec1fc84f302ee0b4c0db81b516de0b4c16f8d57219e206c4038c9f10a210a4ab886af1b490b7e16f844887f305eca4682d2836b497c0da901523ba15eca20835f20090f761ca83dc85bf112c20d4255805610ecb11417b989e114c12a8d9f02f62dbc6b98d57196e00ac21d8be284eb2dbc6b98d151aad0956229817b0cfa00cc16983f91b3e35cc6ab8f991b0105ee33e817b04ea09546cf8d5716de360421a8ef484eb08e433e82df052a09d4517417b82f60b4a229d40708934b4c9d48ffa8837106c24844238846538c007935a8883421c21ecb2705ee383221cc57b28810fe61209391088e4e549b183f8886f366c218c3b519e510ae5ad84219a3e10bc68b441ba902149c79a43d7a75200cc118950d27e90efe2258ba287732cec609842f18310ed680182d28097012c58642df80960b7a13ac04b04e90e76025946a872f012c56d438d809654ca1b1c04b0d8d0c8e0258e70860b012c73c42d58096391a169c04b1b190a6e0258d90852f012c6cc42818096327206cc04b1b2d020e041939501b1095601d81c9087e4d6c9ca84b502124d8c26d422180962db20f6d175091e09840f382c30faa0afa0d3c53d039200ec9ad8185aa161c220bdd00f099611342454125809639aa08ec04b1ba903460258d20819b012c60f4073889a0882025c04b053a0b52025cd5700e6)) (q (ReplayFast.packedGroup 6 0x55c0ce8bb1176608a62728135895a449409a92ec833b012c00f864d28de523480384370ada10a477b824916c630547284157a006007a018c12f0062012c00f864d0142400c0ab81938252401c1b2819d086e120c312922e82af007c3268b3b184a0664611946f291a401c69d8c2d179a15b4886412f80960fc409741358ac210a422b412f8096007c16b82fb025e04d40ab8c631a5a34ac68f84e529424b120abc01f026a19347e181531016204478081571d0a394c2569173258a16b42b0822882af21fc76a801f0c9a064c2ae92c51ca104be3268b5b17662ec40cb856702ae1394299812e826b0c14612813517c90c161068d80826b308c60c844702690bee2a5804a85af012c026854b05ae0aac00f82fb1a5a34ac272846f2be634bc2b0958a85f7013400f864d2ab23f0c742880b08de45cc76a8e8f0b5a3b74ac5867504e2164c3eb920a85af013416b8b5b17660c845d842d799e6013400f864d03464b546a7900f091a0d9422a81510852138c2b092c11d0a3764b0a8e02834730940cc91cb1845064e2b0864d032e1864299412f895a21a445290b305f61462068cfb910a1012e6b9804b1b4103365ec84a524dd012e64f804b05a64074066812f00c604c406884ff095a13140c9843b0825064e5118d2e81a30b4c066804b025e367c784843b10e220244288fe91a550336025812f019a0b4c0688193256e449440884291e024d44a3c8161095a396c35d91e50a72374a068c42f2c8e0ddc89295d71bb10336025812f0326033480e848d0852104a066c193009604bc06881a30199034625684ff00c603442628131071a27d20c9c04b025e0b4c80e8fe90bfa14dc33e94791a563944217847b0056045c4289247100a200c0c9886b1daa21cc1fe83fb1dba4b2c47f85af0bbd075ead18f088097012c64f410b8876208a025c04b1b39017ea8886c0809711fc025805f07d2366c272810b0919074e20f8d1f031310bc2df862c829312846b2410b8852042a025c28105361af402f812f00c605240c485b10876012c09c81d6831311fc18284e507d2382c16b414988fe017c097811d029204940318429085e571c0c489030b72163c73a82970e9617220a4c3e9024a1394085c6832229017e097805f02160524021900319b64f6c6464149821604bc02f81492c8e34543868e8f28f2394a0a4c10b2006042c02f812f0086074c0a483af2bde3a3a1d7cdeb1a0a10ec894414980c602846ed8d2d2bae045c0a98fc30852573c4089571091220d474a856103aa0ebc0a481791ac9074e085812f00be010caac81d3089257bc69744499a0e10ec2be41d3861618f423f808d0056028414195d704a623b4214842f0d1609c4ab88d1f032217a49e681490d3a005c0bc8f631505042e140812f00be042c386829a8217042c055811c8217010c06895590535017e09780630892345416981d30216337414e805f1995042e09782d303a610bc23d84ff00560fa48018c8d0216336a0e9c12f089234546cf812f08920b4c23a829d00c6400c0e9805f1ca5074e14e802b00c6017c68f81c103a610a4ab88e5a88eb0b4c2aa812e83a7045c0cb9437232e074a224c12f08ea0b4c24c8cab08922f5a24ccd571b3a112423f90030056028460c8be5022e065c0e08429087612246138561093205440a44475825e11d464f85559b3a400c217802b038233ca23ac4750501042e0cb9437240e206440d85b30b5e21ac43b83fb2596042ca904475825e033408e829b085e00ac0e0847501a11256214835ba98a3f0a155cbb32ab22d6a097cb6f1ae60aac09782d306b612542aa8cca8abb11fc0cb856709ca42fc90a4555ac8632aa1adc2d3025e0aac24a835b0aaa395c6e98d1f04b21c3472987571caa50cc2d884291f26407c7284555892a13c424a85550aba11ec2ca8e43101e21b4a4982830eae3fc435d8e9a8b2b3764681846f0eae37722aec47b0506407c21483768aab12542ae964307d23764a568ddb02c215522aed6432006340a2aad173256e13943a7435b8556360409782d3092a0d6c278d6431bbd0d6e0a9918109e20d6cb218ddc86b73f0c4088f0102a60d6c2288555095a47949a88da48aab590c6ec44f1809a5564b218dda892b2d64aeb412f85560b4c278812f19be523465586b719b904be16982ab291a13c409784951d12377c74b8e57085a19b224ac2d305561554a4684f1025e12542ae86b7299234ba2aed4c91a051256807855d091a123c214856123ce4b5c0ba84948abb52346ec86b71d0d15562aa84f1825e13c42ae948d1166123424784290ac2359464f94af1b4200c41fe886f1e02366c2568e808abb30a45f28f5b200e309c3598c2c89e304bc27888b3091a123c21485611aca327c6d08ee71b3513c65eb812f184630a40cc8157291a34ec88a91e710de30947808ff123ca30b2097c4f1025d15566148c07291a1552097d389185204bc60345558d6e309a097c6b7184e04bc35d8c2c89e34214a468449185a30a43598c26864312b48e542dd83ee47ba155cb6f046751bc169405f80be11149b18594841b00cc9ac41df96fa1adca3c8bb4836b1b3c35b847f1d1d04d68f890d282070f3c0be81b480c310dc00f858d0b0619348a484830b1210fc225855d00c215d415595b30bee0bac94540618c9a007c2c485830b1a452421f844b0aba) (q (ReplayFast.packedGroup 6 0x37c017936110163b5440987f9003e077c1398ec7121a0c740c890fe81ff00c402a801f006a00e404b802f26c2204c3fc825905ba0f6206fc039012e0b4c01894790369025e1698039012e037c07f8ddd04a6231421486b3045903fe169803128de0b4c01c86592bae10a49b1802f0c82094cabb8813102223647808b6f2bde4d447438e9b0e9619ac697815b07ee479206fc09705a600e401783e90062007c050819901be376c23f816e81bf037c01781f90cb2575c2148ed501fe57bc86040ff96b62ec48f88bb281bf00d40e49390812f025c16940a9996e2dba04bd47900610146a3780308073007c9d48bf88063007c01c8031012e01446e992431ca611fc70d802f26ea09cc125880b0b463b545d287670151014600f82d3007204642778031012e02ec0b380511c5e371c326836509c2009401380ef024e2e62028c0972c8600c404b81190072007c6ef805102ad00c604b811900720b4c00f900301fe490c3268365200e120c21b84fb09fa14bc06f855b006208442bc86290cea544c2e540df8c9a0d9427e9243091e401c06f8f63056d046600f80392486025c08c8e1b1ca602ac23f8284823304646b94051885210bc2168b7d00a2377208cc097007202ac08c802f08f60fac00f92432c8605be6ed8dd909ca169208cc01f007213bc1694051806a014432e40978072007c049cf2d17f100e6049803907e2025c7178e5709e203fe72b8e2f011a0b4c00f958d2bae3a5c1de9310812f0b4c04983f10072025c68f847b02dd025e6c080390142007c1698199012613e408c8e2901fe37d43a8825b1bea00e4050801f05a60664714815b012613e405d83f1012e4eac0c88813102243fc42d8835063a08941a68e33074e140a08cc0a1003e0664b21801f09f200bc07f804d08f60fc46b2815904b605ec8c78813101620440c8885b1daa21cc78090ff014e0c740c481190ea20d340e1960f0a320e741fb92de8233376474694432bad03fe32d819104a6025a049c03905a6024c07f8d311a3e193468b801f014206641b284e309fa13ec695802f0c9a055c214842f085a115c5ad8d2f0ac23e2429886751a161d2422740ff812600e4169801f0142066407f8119005e05fc326815706ca10a421684e309fa13ec22b8561033a04bc366853f1d1d067674295bd22c2092446041199c5e38ac08c8e2882ff013423d8e9102fe3a220ccc54b0649024e32c803905a6024c6968d1f08fe05be1418d17011a007cac695d71a5e10bc1de8b5a8127007c169865901420c9401c80932c8e03fe70d8e53025e394204bc7631dfe056c40c915f1c51024e01c801f05a619640508325012e35940ac825b0126202c4088ed51e0203fc0cb90831dfe394207fc08d05a6007c7158e531bb65634aeb8e8f077a573a04bc01f05a6196405083250072025c07f8e1b025e394a07fc15b07d611ec07f84e3029b094c274831e81ff013423d8659011a196c0c88763231e00bca3f40979c523a142738e508073028400f819917f200e40b780bb09f20de420a900f012e0534329835701da569c0ff80fe80ef207c03b419985a6007c9d48c2517ca30640cc8c2916b21934026819708fe007c8c880f7103a1e1445a820f0866308a0ccc2d3003e4ea45f28c25032e306477f801f2752304c23f83e9103206647de8c228333007c32c80a1064904be1f4812e80bf10ec02f418982b21fea08cc5670231055e3268156826b143c76d411982b6013423d83eb032e13948c881190ec504be57c887f1daa42c431e855c811711ec026917a80ef0fa485e404b95be00e404540319dee3ddc946401f80960fc403b80310096193465e8e2b08fe04bc18583651c5213ec27e868f02c24adc68b880b10223b54780801f1cca371a00fce2b003e401c2978e3319d637d2097c0311c5632f403b804b0142304c0c48d1705f61a3c714407780960fc4018804b003e19345cc8cbd1c5604bc609807728de52348038455200615b42b08e291dee19d427282490a5901de018812f182638ac65e804b1a2e065c17d80771c5104be0188e2b0096007c050856925aa353c807820d031238a46e38df502a2386c20c8d1680ef139409792b680bf202c434850f1fb100c602583f1006200ac025801f0c9a017c03b8cdb026a32340cc8cd906ca13ec27e819d1956068c665841f19ba10ec10e81fc834719342178187182a087412488c119b9067666d84e5003e123c803852f1aca158432f8ce28333017c025864d003e00c403b8cdb026a064e8018c8c826b11fc221830b19b101de02f80310056018c025801f0c9a028466d8bd708fe06241b28c8d09c650dc0cb881b103a21dc45a82fb19b2159c2a387850d2e175c47f8ccb083e337403b843b26f232aa085c59d2869017e025864d00be0bec0858e850c3204d2085c2291b35017e018804b003e028402f9003098a042c0c4c01f0c9a064a085c02b184a308c0cc84e50312306400f864d091e401ca3c8561185a580c5ac935f0f822a2a02fc0310086012c00f864d05f606741b284e30346017c6318d2b1a062f640e98d2e80bf007c326811700be0a4420f81c11d0a042c74741c180561a3cadd81c08523394c3478e508347018c148801e833b068c5f2405f8c9a017a0abcc1522aa0924434806d1ded04be2b3857e8063327c025801f025e4074097804b0062) (ReplayFast.packedGroup 6 0x134aac8e928243048401cc039006238c401c81c903ae00b40e941d785a6013427995591c5615ec24a936283a7070471441c98072386a0e0d283249d060e0008dde808f355c6c08153222500e60e081c91ba607240e08fc310163b5403f83f500720134aac804723c237b2023c2d300fe0fd401c8fc31016060c76a8eff032213b42bd8377008e156421490412ae21f0a0e4c1831f86202c439807f07ea00e416981c9009a4324aac81d320fe10b41bb8e9283a701340e941c983063f0c4058ed500fe0fd401c82d31cb23fa40e48e5283a70b4c050800d08524d8c169807f05565234747418383063f0c4058ed523c20b4c7288b592249072613f9214830701fc1fa803905a6030c5ac8182838309cc7e1880b1daa3b7403f83f50072422c72c41b581b2068e00482e080ff01fc16941898012368a07bc43b1d2d03362b0849081473a440558e2a80ff01fc246409fa11a48ec2408e9280ff01fc051844b013e3a5c00480011d31028e051809f006238bc0008e3080ff123c051809f085201fc2b085890b1a160c066843f01ee3a2472b8e9102c24adc84484e5101617642df8e9c81ef00246888da2819b00b47198e2f1c5238ac3a592128147027c214807f07ea007caeb80f70b12028c0668afd230a37ca066c0cd00fd028e21495d707ea007c0518189088a378474e96471cb106261fa801f1d31028e07b84292bae12040c48277014610a4aeb84451bbe374c205832f09c655e207bc4292bae44941fa801f1d1612040c482771bb1027e04f80f7030f00c46d140f7813e10a421f844b030e360480e807f00c6368c32690070b2e078c07b418780fe068c6c0847b036242044018ed5030e39946f041878c9a061a0d8c21d1aad068e72a8ddd1d32193465b8186813f027c21f844b00fe367c881881b10ee4a746c04189805a3fbc5cb8819101a21ac45092b2813f10a405081a30bfa027c0068d72813f068c2fe807f1ae644948458dd90b12062404f41a380fe068c0da8e2d0362371a0dacafd211637720d1c07f0142401c0d18afd0019068e71686a71c6501fe03f82d316de06742268d72833b12341694199ab1e06648b786af1c65066635786ab1d3505fea028030810f371ca018dda80ff01fc04380ab176e01fc0bf8481044240745d981990852124480f856103462ec20ccc07f044240745d9900720062eec11b8bb0820b41fc2168104810f021c03f8b7c8313057c1844087a11605fa03fc17f00fe021a051ce970d4a3772043d08b1aad01fe0bf82d3014608c40c48429088e01fc9708087203a0fd400f8d9b16c60664124858d07b6532c0f98f18833344544348873273e06620c4c0a3046212041fa801f2b1e062480e946f0922407c11f8561033a3a3c74381a389ca05843ac92ea833b183c0cc842d06864e7a0ccc6a71cb506260558da081470b4c05180892b1e0fd400f8491291a07a478b82c10402367a051c4292bae021c0518d691ac9028e12795a8810f575c06180a3010d05fe1fa801f1b4505ee7fb8322823f067ca518f5d02ce0f3c08f81ea82df20542da415786ba2e3a005c24b004e11f4272915326ea002c88b413587660eac3aa407380e6366a097c54b023300246d040739b3a33cc3a98b6e80bf0464681400980e6023432c80092c2209a401882d300be57ac11c8a2d012f02a46ab405f80e6002432c82d3006212ec6c096471aad002601882d30012401caf588811b3d0026039865927b20b4c09781572b5e204c405880f11b23b5440381350012010c0bd80270c8219649ec8d9f1b36017c29a86b30e92359425f8da4801319045ad8097001104d6039812f0cb24f645b7804300620b4c81b8561089601cc09795af10223c044058ed502ae33cc09a8d9b02b6582c6d2874b23ca46bc9744157806201cc32c93d905a6400c0b780431fb2202c76a815702f64d8c21f8d8082f7010c09a415782ae0af49b1416f825e2dba0abced5026b33cc8c88d9c825f00c4090d40505a504666ec94751bb5025e5da86b3012d00265d88bb32756002440540ff96a20d6c5d24073806201cc2888bf880e70b4c5fc80310cb204640908073025e010c0188d9b1aae436c35d8d9d1b4a582c07f412f97622d6c5be84630d76025c5d94073a91a173c0394121806250149d4848d08523c7c79a848f049209740a885611aca2dbc0218cf31b36327c17a880524b50466018865908a608aa07fc6bb01fe4d4435b8e9a81ff1adc018843f085239541e18e9a812f00c45dd935108520f0c2cc405f8c821d82028c64d069100c66b9801f8072007c24e80fe803f007c018809705c200e407f947902ce014402f802f0232048421d8d57043a4bf4402880d10d604d2090c01f0062025c17080391bfe2dba08cc031012e0b84049d4791b3d0146028848e80bf007c049803880a30a24090403980be0fc401c8051023200bc04b82e1006234c45db8e89249e203c40394791d2e10ec0178bb71d2e575c97e821d1bbd017e67980970072014408c812702ae00c4326809705c2467420f8d9d286e04bc76a805f1d0d055e5d9812f1761049e6988bb71d221d4c7444119812e0b8400f80a10331014604b805081ff025c6d0405180a20b8204bc09700620b4ca3c80df8d6e367a04bc03105a6007c04b8dff007202ac5be947903ae377204bc0ff006200e41698097053a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb432c84ff03023594803877f09fe131432c85fd027213d43a88b331ae6196434f84ad00ed014e001804d8cb21a7c039400d800600242fe804305a613fc0068d1f2752069a006c5110085000e1698003009a003472b80a71d39003602680030bfa010c169800d00a634cc2c58d1e80a7010c16984ff01423cb40298047a85e011a029c1091cb1003602680030bfa010c16980a1006201fc72c8d33006607b45dc800d1bc101360018da1030e103c2fe8cf300860b4c0508da3008f3cb4094864d061a401c0a586748007000c6d080470d56014a023c047009a010c68b810527523232023c043221e1aac6ab40038cfa17f402182d309fe011c02f80031e5a04246c040039a3e000c0d3405f8cfa010c169805f1ae6095403c8d1f16b6020c106407984aa010c1698b6f0066360202fccf300a719f42fe804305a602842458d56808f19f42fe804305a613fc72b8d3100663cb45db81a7098a01e471782551bbe06048038139295e1dfc74f8339166500360218bd9095a0032021c00117f100e62d68f8904261294236403789ca0fa431f91cd2591007e21783fc801b3cb4653400185a600040068039203a00dc00f9103103220349288cf2800300046cd4037801a2dba000c001001a00dc021820f16a1010e023881b100e009c021800d0072000401b901d26c610a4035805302663232029c87d020d011e881801e8003003401c8001008e014c1918ddf0af6017c717817b2bad017e029800d000200e4191857b006e12f466f4055871e311a023c047003e120413b82590b75011e191804700aa007c00094ed211638ba02ac03719bd011e00f86ab1d2d00060068001007200dc029924319bd0006006801f0382007c02380011d11011e00f8047003e48cc92840538002007e0068039006e06d46d180090062407400f8bb71a6201dc02180270a2e3a24a17815b24a2395c405847b1daa463c7f7819104e213e487f865b08220cb472483270ade1a7200fc00d00720fc46d1400d801a06d40bf8da2801b0b4ca028d73006e327c00f8053046202842fe800d08524c0c044867d006a048c8c682a280a708cc6c0804d04fe3b7440d887720fe367a00fc05307ea007c02a80d92116047202acd570116021c029802f07ea007c12593752c8609cc409880b1cb21fe476a80551bfe0904699921500be3a4c12284d709aa18f487d408ba116014a043c05307ea007c01b8ce1211632aa030c0c1226e087a02fc1f70cc5014e02f81b500a6017c03f806108e6368a030c07f006e018403b407f806238c2039cd31001234ca030c4cb09720624a2d84cb0e0e3a741c08e9080bf014c01b805f011e376c08e8dc71956340c7ff8dd92b6e0e546ef405f80a61454043805f0d4a38bca018e9080bf00dc0308e2b197a160c9d28dff2b1610a470d8ef51c59014e01b853705a601cc6e38cab089a516c2658fff0b5a12946ec805f09ca06147c88dd3281a02e4029817f1bc201fc6ef916f2b1e37743538de280ff05fc6f08037195654bc46986a10242378c6b2858d078e07d2039c2d3280a01ca03bcce10012337a039c0310f110186226819880bb11ac121403996de0174ad2803880bb4f6401c805d00fe19f40308d73007a02fcaaf92410b8a0a6c22d82d5024a102425c842900e609246bf82971cea163c365812c80e712047ec85a3101621cca13868d27250186030805d1ae5018601c82d31b3a009c02184810cfa00dc0308429087e367c0658d81253a43d40458879032e202440f882680c300e403f8fc500e600f420485c11f8a0b4c0f8867d0a8a1f740c8809f1032366c6c084e5229901766ce805d0072366c240864700ee440a02ec3f5007200dc050805d19b6023c6ed806101464e84aeb8e530852503a030c05d0072023c6ed829b006e336c24090031a5a1b1470281592a7243aa02ec039011e01740cb9539006e064c140405d80fe00e433e809f10321a2c0308d6501a21a2c1248573090243ac0a880a103064e84aeb84290002395c02e915a81a321ac124848101a216240938fa1014202ac081848701ed049e2c490e7094a3b2c2d6821281a304740558573064501865e380399b4600c40d180390232193405080510cea0184247407f806e327a01cc009007204bc09340398a9601ca01bc07f16de00dc0688d73008600e4ace9128806f00dc0e4d47905a506f66d086a11b4903feaf58d9e81a30b4ca178036814f50bc018407f85a651bc01b4047800234c201bc037007301fc679403785a601fc06180470072034433e80ff014e06f4020804d0b32394c5d2819728b600dc1df8209010a40e472a8f411442289c3058a28837b55646ce80ff837a0b4c16f933f05a600e40de93d10af613b40619363085203fa0e0c001176d06f61698039037a029c246844d1761029e0688481008607048df80a6838309fc06841bd81a206f416980390382010ca028ba4838300b4927880b1daa034424090a2837b00b40e041218c7e096c77740d18072034409082d300fe501403941218072048472c800907e2395a090c2d31b460024a0281d7001204842b18da0824300241f881bd1d2d034601c82d302420724276857b03a6077c5dc82df01a1077e2bd84ed00124d8c21480d103af0fc45db41d389da396400495c11cad07260908153025e07247308bab08fe065c87541c9825e) (ReplayFast.packedGroup 6 0x544271943d0492158403e8b6f015605240b7c02729bd052600080ab00ae51e422e847100fa2dbc1788eb51b0e35940628d2b1d1639440b786c8818b00046c3815f002e032ca3c8711091e11c418584f32492058c0a78527015a11b416083ed2a8502ae00791d717f1028e000807d03b2028c74b8d312bd6418c830819f2b7e047c71793111852005c00780570166337c5b182872c4a0312051c00103b20524831819f0146408c74c8c2b2bd602ac718414983b2032c6978d2d2bd6345c0c9846117ca4ea47e881491919064e00095eb00fa10a42158491008e164a051c001019601f45b790632b7e028caf58c271caa3a3c013811f07d611e4272819319b9028e00095bf20c618fc065807d0146304c1dc8c25023e46f43168bd681470004adf80cb0156028c70d942704a6047c40590b9197907660008d2b1d123a1c83195eb184602ac71441d780023944adf8d2a83870b4c21f844b1bba070c0e9c0011d32117474b41c3804e10a4169844b1bba39541f58049038634bc0aa8e8f16f6400c74341c3849e009c84b8cdd01963a3c5bd84b51d0d070652987f0837b04cc4f841b580020a2c16041a9a13a00020d3c9f1055e27aa05fc0bf00010496000807d13d1041600084f906ca06bc9e2855f020a16041cf904681532a9c56081c3157901d600082d3036a069c14791db01520fc406584f9035e05541b28105208241c40a781a9024a144c32d835d026201d44f689fb096627c203acb6f090a01d435d8118836b393c00041a986c244b2065c2d3035200040d9817b000206bc059828b0366015c00784f9002e032c06280bf20e2053c02d804100fa2dbc0aa83650b223fc428986930f4605c41b0835306b2133c26e8f9702621b6c203871f08520c6c593821702323004013806f100621cc6c5933319c248a46a641a9835206ce7fc80008353000427c81af002e015c0a780cb1d6a31c40af41a7912600020d1c15519e5066669786b71a61065e2238b6e832705843dc41899586181456241878876009c927815b0c0506165ed83850161059e0c2819f02ce06a4ab9418589b241840cf933a83071b5c62041819d4e123ca178471091a421414590a90166003c5ca942525ea10320bfc4710eda097c30b83d11992539c328823b062e432a0bdd4e9091905de1c7884682d3161c3b5806c82c719342f1415f8a2606b41cd80b280ab015420e4155a03a0b4a0a5ccb71ab904ee015842f296e105c840904b07f60ff41019588825f123c16940bd8dc202f41f941299e860ae43c041278df21de2092c39306a6144a090c121192a05645ee412182aa057c5f641199e0e34d2086d2b320da01c2084c46b20c2067c00b80b3029e0e6c51a410588d61a4c019855e820749dc7ea8ef681ef0b8c20640d588d6067c0599043091a150c20084d90cee4fc433a40d185de015c0dc40cb8366534a036d0d104923b6caba880f08d621b40368674817f06bc5c793a30baa02ca054c4f9035e0bfa045c7a30366022a039d3ab1e0650d202fc4e52a5d0136031813080770b4c01d8001221e027c194941f0132017c78f8239285e02fc99c8e0720c6209403984ab019604c424786750b26193402685f3016604f419f95e115e237740548cdd1a5e30845da40cb8ce214ac2a191488193182430d8b24817f3c7c3378348809b0004842803b0132443c05c960d015e53fc00b8e07029e11ac02640b9815a06e409d820b0045017e01d80011fc23ff4239844d00bd029e1d181e28143194427e8364810f19341ff8ad109061074043409f8da63592047d2850f52022e1d180b2811333043538cc6810f4bd433a4085a0c60002041cfad20e901fe1c78b0280f322bca5d407787ba54ea039c4f9035e05d47fa836480030004627405f809e01f41d0902f0109014e00b800f01d9012e0d78eb2806311dc2744029805200c2004c0091bb200040ec4047a85e016c5ed88fd08e21114994810d09b6526c75a86db0e3a5612021c0c917f500265d886ab05a6523474340038e3a18ea000c00300120002001cda10006152c00040038006366a000c003000202846cd81771b4500de1f48ea48063045c06a4003806e368c0218031000606dc050804b023100c602380091b42010c023803109fe19341b2804d8a860b42023cda3006f00dc6ab8047000606dc02184ff27524b548878131098a327c5b78d73022e52fc4fa4047806e368433e8003036e010c1698d571fa235943a8804707ae3932023c2d300864ea464f8003036e13fc5b781310d1e04cc6ce89fb1fe21dfa01bc04305a600dc6b980472a361aac6cf404780060b4c6d084630d6e367c6ce960b037900de33e827707ea028414e8295008613fc9d484c5297e297a019c4f70e7a0d92006ccdd022e2ed2001ccf3000600346d0804320de19f4050816922ea0a540218f2d04fe359464f81631405000e02182d3001a000c05080331d2e3a64023803080670b4c6d195eb006100360c486a50c7e120402182d319e63cb400180331aca1d446cf8c9f28f2058c6c0901d07d63674272803708ca35cc252800c806706046ab400d88965202001c003001a0134019869f0086144403f40338086103c216869f299219640218f2d00ee12b427f83f5098a16c42fe845902722caa006c0030012003402980330d3e3962019c04305a600cc13a82d30086)) (q (ReplayFast.packedGroup 6 0x164c0bd840d001a005c059806109fa2c0ca1681b700ae01f40a09065079e235c9be837f05662bc402a4061829e164451a40378002003400980af002e00dc787848f014a032c3d38365061613f42c9906300c2051c26c816b03ce455c136844080c300040658013015e123c0068017006e0c2c2c99063036e23f403e83651e1e11c42fc80a5028241941e788d700de1b6408f81a1259a0182037c001001a004c0578017006e032c247830b0b26047c00080cb002602bc247800d002e00dc185859306ca029483283cf11ae050483181b709f63c3c00c800f08e223f42fc845f02ee01862918c0100aa1c4c5654055801a028a01bc46b0b4251b40a7401380020154009819f0356032c006847100fa017418584b5236253ec01b873b2472136a02ac0010026067c0d5800d00fa04c402a806106161234055830b001a01bc0c1871e8157000400794e91cde1032037c00108a6003405881a905660ad4136831b06e2514a030c0cb00b90156000807d033e06ac0658471232a02b402a805d8b26123a02ac00108e2029406587a7001a0c2c229848f0bba06a40c1871f00aa0f241a0800100fa04c45b7811918024f644f6405580020c2c0c1871f1cde057c02a82d9087a0c3ca8040138002067c065848f0b26149c02e80172492057c000807d08e2032c0cf81ab1e8e004c24785930a4e01740568041091a100c04c840121561494214942d014a1e9c5b782f107920afc59382c10492046410b8c01004e449c037405d800201f423880cb033e06ac7a38013091e164c185848d0806003402e81430b524e7202ec00103560294006807d08e2032c0cf8f470026123c2c981a90162149c2468403080242ac292942f0bf250b43d3805d0002026423880610a46553c15a81dd066e07ea030c00100fa2dbc70681210232049202ed42d07922c9c1bd829915e23a6a009c001006e164caee84910bea004c22c403780020c2c75385dd1a79003600080a508e201f422e848f091a018406580ab033e028400680c50b260c2ca2594730c9e177410a84011d4e004ea748426801b000422e80a500c202ac0cf8013001a33fc67e86a71a5d0036000848f019602ac0cf80130b26041c2298191014a01842b0845d00fa00dca17805d27ae003202ec0010156032c0528061091e067c009859308ba114c6008c270d4e30aa006cb6f001a4be407a84d10576473c899400d96de202c4088873106a073c08b81ef001a4a746654037800201f4055819f091e032c0098593020e0294030847108ba0c2c2ee8453091a3a9ca7484271f6e000403e87470221004e00080ab033e032c0528061091a123c2b0845d0cb211c403e908500261164a749293006e0d94271813f099245d421383450cee19d412482b30e921f8405e805d018235940ac833d185d03060ae8d6480bb185402e40bd800201f45b78cf517ca05246b240378002123403e80a500c2004c22c840f29d242140af80ab033e06ac0658429091e158422e847108d6193c2ee84271f6e136c79483830db605442e880bd2752027c13082d9058619ec9578749006e34b464681d70aee345a01bc00100fa04c45b780dd01ce030408b81ef0eba00dc66d40e799ba3a3c8f38e2c81bb155c74380c1818203562ff860d158d030655a8abb06762afa05ec001091a53a4238818f017a039c6b2808f867e19c4195405d9d0e309c69781d31d1e1b44716401380024214055819f014a0184246845d08e250bc2fc80130802023c06081f10972017409f915d2291017600080a50156067c842801300c21174238942f0bf21234200808f0182100c01d848f0cb201f402e86750fc2035457892cd077603b206acd65000201f45b7829d0386309a060c03b031e0e0c2358542811f000484280ab0356032c22e80a508e2007405d80c12556131c1f38f2905e21c6404782c8802702ac065942f238211b4009801101ed004e00080ab01960294030942f238211b422e84710bf200ec842819f091e035485b840d031e003c009838301624aac23584fd24e219d404782b50fc20b2206ac46d05c502ae00080cb014a0184246848f08ba11c403e88fd015e17e400b800f0032475c055815f028e053c22c80d5200e2a0c0f88163296a03720b1c14f08d616acac840d5800213cc2c980d501bb474c20640ab8156000447e80a500c201f40d28ea6815700040528061018a097c24780ab0cf219440848592815700040528061015e0314247807d04be005c23880dd05864b3405540dd86aa1cda062c00108ba01f40bf40ab91ae164a052c001050e06b40594061800251e4af580ab015e06ac83080cb091e158422e847100fa2dbc1788eb51b0e057c05280610b263ca438e8d65287a0924062850707b2059418d80dd0486138c27e808f02c61faa0b2c2cd01ce090c02e834709c616f433a81638e92058c6128c2b1826308c5f2815d006d058e6cd814982ca05ba062c131053d0186185820f0c9e19440b1803f03fe008c06080611f121c6a052c001015602bc0d5847105e23ad46c390610196123c4128261014a164a055c00100ae005c247847105e23ad46c380c502be02ac803819f07aa053c0a3846b09f613f40f28f890cea3dac3be86f9063502ae000805708e20bc475a8d8702be005c24780c50196164c79482c1015a053c23584fd09f63e2433a8749028e) (q (ReplayFast.packedGroup 6 0xc85b84c1215601f4012838f02e21e02012c001001a516c001803d13fe2b4403a90ab0042164c03e90b701d603843f58797006e51a4178402180020034001803d13fe01f485b80eb098242ac03a817d03ce4a84803851303c6541c05581a104d610f2001c001001a01f403a945b0006079c950900703b657ac0f180af001e1034a1680ab00fe2c9c6f18011840a2dba001c00d00fa516c00185270a3e14a420283ff04d2112c11c802080070034000945b026201f40a880750b26063c1948575014617f422589ff084610141348011001e0094a06834f00de18ec31b80032bc21f8408785eb293220aa037c00d094a164c3d5813116de085c14c806f001a584413480c118522f946118c251832065423b84e507d61904062887a81834be440780c1018b20844038ab1156e01a48d98f86818333cc2ab8117044e336a05ec7c51a3d028e006945b047201f40c7857500ea164ca2d80a30fc202f41ae80219b3e0034b08813116de008455c814b15510086006802116dd02f6006818f2bc24f242c987e10a81028e00080a32a1602f4204843f15a217dca8040bd8806032a051c00100fa103400780b1015e04fc1b286eb1b3d01f6000800d28b62dbc05e858d0b0e01f420290b7081a112c098800f047202c405780e304d2584406d8a010d222cfc4748365051a0f340a2870f06f901f6062807d007a11a203ec00d018a193405e85870b1a01d4a2d8b6f0262028c22582692c22030431d807d2bc2043c3f0837f167d030600680c100df01bc18b87db092e08d2060c00d0c9a584413485fd02621eac33e8b6f0c661a442f5823505e60c3c0608485156e03d455a40c18262030455982a7155d03065b78acf0182155c0ad819481832f9464681611a55028e000800d017a1634a2d8131018a1934329858700ea2dbc072843f15a217dc07393f7014623a40608021890a1adc01040a38146367a07ac6e9072d039e2c3858d02622dbc06dc00d04d2584450088e915e201543f080db00410396006858d28b604c42c38b6f04d2584411c807d167e23a457495e1021e1f841bf40cb95d2367a062c365017a161c2c6945b091a57aca17803709fa031405d80dd01c6032c06a40e3801a040a06ec00d047103560068b6f04d258440a58a2c81970004006905915a2100c17884c101861eac32c80cb01aa4ecc79780e504d2584406d878106520cf452b8f87148d036e00686592c2209a478240d5801a196407682cb025209ac57d8ab88197003432c811301da0b2c094826b15f63c12062c001001a00dc568849b0262542c26395b30bee1c2c37e87df0d3251a48dc40c181aa062205ec001001a01d4a2d80bd080a4d9c206844b001e08e45688bdb03c60304062865306150316ad985f718c24f9ca8040c1800241842c940bd80ea02f436e865507f20d941f384830e7e00f410889ff285e17da05ec075017a2e542c940bd800202f403a8589254257aca17950b03c60424ad940bd80ea42ac2c980ad801a059c00040ab801a000403a83ff0c9a146c2a181670b2502960068d02814728445098601141d01f65648ad300ce2a8a03cc00d04d101be006862680c33fa469640578f521cf406d4031804e01e2006c00d05a5004e2728030801b00340098da0808f306472980270ace469a009c013210a366c02b804707d6032c0308bf91fa235946ce847709ca1614841406180ae011c065815b1b3a000403e8b6f004e0fac23b84e50f71011e0008013210a032c01b800d014a11c403080a300de57ac0238e511ca6386c79482f11d6a1c740da90731cb210a4071846119964ea460c40478002016c9e68445008d01be00090851caa3a1ca17939b008e38b4214846101ce4ea46134061801a00dc065801300ae01bc34f806080df00049cd8d8080c342140308e590852011a030ce8b1d263964a178e310156479c3e640578026401c679405580aa2ab43088ac280ab17fc3048aaa808f000423893292326136c0238c88802700040658013051602cc0cf8055006e0034052847105e24a5c181806100ae09b2030c001051600dc23880a505e20c0c94b800d08a609b202ac001273601f40c0805c8027029406587a7001a004c2fe95eb00aa018400080cb006e029403e848f0aa601bc2c99061033e079400b80b3028e3ad4000847105864fc494c8b2680df000403e8037091e154c06580a5208604c47dd813723620b04161831927e2148a02ac06f002657ac2fe80a501961e9c00680550146015c0db95e30b26124421480ad1d2204b474e4055800201bc00980552bd6029406587a7001a01f45b7904308a651e405e8e911a623a746148e571c5e1e1c86489fd19be05cc50b8159038a38241e48a7c817b123421480ad8d4202ae61584611c6101be00995eb0bfa032c00680619d2a38cc74f8ea107d211f431f806108a61234a478c2c80c30004065800d00fa2dbc05180571d1a30b4272915124a1015e000906300b9015600080a5006e11c417840378002015c0d580ae8027000403e801311fa02bc00b800f091e00dc02a87831d4e149c2064055800200dc00980b3015e123c00c800f002e11c447e85f9014a032c3d3800d0b2605ec206942d00c211ac27e85ab160601540a384d902d6079c0f282790e163efc18d82b3087901560008013015e123c01b800f014a032c23888fd0bf2) (ReplayFast.packedGroup 6 0x57c163405980b2067207bc72b152101661699085088a0164247857b02f603dc3b8851d0a4a107400a86710c6a00ec07f8017071103de13d857b2006039c0008b2701ee059c69a40f794ee29f43428ea080b303dc169844504f63b042fd8059016103de32782d302fe0d9204cc0b1015e551c04c800d027e0ffa07ac06519e502b60d48139078a239438f8727062650b437d93e705ca514c06a851305ee38247068e0b16222c043d98b0e810b0574072406b82ba03d2032d003001702b400595b880b7027c5fc400b8006131402d81b702aa36846cd8d9d193e1394a5f856502b2013c032800b16b2192404f4065809e17f4090843b01060374573405b8cb201946cd8097005e056402d804f2076203c4368d8121aa02b4a5f4065810a2fe2005cbf9012e068c0058da303462fe4803801116b2367ca3c848d02f6123c90582ed20a209c42eb86290c4205ac77b92770b9a092476d880f100e202c43988130ff2458c3fb86f305e603dc5498a9f1486124c38a806b11de019407d8f4d215e134a07bc09704923b6c407880710261fe442491630fee049415780f714e60f2c0704125a1020ac43de8e5a81ef124c3798097055e01ac0928391071629ac0f08a1c80d700ac035800701ed049604b80fb10520f7c533812514f1002e80386af20063a540058e8c83571d2493b40d18076034209cc2d3010b368404b80850d763692042c1af010a04e4246842902ee42146cd819990461a02042c08519e506361a88ebe82eb51e4677413982ea04e4aa38099031a06aa09cc1751e4a02146d08003012e04e4026819901ba025c65b89eb1476382c3ae4175810a000c9d48139035605d404b8cb701ba06d40dc875d295e28ea0dcc4c50272128c29d8aee836b01344f541b1886a386a0d5c1a901b6026caa381ab012d05d6aa38175013106be0018d72835b025c1d589f0835732dc06e8a2c8353025c1268da0834b013c095807c8223092c5fc40f788360912055c62301b9029e01b811105e101de05380f723ce02aa028c57b00060554028876b00ee07020d0c3112ba1067e17382e501d5018e02780b0807f018c01f40d180c60342065c0630195037603180dc810302045b7412382462dba095c12b16dd06562288b6e806b00d45b7404f809e2dba085c15b0215021e043845483271eac291415782ae063a039c15b00e5043608680968313142c04b403380661b2a038c071012d06060c082d280370cc400d41878a420cd20c2d069012d0206027808082ef52345b7416180b6109a06cc0d9000638c207ac30f01c9022e0b0817702a603d2019c033011502ce2a4854f075a02ca085d25110223c0440581870216509a083c46b227a4572081c1070205060e00182d2820f000c083418183161dbc21c417f88d609f4247841d0ce903fe1ff817c8173284c7c38a048007000c04b40518b0e13cc913400381fe000c05c8051045d02e66d095eb01bd00069f08000801b003405c800082bf057c000408b8116000203bc00d00ed05f600681b90001021e04380008097012c000417b8e2200020abc157000105de00684b082e74f8c000416f801a54ea0b6c00d084905aeab9800082cf00342844165a66200020b1c00d205d05860068c0e82bb3d2c0004159a0c200020a7c00d1bc5052e0068dd082934f140004147801a52b20a2d2bf0001050e8c9800082832f6c0004137801a53fa098cb75000104b6280800082534ca40004125a82e0002090d4e90001047e7858000823b00349d6411195a20002084d05f000102d605a800080b301640004107801a0472081c00d1b8d03de0068c0881eb003465640eb801a0a4a073c00d07c5039600683e481c3003413240db801a099a06ac00d04dd0346006823c8197003411a404f809e0002059c0b3000102be0578000816302c400040c5835e0002055c00d1815029e0068bd080b7016c00040a3801a3562041c00d036101560068d2b17ca34cc696800b1a05000eaf58002807b003460340039b3e003424780ab0b1a029ca2d8239000650bc05180551c0e0004006848f01561634a2d8239000650bc0518af12792029c02a803d216e4ecc79f82e501820b9c3f087e70aa2003409e8171084a0994041932e818302ec0764055801a2dbc098848500a902ae000800d014e516c11c8003285e028c5b78d9f15e250b478b9507081a015400790610909029e000800d1b3e516c5b78cb70472000ca1780a3091e2bc40538bdb01620a4c1738f3f0e4e42dc2c6813100aa1aac0f740a780020034001942f01462bc4247800f00b2103479f8aed05ca0a4c90740a38002556c2fc80590161025e0068d568107003457d407f86322b3203ec185000101ee000800d01a100ee0008059040e02c2012c00d05ce0bac1f2402180f6578c679401180020f1405380b28007123c006800300760f04000800d28b6000c01d8f1f0a7a4ce479a95eb15a2099c006852716de3cac1b483750262542c11c85f700220084012806f82da069a012c00d090a015417e8aaa8043003404b4011801a290465b848500aa367a001c075000642ac010859301c601d400190ab0042164c03e80110fca05c4006803d13fe516c041826b15f63c1406a4011801a01d400190ab0042164c01e8409216e27fc03e80eb28b600949fb87e108d20d940a080d50ae209a4008932e804b)))) (q (q (ReplayFast.packedGroup 6 0x31c03f4059809e05040be816300b60202017c01100ba053c1d580590022021474a802f00d7013c0d9402f802201ac02e814f00de4b644078821100e056c01783a907560ec464f84ad022e021c01482a923f9021e008814f25b2203c410880702b600bc2568f93022e00a406b8005016e1bd403482c504323b8a042c06b00ba01bc7888011195101be00880011b5d01ae008806a8017002c719406b800638ca02ec03319e501660108bf880a7529c40588730cfa17f4a3c8d1f2c9611dca9188fe804b4944407886d0062009c253810b003d008604f813880231eac169801103520164124928d0042025c012809705a6004402c802100d602fc02e83b30f560224029406b812e1eac169801103520164124928d004201bc012c15d004a01ac07582a080df00043d582d30112016401080aa80cb092c04b405d814a092c5ef405980b20044088809680b3000400881a9071e00cc12487ab0136027404f800f00b229a419480b1225a0cca010c001004100ce000803280a729ec3e487af14f90046000801100670b4c010c00b035d0046000806f05a61eac0108011012a014c019805d071e1df437c834080bb0b4c02987ab0066025c593848d099a019415787c91481014e00082d30f560172008c06f01c20084037801100a6025c03283b30345019616987ab14f61ebc0198a7c80a7000403282d300061eac1ba8371010a3e7c77480f100a60b9c78e818701fe049a042c7ab0022021c1a0401180ca004400087ab0b260b4c0018b21011e1be47cf913f06ea0d7c0788b17098500463d5801080cb02143d580ad00ca0042056c0850f560424008408580021eac0428375015a04242c940ad80020b4c00187ab015a051c25183b31642281c53a8f9f038e27c2056c00105a6000c2628a8f14e21efc544408580021eac04280ab8b26023e0478a7d14f61ec453a408f811e2a843e58a9a811f1ecc3df8a98810b0194084402180de0b4c3d580e7010a0dac1898089011e00043d58593004102561318138811f1eac037811d0211021e043807880df023c0378a5a811f0b4c3d58089802200ce01980b3091d021e01980b308a901be3d787b50f7a296452b93eb14950196000815502ad01661b680e6800301640bc8000802b1bdc42540018002025c0328015076a039c218816704ad01b62f2814280b301b40378059076a0514ae883150342025c00081a929ba292a036c06f00b20ed40268f2500d901be0378089010e2804218805905a60ed40e281c7149629440ae858700d603945168313060e020c52b811b148d02264f68087800206a2037c06500db000403c4065800204e2030c1831ae50166169817700b1016e10583d9018d0166185848f0af6161c02780af00c6000c000813928fa01e400081a914aa052c0568a570c0a367a02bca5113da072c525405182025742016c06505a5001e01a80808003001c000832900b5001e003819c802f367c21d81b0800f001c02880970f560b4c00087771fd2004400b864d24ee09ec9178697015632dc1e94017800e015c1698051012e1eac80180010eee00b40be801700b201ac0b7818d0541016603d87ab1fd200448018b2702d644fc266819f026e0decae8818b00dd015e16987ab1fd2004480180010eee0b9c0128b27242251ca016c2d31fd21eac80180010eee00b2028c7ab05a6400c000877702ee018c7f4848d032e0494043802502dd00b604780250249001e16980010eee001c081814f0b0e01b4244400785a6000c000824b000e00540168fe9091a10a40cb80871c8a13ac3fb402d800e005412582d3000600b471980010eee0f842d692771b7d00b600380151d4209ec6cf4007800e03ea00ad08505a5001e33e824b05a6000c0008777000e00540168587091210a40b4805103024c340c5819b096e119c88c86dd0b3e16f43b2815f1e7d01461698003193100b6003820f19c500561698003000205dc2469085085251cc10794390111001e33e824b05a6400c000802d02a60254409880f10221fe440388351dd6001c00a804f00c605040be908502c600940bc8730802b0b4c08b806924b610a42488561055e0752000c2d3002a000c000857b070e0fbc07e9363235605240cd8059024204140b9816500a25302000c48f02b2018402b8167036e039c08c8003002a196427f8727000212340908011016205040688197010e556c0648163146503260648d9e81a3034453c8a7d14f628cc37380f726dd056608c82e7091a023e001812109e603fa02bc08f002a161c0ac87e90732015c070928c82b3005408c808f000605620afc2e909b605843e3415982da038437d8840823301640478015091a18ac0b6408f80c206dc00a8f251fd242140738167011e05dc02681bc811f027c2468003036e04840928099023201340d6406185a6023c80180608293000c2bd91ab0336294c0a4408f802a056404793b506c9023e1698159025e161c13d8059227e400c073801502fe067c39185c302da027c0af808e82ff0b4c0ac8097025e161c02c900301ce05ae24686310549056607d82d3200604bc2c380e70a6e0054092400183262c9c1d283a300021e7408f864d07fe153493b4125800612340088121164e02c4917819f0e4d03ee09782d30b0e400c69a406d885201b200ac2d3091e14741b280150ce204bc33b87710a52) (ReplayFast.packedGroup 6 0x129c012802b8046025c005903b1016001472c94091ca500960168005004a34cc0858e92804b025c352800a8047025c0e480df0015008600586590271002e005800500ba2fe403081990852067200ec19505a5006e7f882d28007000c0e840198306386a00bc1831c55004624882d2801f000c15840018002028a006c18300b5002e00280111b4a0b4c0068da1001600cc032800f0106367c0ba82d3001a36840058097294e203c4368065001e020c6cf821b0432085c4088835102a0fa4013801707fa4dac2538019088a360200cc2d3000600442d6815b0912033431d903503a21f9c3f087db01f22c7c58e83910a0a16747b0888311ba1a241b1401785a6000c2148067019a40d2007c18305a600cc04b94a7101e21b4013808d0036347c0ad800f002e1f1c6cf83fd26a21aac2d6804703563962007c00305a600cc04b94a7101e21b400d8d1f02b6204c42482b104e2204441a8807004e023400e8191016a003c00c80411fa601a42148113017a4d44729804709be00c43a484a5014253f401c816c803b000c0198d1f02b607440e685610ace02f40258e5280370b4c049800305a6025ca53881310920ac41388811106a1aac07a800305a6047c0c8815b03a215842b38489025a088c6ce400d8022060c0018da1001600cc04b8d171c3638cc0ad92511026204442488350392367c041824b05621aac13880d9023e09440c891f71c55002e000801103060b4c00690070015003600880970092009c0468da1000a0034928880b101e21cc403886d030a018421787210276007c86a81150b5a1bcc0128ecf113e22dc2db859b2726368c0718da4801b060c20781891a2e060c1698001012e092c210808d0346458c3fb8d2d1b3e1bcc0298054800b00046cd400385a6001400d80230272001400d8035009e0f6400e8005003600d40068029000e00ac000800500360074014800700c6082c00680210046013c0578141006a000c09e8037069603cc06a8f1d28ae0b6a017c01d005703047e39166805300d401440238002013c057803500c6000c05d8023041603fc09f80ef0053048c0d24021801a359200dc00d00ba025c1d580210036037410b800328f200a409c81a917f237d40488dfc8053000401d8217013e12345fc84290c5e009c77b817d00823f4c402880d21bd006e02e800d012e0eac00d402180ba003404b83ab007a00bc00dc0db013e0382006c01b001a037404b800500ba06dc1d3803d005e008402280288043004400d800d01ba0e9c04b82a5196e0ca400480050186000c01580211f0e181419e8a3d0ad60eda015c01b001a037404b80051e5600ac00d8097001a32dc06e805d07620ca40048005018619643b6848f14821f6c37893f314861ffc395890702690036008801b0652002400280c30bfa010c01f876d009a00a47c380210e2e0032026c01b008600f40178097000a01740db83a7008b0b2c1b787310376071424f8051034d0036a3c80091fe205ec1d3848d00ba025c1528005036e1c74176862b00f619d4ae88107034e07140df8731093e03a400640298052025a021c0110bfa017400d832900120014061803b01961c74165831500863e1c4f781c502e202e2021c01b0076032c18a800500ba27e40e28171142500fe04b80051e5600aa01ec2ad012d00bea6e8096805706a403c94dc8037001402e81b7003605c4015401b80c60b2c00d402b800200ac002803500c6000c02e81b72a9604ac00dc035003500ae0028035059e02ec0b88037034a03b2014c2af1461008604b82af147d006e0278141014e016200ac0730cc2509a004c0111b4900160008009005e000c02e81b7074e131402680150b0204cc00280c501510016000805d035e006c00a8bf90012327c864802f0b02001400183a7028e12b41d58e031ca2111403681290286135426b85ed11d5005600d8bf9035e017400a8c9f1e22367200ac1af000a006c02e80090002000c66c90c91ca200fc222806d0261001600d8bf90042001400080031c5100160008009004e367c041805d0042040c1d483ab0762000c0db801b048e493c407880710421d7465e8069000a01140698015005100866cf801b00ba0024010843b0056208c5e7402b80022fea010c05d0012025c0158021038a143403840218266043200dc05d012e0eac0104009809e002404c813880130004035804f015e0644017800300ba006c32c848d091e10a40cb8561007a015c18081470756010c037917f0b5a52fc0048e8b24ee1db4701406f8002004402e81470752016c9d5880b10fe38ac65e8e1b09ca01cca1384a9095e11dc3968547026a190c480405b800238a2021c00100ba06dc180815b0085015e5fc800100ba01ac00d848d085200f402b8003098a013c05781b70fee0abc1238a37141600ec09f80fe80af0004081808b06ce016a01ec001091a10a402e8057055a022c01e405b800201dc081403d8206518401e40578002000c1568146803706a40008003098a013c057806300364f0403c8a4f145a0abc0a3401b8022000402b8003098a013c057805d036e01e452789ed14ae051c0e28c030756280447788f1031e04f442c884d1492006c17c8a5906e6291a02bc04f015e018c017800300ba06dc02d8001021e131402e83a7035201e45238a4f028e0eac4f68057019e1f84a4c8cb480b7)) (q (ReplayFast.packedGroup 3 0x20ca00ac1910029004e1388012802b002c05740138012018a005c04f00130024005865902722fe400980170032025c005903b101e21b4013801b003e367404b800b2076202c12c80150009006e0118d80803301d400d40178036004c00c8075002d0066011801907d6002c32c813917f2001423b84e50299004e01180970016196409c8bf92076202c00281a300260064a9580168027008c04b800b2076202c00283e9005a34b40098d1e8037006c0108023012e002c002802517f240ec405803107d210bc015402597f2008c04b800b2076202c00280250063036400c805f002d009604b800b04b200141f487f722c6) (q (ReplayFast.packedGroup 2 0x4ae4017400380c2004c00a80010012003404b92b3102220d4409884900ba003c001861d0ac2367c00e8010801b0194000cbf90272002c004809917f200340008015001a040c02e812f0ac2056c00b92d8801b005402e812f0ac20034002815b294e005e7b68002801b003400a805d025e15840ad800322e2) (ReplayFast.packedGroup 1 0x302a2001c0008033000619a40024007806e002c004803507b202ec014807d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34256 : (runProg 6 (evenMask 217) (s34256,get4 s34256 0) p34256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h56 h72 h77 h82 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R (R Z4753 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,(R (R Z6958 u18 18) u82 82),Z1752,Z1752⟩,⟨Z2649,(R (R Z7705 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z188 u72 72),Z3666,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1167,(R (R Z4862 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z7161,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2808 56),Z7812,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3873,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z5458,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2330,Z7424,Z2330,Z2330⟩,(R u121 Z2977 121)⟩,⟨⟨Z711,Z4404,Z711,Z711⟩,⟨(R u27 Z1554 27),Z6824,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2469,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z2469,Z2469⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1012 u18 18),(R (R Z4774 u8 8) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1813 u103 103),Z7013,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2676,Z7742,Z2676,Z2676⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨(R u56 Z1205 56),(R (R Z4903 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2106 121),(R (R Z7209 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2861 56),(R (R Z7832 u44 44) u108 108),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z592,(R (R Z4004 u8 8) u72 72),Z592,Z592⟩,⟨(R (R Z1470 u13 13) u25 25),Z5735,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨Z2361,(R (R Z7461 u44 44) u108 108),Z2361,Z2361⟩,(R Z3100 u123 123)⟩,⟨⟨(R u77 Z753 77),Z4508,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1596 91),Z6846,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z88,Z3514,Z88,Z88⟩,⟨(R u21 Z1043 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1847,(R (R Z7068 u18 18) u82 82),Z1847,Z1847⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7766,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3775,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5022,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2163,Z7253,Z2163,Z2163⟩,(R u56 Z2877 56)⟩,⟨⟨(R u77 Z654 77),Z4112,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1515,(R (R Z6734 u18 18) u82 82),Z1515,Z1515⟩,⟨Z2401,Z7480,Z2401,Z2401⟩,(R u121 Z3144 121)⟩,⟨⟨Z784,Z4612,Z784,Z784⟩,⟨Z1636,Z6873,Z1636,Z1636⟩,⟨Z2573,Z7633,Z2573,Z2573⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z1137,(R (R Z4826 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1880 37),(R (R Z7121 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2758,Z7789,Z2758,Z2758⟩⟩,⟨⟨Z498,Z3829,Z498,Z498⟩,⟨(R u27 Z1374 27),Z5141,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2222 u123 123),(R (R Z7276 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2942 121)⟩,⟨⟨Z689,Z4304,Z689,Z689⟩,⟨Z1536,Z6790,Z1536,Z1536⟩,⟨Z2435,(R (R Z7512 u18 18) u82 82),Z2435,Z2435⟩,Z3193⟩,⟨⟨Z813,Z4708,Z813,Z813⟩,⟨Z1655,Z6935,Z1655,Z1655⟩,⟨(R Z2619 u59 59),(R (R Z7671 u44 44) u108 108),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R Z4758 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1761 u102 102),Z6976,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2654 56),(R (R Z7715 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3691,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1183,(R (R Z4869 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z7191,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2814 56),(R (R Z7820 u44 44) u108 108),(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z5491,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z7431,Z2341,Z2341⟩,(R u121 Z2981 121)⟩,⟨⟨Z715,Z4424,Z715,Z715⟩,⟨(R u27 Z1565 27),(R (R Z6832 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2476,(R (R Z7537 u18 18) u82 82),Z2476,Z2476⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1022,(R (R Z4781 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1818,(R (R Z7019 u44 44) u108 108),Z1818,Z1818⟩,⟨Z2683,(R (R Z7748 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3745,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1212,Z4937,Z1212,Z1212⟩,⟨Z2124,(R (R Z7214 u18 18) u82 82),Z2124,Z2124⟩,⟨(R u56 Z2865 56),Z7845,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z603,(R (R Z4020 u8 8) u72 72),Z603,Z603⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨Z2371,Z7467,Z2371,Z2371⟩,Z3105⟩,⟨⟨Z759,Z4524,Z759,Z759⟩,⟨Z1614,Z6852,Z1614,Z1614⟩,⟨(R u121 Z2532 121),(R (R Z7553 u18 18) u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4801 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1854,(R (R Z7085 u18 18) u82 82),Z1854,Z1854⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7771,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z466,Z3783,Z466,Z466⟩,⟨(R (R Z1331 u18 18) u25 25),Z5073,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R Z2167 u108 108),Z7257,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4168,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1519,Z6749,Z1519,Z1519⟩,⟨Z2411,Z7484,Z2411,Z2411⟩,Z3158⟩,⟨⟨Z793,Z4644,Z793,Z793⟩,⟨Z1643,(R (R Z6887 u18 18) u82 82),Z1643,Z1643⟩,⟨Z2584,Z7646,Z2584,Z2584⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3632,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4836 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z7130 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,Z7794,Z2771,Z2771⟩⟩,⟨⟨Z503,Z3839,Z503,Z503⟩,⟨(R u91 Z1381 91),Z5376,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),Z7290,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u77 Z699 77),Z4320,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1540,(R (R Z6796 u18 18) u82 82),Z1540,Z1540⟩,⟨Z2443,(R (R Z7518 u18 18) u82 82),Z2443,Z2443⟩,Z3197⟩,⟨⟨Z822,(R (R Z4733 u8 8) u72 72),Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6942,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,Z7676,Z2626,Z2626⟩,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4763 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,Z6993,Z1773,Z1773⟩,⟨(R u56 Z2660 56),Z7720,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3708,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R (R Z4876 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z7198,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2845,(R (R Z7824 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,⟨(R u91 Z1426 91),Z5498,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),Z7441,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3074 u59 59)⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨(R u27 Z1572 27),Z6836,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2483 u108 108),(R (R Z7541 u18 18) u82 82),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R (R Z4786 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1824,Z7025,Z1824,Z1824⟩,⟨Z2693,(R (R Z7752 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3750,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1222 u8 8),Z4953,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2138 u44 44),Z7238,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u56 Z2869 56)⟩,⟨⟨(R Z613 u108 108),(R (R Z4040 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1504,Z5800,Z1504,Z1504⟩,⟨(R Z2379 u102 102),(R (R Z7471 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u57 Z3116 57)⟩,⟨⟨Z768,Z4544,Z768,Z768⟩,⟨Z1623,(R (R Z6863 u44 44) u108 108),Z1623,Z1623⟩,⟨Z2553,(R (R Z7558 u18 18) u82 82),Z2553,Z2553⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1104 21),(R (R Z4806 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1863,(R (R Z7089 u18 18) u82 82),Z1863,Z1863⟩,⟨(R u101 Z2734 101),(R (R Z7776 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,⟨(R (R Z1354 u82 82) u89 89),Z5091,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7263,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z2923 57)⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨Z1528,(R (R Z6757 u44 44) u108 108),Z1528,Z1528⟩,⟨Z2420,(R (R Z7502 u18 18) u82 82),Z2420,Z2420⟩,Z3178⟩,⟨⟨(R Z801 u8 8),Z4668,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1647,Z6905,Z1647,Z1647⟩,⟨(R Z2591 u82 82),Z7651,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3283⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3641,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,(R (R Z4850 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1960 37),(R (R Z7145 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,(R (R Z7800 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z508,Z3859,Z508,Z508⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5403,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2310 101),(R (R Z7403 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u77 Z703 77),Z4348,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1544,(R (R Z6800 u18 18) u82 82),Z1544,Z1544⟩,⟨Z2450,(R (R Z7523 u18 18) u82 82),Z2450,Z2450⟩,Z3201⟩,⟨⟨(R Z827 u72 72),(R (R Z4740 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6948 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z7683,Z2639,Z2639⟩,(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z4768 u8 8) u72 72),Z995,Z995⟩,⟨Z1791,(R (R Z7002 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u56 Z2664 56),Z7733,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3716,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1199,(R (R Z4887 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2093 121),(R (R Z7205 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7828 u44 44) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z579,(R (R Z3988 u8 8) u72 72),Z579,Z579⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),Z7447,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3091⟩,⟨⟨Z742,Z4468,Z742,Z742⟩,⟨(R u91 Z1586 91),(R (R Z6841 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2487 u108 108),(R (R Z7545 u18 18) u82 82),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u82 82),(R (R Z4792 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1831,(R (R Z7039 u18 18) u82 82),Z1831,Z1831⟩,⟨(R Z2698 u120 120),Z7759,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,Z4964,Z1238,Z1238⟩,⟨Z2152,Z7244,Z2152,Z2152⟩,(R u56 Z2873 56)⟩,⟨⟨(R Z617 u108 108),Z4068,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1509,(R (R Z6717 u18 18) u82 82),Z1509,Z1509⟩,⟨Z2386,Z7475,Z2386,Z2386⟩,(R u121 Z3137 121)⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨Z1631,(R (R Z6867 u44 44) u108 108),Z1631,Z1631⟩,⟨(R Z2564 u18 18),(R (R Z7562 u18 18) u82 82),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R (R Z4811 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1868 u108 108),(R (R Z7093 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2753,(R (R Z7780 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z486,Z3816,Z486,Z486⟩,⟨(R (R Z1358 u82 82) u89 89),Z5100,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7272 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2932 121)⟩,⟨⟨Z685,Z4272,Z685,Z685⟩,⟨Z1532,Z6782,Z1532,Z1532⟩,⟨(R Z2430 u103 103),(R (R Z7506 u18 18) u82 82),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3186⟩,⟨⟨Z806,Z4688,Z806,Z806⟩,⟨Z1651,Z6911,Z1651,Z1651⟩,⟨Z2600,(R (R Z7667 u44 44) u108 108),Z2600,Z2600⟩,Z3294⟩⟩,⟨⟨⟨Z181,Z3651,Z181,Z181⟩,⟨(R u21 Z1160 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1970 37),(R (R Z7154 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7804,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3863,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z5432,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z7407 u18 18) u82 82),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u77 Z707 77),Z4368,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1548,(R (R Z6804 u18 18) u82 82),Z1548,Z1548⟩,⟨(R Z2458 u44 44),(R (R Z7528 u18 18) u82 82),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3205⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4748 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1733 u38 38),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u123 123),Z7693,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R (R Z4754 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1753,Z6971,Z1753,Z1753⟩,⟨Z2651,(R (R Z7712 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u72 72),Z3670,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1180,(R (R Z4863 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2011,Z7165,Z2011,Z2011⟩,⟨(R u56 Z2810 56),Z7813,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3874,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),Z5462,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2333,(R (R Z7427 u44 44) u108 108),Z2333,Z2333⟩,(R u121 Z2978 121)⟩,⟨⟨Z712,Z4412,Z712,Z712⟩,⟨(R u27 Z1558 27),Z6826,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2470,(R (R Z7533 u18 18) u82 82),Z2470,Z2470⟩,Z3210⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1014,(R (R Z4776 u8 8) u72 72),Z1014,Z1014⟩,⟨(R Z1814 u103 103),(R (R Z7016 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2677,Z7744,Z2677,Z2677⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3724,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1206,Z4906,Z1206,Z1206⟩,⟨Z2112,(R (R Z7210 u18 18) u82 82),Z2112,Z2112⟩,⟨(R u56 Z2862 56),Z7833,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z593,(R (R Z4008 u8 8) u72 72),Z593,Z593⟩,⟨(R u77 Z1476 77),Z5737,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2365,Z7462,Z2365,Z2365⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u77 Z754 77),Z4512,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u91 Z1597 91),Z6848,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1046 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1848,Z7071,Z1848,Z1848⟩,⟨(R u37 Z2712 37),Z7767,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,⟨(R (R Z1253 u72 72) u120 120),Z5042,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2164 u108 108),Z7254,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u56 Z2878 56)⟩,⟨⟨(R u77 Z656 77),Z4116,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1516,Z6738,Z1516,Z1516⟩,⟨Z2403,Z7481,Z2403,Z2403⟩,(R u121 Z3149 121)⟩,⟨⟨Z787,Z4616,Z787,Z787⟩,⟨Z1640,Z6874,Z1640,Z1640⟩,⟨Z2578,(R (R Z7636 u44 44) u108 108),Z2578,Z2578⟩,Z3276⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z1141,(R (R Z4827 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1885 37),Z7122,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2764 56),Z7790,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5184,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2276,(R (R Z7277 u44 44) u108 108),Z2276,Z2276⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z690,Z4308,Z690,Z690⟩,⟨Z1537,Z6792,Z1537,Z1537⟩,⟨Z2437,(R (R Z7513 u18 18) u82 82),Z2437,Z2437⟩,Z3194⟩,⟨⟨Z815,Z4724,Z815,Z815⟩,⟨Z1656,Z6936,Z1656,Z1656⟩,⟨Z2621,(R (R Z7672 u44 44) u108 108),Z2621,Z2621⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),(R (R Z4759 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1762,Z6977,Z1762,Z1762⟩,⟨Z2655,(R (R Z7716 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R Z193 u72 72),Z3692,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1184,(R (R Z4873 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7192,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 Z2815 56),(R (R Z7821 u44 44) u108 108),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3881,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z5492,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R (R Z7437 u44 44) u108 108),Z2342,Z2342⟩,(R u121 Z2982 121)⟩,⟨⟨Z716,Z4428,Z716,Z716⟩,⟨(R u27 Z1566 27),Z6833,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,(R (R Z7538 u18 18) u82 82),Z2477,Z2477⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z4783 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1819,(R (R Z7020 u44 44) u108 108),Z1819,Z1819⟩,⟨Z2687,(R (R Z7749 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R Z326 u5 5),Z3746,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u56 Z1214 56),Z4946,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2134,(R (R Z7231 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u56 Z2866 56),Z7846,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z605,(R (R Z4024 u8 8) u72 72),Z605,Z605⟩,⟨Z1501,Z5755,Z1501,Z1501⟩,⟨Z2374,(R (R Z7468 u44 44) u108 108),Z2374,Z2374⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z761 77),Z4528,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1620,Z6854,Z1620,Z1620⟩,⟨Z2537,(R (R Z7554 u18 18) u82 82),Z2537,Z2537⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1098 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1856,(R (R Z7086 u18 18) u82 82),Z1856,Z1856⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7772,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,⟨Z1345,Z5083,Z1345,Z1345⟩,⟨Z2168,(R (R Z7258 u44 44) u108 108),Z2168,Z2168⟩,(R u56 Z2884 56)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4180,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1520,(R (R Z6750 u18 18) u82 82),Z1520,Z1520⟩,⟨Z2414,Z7486,Z2414,Z2414⟩,Z3172⟩,⟨⟨Z796,Z4648,Z796,Z796⟩,⟨Z1644,(R (R Z6894 u44 44) u108 108),Z1644,Z1644⟩,⟨Z2588,Z7648,Z2588,Z2588⟩,Z3280⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3633,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1145 u85 85),(R (R Z4838 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),Z7133,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),(R (R Z7797 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,⟨(R u91 Z1387 91),Z5377,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R (R Z7400 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u77 Z700 77),Z4324,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1541,(R (R Z6797 u18 18) u82 82),Z1541,Z1541⟩,⟨Z2444,(R (R Z7519 u18 18) u82 82),Z2444,Z2444⟩,Z3198⟩,⟨⟨(R Z824 u72 72),(R (R Z4735 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6943,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,Z7678,Z2627,Z2627⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R Z4765 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,(R (R Z6994 u44 44) u108 108),Z1787,Z1787⟩,⟨Z2661,Z7721,Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3712,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2067 57),Z7199,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,(R (R Z7825 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z565,(R (R Z3976 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1427 91),Z5507,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),Z7442,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z729,Z4452,Z729,Z729⟩,⟨(R u91 Z1580 91),Z6837,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2484 u108 108),(R (R Z7542 u18 18) u82 82),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,(R (R Z4788 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1825,Z7029,Z1825,Z1825⟩,⟨(R Z2694 u120 120),(R (R Z7753 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3752,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1228,Z4955,Z1228,Z1228⟩,⟨(R Z2140 u44 44),Z7239,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u56 Z2870 56)⟩,⟨⟨(R Z614 u108 108),(R (R Z4044 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1505,Z5805,Z1505,Z1505⟩,⟨(R Z2380 u102 102),(R (R Z7472 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u57 Z3118 57)⟩,⟨⟨Z770,Z4548,Z770,Z770⟩,⟨Z1626,(R (R Z6864 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2558,(R (R Z7559 u18 18) u82 82),Z2558,Z2558⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1105 21),(R (R Z4807 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1865 u108 108),(R (R Z7090 u18 18) u82 82),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z480,Z3810,Z480,Z480⟩,⟨(R (R Z1355 u82 82) u89 89),Z5092,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7264,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u57 Z2926 57)⟩,⟨⟨Z682,Z4252,Z682,Z682⟩,⟨Z1529,Z6758,Z1529,Z1529⟩,⟨Z2421,(R (R Z7503 u18 18) u82 82),Z2421,Z2421⟩,Z3179⟩,⟨⟨(R Z802 u8 8),Z4672,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1648,Z6906,Z1648,Z1648⟩,⟨(R Z2592 u82 82),(R (R Z7653 u44 44) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3642,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1151 21),(R (R Z4851 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1961 37),Z7146,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,(R (R Z7801 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u77 Z704 77),Z4352,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1545,(R (R Z6801 u18 18) u82 82),Z1545,Z1545⟩,⟨Z2451,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z2451,Z2451⟩,Z3202⟩,⟨⟨(R Z828 u72 72),(R (R Z4741 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6949 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2641 u123 123),Z7685,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R (R Z4769 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1799,Z7007,Z1799,Z1799⟩,⟨(R u56 Z2665 56),(R (R Z7734 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3718,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1200 u85 85),(R (R Z4888 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z7206 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7829 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z582,(R (R Z3992 u8 8) u72 72),Z582,Z582⟩,⟨Z1446,Z5661,Z1446,Z1446⟩,⟨Z2356,Z7449,Z2356,Z2356⟩,Z3093⟩,⟨⟨(R Z747 u13 13),Z4472,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u91 Z1590 91),Z6842,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1039 u82 82),(R (R Z4793 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1834,(R (R Z7046 u44 44) u108 108),Z1834,Z1834⟩,⟨(R Z2699 u120 120),Z7763,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3758,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1249 u120 120),Z4985,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2160,Z7246,Z2160,Z2160⟩,(R u56 Z2874 56)⟩,⟨⟨(R u77 Z645 77),Z4080,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1511,(R (R Z6724 u44 44) u108 108),Z1511,Z1511⟩,⟨Z2388,Z7476,Z2388,Z2388⟩,(R u121 Z3138 121)⟩,⟨⟨Z780,Z4588,Z780,Z780⟩,⟨Z1632,(R (R Z6868 u44 44) u108 108),Z1632,Z1632⟩,⟨(R Z2567 u18 18),(R (R Z7564 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1115,(R (R Z4812 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1869 u108 108),(R (R Z7094 u18 18) u82 82),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2754 56),(R (R Z7781 u44 44) u108 108),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z488,Z3823,Z488,Z488⟩,⟨(R u27 Z1363 27),Z5115,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7273 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2933 121)⟩,⟨⟨Z686,Z4280,Z686,Z686⟩,⟨Z1533,(R (R Z6786 u44 44) u108 108),Z1533,Z1533⟩,⟨(R Z2432 u103 103),(R (R Z7507 u18 18) u82 82),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3187⟩,⟨⟨Z807,Z4692,Z807,Z807⟩,⟨Z1652,Z6913,Z1652,Z1652⟩,⟨Z2606,(R (R Z7668 u44 44) u108 108),Z2606,Z2606⟩,Z3296⟩⟩,⟨⟨⟨Z182,Z3661,Z182,Z182⟩,⟨(R u21 Z1162 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1971 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7807,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3864,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5441,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z7408 u18 18) u82 82),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z708,Z4372,Z708,Z708⟩,⟨Z1549,(R (R Z6805 u18 18) u82 82),Z1549,Z1549⟩,⟨Z2463,(R (R Z7529 u18 18) u82 82),Z2463,Z2463⟩,Z3206⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4749 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1734 u38 38),(R (R Z6953 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2646 u123 123),Z7696,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z4755 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1759 u102 102),Z6972,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2652 56),(R (R Z7713 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3689,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1181,(R (R Z4865 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u56 Z2028 56),Z7168,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 Z2811 56),(R (R Z7818 u44 44) u108 108),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3875,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),Z5474,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,Z7429,Z2335,Z2335⟩,(R u121 Z2979 121)⟩,⟨⟨Z713,Z4416,Z713,Z713⟩,⟨(R u27 Z1559 27),Z6827,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R (R Z7534 u18 18) u82 82),Z2471,Z2471⟩,Z3211⟩⟩,⟨⟨⟨Z35,Z3420,Z35,Z35⟩,⟨(R Z1015 u18 18),(R (R Z4777 u8 8) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1815,(R (R Z7017 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2681,Z7745,Z2681,Z2681⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3742,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u56 Z1208 56),Z4912,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2117,(R (R Z7212 u18 18) u82 82),Z2117,Z2117⟩,⟨(R u56 Z2863 56),Z7836,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z596,(R (R Z4012 u8 8) u72 72),Z596,Z596⟩,⟨(R u77 Z1483 77),Z5744,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2367,Z7463,Z2367,Z2367⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z755,Z4516,Z755,Z755⟩,⟨(R u91 Z1598 91),(R (R Z6849 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4799 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1850,(R (R Z7083 u18 18) u82 82),Z1850,Z1850⟩,⟨(R u37 Z2714 37),Z7768,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z460,Z3778,Z460,Z460⟩,⟨(R (R Z1329 u18 18) u25 25),Z5044,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R Z2165 u108 108),Z7255,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u77 Z660 77),Z4132,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1517,(R (R Z6741 u44 44) u108 108),Z1517,Z1517⟩,⟨Z2404,Z7482,Z2404,Z2404⟩,(R u121 Z3150 121)⟩,⟨⟨Z789,Z4620,Z789,Z789⟩,⟨Z1641,Z6878,Z1641,Z1641⟩,⟨Z2579,Z7643,Z2579,Z2579⟩,Z3277⟩⟩,⟨⟨⟨Z149,Z3619,Z149,Z149⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4831 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7124,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2766 56),Z7791,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z501,Z3833,Z501,Z501⟩,⟨(R u91 Z1379 91),Z5367,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z7279,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2946⟩,⟨⟨Z691,Z4312,Z691,Z691⟩,⟨Z1538,(R (R Z6794 u18 18) u82 82),Z1538,Z1538⟩,⟨Z2438,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z2438,Z2438⟩,Z3195⟩,⟨⟨Z816,Z4728,Z816,Z816⟩,⟨Z1657,(R (R Z6939 u44 44) u108 108),Z1657,Z1657⟩,⟨Z2623,Z7674,Z2623,Z2623⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),(R (R Z4761 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1763 u102 102),Z6979,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2658 56),(R (R Z7717 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨Z1193,(R (R Z4874 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z7195 u44 44) u108 108),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2819,(R (R Z7822 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z557 91),Z3882,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z5493,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z7438,Z2345,Z2345⟩,Z2998⟩,⟨⟨Z717,Z4432,Z717,Z717⟩,⟨(R u27 Z1570 27),Z6834,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2481,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),Z2481,Z2481⟩,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z4784 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1821,(R (R Z7021 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2688,(R (R Z7750 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z343,Z3747,Z343,Z343⟩,⟨(R u56 Z1216 56),Z4947,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2135,Z7232,Z2135,Z2135⟩,⟨(R u56 Z2867 56),Z7848,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z608,(R (R Z4028 u8 8) u72 72),Z608,Z608⟩,⟨Z1502,Z5776,Z1502,Z1502⟩,⟨(R Z2376 u102 102),(R (R Z7469 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u77 Z764 77),Z4532,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1621,(R (R Z6856 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2541,(R (R Z7555 u18 18) u82 82),Z2541,Z2541⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1099 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1857,(R (R Z7087 u18 18) u82 82),Z1857,Z1857⟩,⟨(R u101 Z2729 101),Z7773,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,⟨Z1349,Z5085,Z1349,Z1349⟩,⟨(R Z2169 u108 108),Z7259,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4184,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1524,Z6752,Z1524,Z1524⟩,⟨Z2415,Z7488,Z2415,Z2415⟩,Z3173⟩,⟨⟨(R Z798 u8 8),Z4652,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1645,Z6902,Z1645,Z1645⟩,⟨(R Z2589 u82 82),Z7649,(R Z2589 u82 82),(R Z2589 u82 82)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3635,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4842 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z7135,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2784,(R (R Z7798 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,⟨(R u91 Z1388 91),Z5379,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R Z7401 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u77 Z701 77),Z4328,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨Z1542,(R (R Z6798 u18 18) u82 82),Z1542,Z1542⟩,⟨Z2445,(R (R Z7520 u18 18) u82 82),Z2445,Z2445⟩,Z3199⟩,⟨⟨(R Z825 u72 72),(R (R Z4736 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6945,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2630,Z7680,Z2630,Z2630⟩,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z4766 u8 8) u72 72),Z985,Z985⟩,⟨Z1788,Z6995,Z1788,Z1788⟩,⟨Z2662,Z7723,Z2662,Z2662⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3713,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4884 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2070 57),Z7201,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2850,(R (R Z7826 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z570,(R (R Z3980 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1428 91),Z5587,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),Z7445,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z732,Z4460,Z732,Z732⟩,⟨(R u91 Z1584 91),Z6839,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2485,(R (R Z7543 u18 18) u82 82),Z2485,Z2485⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3472,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u82 82),(R (R Z4789 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1828,Z7031,Z1828,Z1828⟩,⟨(R Z2695 u120 120),Z7755,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3754,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1229,Z4960,Z1229,Z1229⟩,⟨Z2148,(R (R Z7241 u44 44) u108 108),Z2148,Z2148⟩,(R u56 Z2871 56)⟩,⟨⟨(R Z615 u108 108),(R (R Z4048 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1507,Z5851,Z1507,Z1507⟩,⟨(R Z2381 u102 102),(R (R Z7473 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z3132 121)⟩,⟨⟨Z775,Z4552,Z775,Z775⟩,⟨Z1628,(R (R Z6865 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2562,(R (R Z7560 u18 18) u82 82),Z2562,Z2562⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1109,(R (R Z4808 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1866 u108 108),(R (R Z7091 u18 18) u82 82),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z7778 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z481,Z3811,Z481,Z481⟩,⟨(R Z1356 u89 89),Z5093,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2207,(R (R Z7265 u44 44) u108 108),Z2207,Z2207⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z683,Z4264,Z683,Z683⟩,⟨Z1530,Z6762,Z1530,Z1530⟩,⟨Z2427,(R (R Z7504 u18 18) u82 82),Z2427,Z2427⟩,Z3180⟩,⟨⟨(R Z803 u8 8),Z4676,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1649,Z6907,Z1649,Z1649⟩,⟨(R Z2593 u82 82),(R (R Z7660 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3291⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,⟨(R u21 Z1152 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1962 37),(R (R Z7152 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7802 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨(R u27 Z1395 27),Z5409,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R (R Z7405 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u77 Z705 77),Z4360,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1546,(R (R Z6802 u18 18) u82 82),Z1546,Z1546⟩,⟨Z2455,(R (R Z7525 u18 18) u82 82),Z2455,Z2455⟩,Z3203⟩,⟨⟨(R Z829 u72 72),(R (R Z4742 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1712,(R (R Z6950 u18 18) u82 82),Z1712,Z1712⟩,⟨(R Z2642 u123 123),(R (R Z7690 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R (R Z4772 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1811,Z7008,Z1811,Z1811⟩,⟨(R u56 Z2666 56),Z7737,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3719,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1201,(R (R Z4891 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2100 121),(R (R Z7207 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7830 u44 44) u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3996 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,Z5715,Z1447,Z1447⟩,⟨Z2358,Z7450,Z2358,Z2358⟩,Z3096⟩,⟨⟨(R u77 Z751 77),Z4488,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1591 91),Z6844,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,(R (R Z4794 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1837,Z7050,Z1837,Z1837⟩,⟨Z2700,Z7764,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5003,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2161,(R (R Z7250 u44 44) u108 108),Z2161,Z2161⟩,(R u56 Z2875 56)⟩,⟨⟨(R u77 Z647 77),Z4096,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1512,Z6725,Z1512,Z1512⟩,⟨Z2389,Z7477,Z2389,Z2389⟩,(R u121 Z3142 121)⟩,⟨⟨Z781,Z4596,Z781,Z781⟩,⟨Z1634,Z6870,Z1634,Z1634⟩,⟨Z2568,(R (R Z7565 u18 18) u82 82),Z2568,Z2568⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z4815 u8 8) u72 72),Z1135,Z1135⟩,⟨(R Z1870 u108 108),Z7108,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2755 56),Z7784,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z496,Z3826,Z496,Z496⟩,⟨(R u27 Z1364 27),Z5125,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7274 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨Z687,Z4292,Z687,Z687⟩,⟨Z1534,Z6787,Z1534,Z1534⟩,⟨(R Z2433 u103 103),(R (R Z7509 u18 18) u82 82),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3188⟩,⟨⟨Z809,Z4700,Z809,Z809⟩,⟨Z1653,Z6916,Z1653,Z1653⟩,⟨Z2613,(R (R Z7669 u44 44) u108 108),Z2613,Z2613⟩,Z3297⟩⟩,⟨⟨⟨Z183,Z3663,Z183,Z183⟩,⟨(R u21 Z1163 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1972 37),(R (R Z7156 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z7810,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),Z3866,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z7409 u18 18) u82 82),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z709,Z4380,Z709,Z709⟩,⟨Z1550,(R (R Z6822 u44 44) u108 108),Z1550,Z1550⟩,⟨Z2464,(R (R Z7530 u18 18) u82 82),Z2464,Z2464⟩,Z3207⟩,⟨⟨(R u65 Z872 65),(R (R Z4750 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1735 u38 38),(R (R Z6956 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,(R (R Z7698 u44 44) u108 108),Z2647,Z2647⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R (R Z4757 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u102 102),(R (R Z6975 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 Z2653 56),(R (R Z7714 u44 44) u108 108),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z191,Z3690,Z191,Z191⟩,⟨Z1182,(R (R Z4866 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7188 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2813 56),(R (R Z7819 u44 44) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z5479,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2336,Z7430,Z2336,Z2336⟩,(R u121 Z2980 121)⟩,⟨⟨Z714,Z4420,Z714,Z714⟩,⟨(R u27 Z1560 27),Z6829,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2475,(R (R Z7535 u18 18) u82 82),Z2475,Z2475⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,(R (R Z4779 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1817 u103 103),(R (R Z7018 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2682,Z7746,Z2682,Z2682⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3743,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u56 Z1210 56),Z4928,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2122,(R (R Z7213 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u56 Z2864 56),Z7838,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z602,(R (R Z4016 u8 8) u72 72),Z602,Z602⟩,⟨(R (R Z1495 u85 85) u89 89),Z5750,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2368,Z7465,Z2368,Z2368⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨Z1606,Z6850,Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R (R Z7552 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1851,(R (R Z7084 u18 18) u82 82),Z1851,Z1851⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7769 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z463,Z3780,Z463,Z463⟩,⟨(R Z1330 u25 25),Z5048,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2166 u108 108),Z7256,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u56 Z2880 56)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4148,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1518,Z6745,Z1518,Z1518⟩,⟨Z2406,Z7483,Z2406,Z2406⟩,Z3155⟩,⟨⟨Z790,Z4632,Z790,Z790⟩,⟨Z1642,Z6880,Z1642,Z1642⟩,⟨Z2581,(R (R Z7645 u44 44) u108 108),Z2581,Z2581⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4835 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),Z7126,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2768 56),Z7792,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z502,Z3835,Z502,Z502⟩,⟨(R u91 Z1380 91),Z5373,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),Z7284,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u77 Z698 77),Z4316,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1539,(R (R Z6795 u18 18) u82 82),Z1539,Z1539⟩,⟨Z2439,(R (R Z7516 u18 18) u82 82),Z2439,Z2439⟩,Z3196⟩,⟨⟨Z819,Z4732,Z819,Z819⟩,⟨Z1658,Z6940,Z1658,Z1658⟩,⟨Z2624,Z7675,Z2624,Z2624⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R (R Z4762 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z6986,Z1765,Z1765⟩,⟨(R u56 Z2659 56),Z7719,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3707,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1194,(R (R Z4875 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7196,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2824,(R (R Z7823 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),Z3883,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z5497,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z7440,Z2348,Z2348⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z723,Z4444,Z723,Z723⟩,⟨(R u27 Z1571 27),Z6835,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2482 u108 108),(R (R Z7540 u18 18) u82 82),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,(R (R Z4785 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1822,Z7023,Z1822,Z1822⟩,⟨Z2689,(R (R Z7751 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3749,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u56 Z1219 56),Z4952,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2136,Z7235,Z2136,Z2136⟩,⟨(R u56 Z2868 56),Z7849,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z612,(R (R Z4032 u8 8) u72 72),Z612,Z612⟩,⟨Z1503,Z5780,Z1503,Z1503⟩,⟨(R Z2377 u102 102),(R (R Z7470 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 Z765 77),Z4536,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1622,Z6859,Z1622,Z1622⟩,⟨Z2547,(R (R Z7556 u18 18) u82 82),Z2547,Z2547⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1103 21),(R (R Z4804 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1860,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z1860,Z1860⟩,⟨(R u101 Z2732 101),Z7774,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3787,Z475,Z475⟩,⟨Z1352,Z5088,Z1352,Z1352⟩,⟨Z2170,Z7260,Z2170,Z2170⟩,(R u57 Z2916 57)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4196,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1527,Z6753,Z1527,Z1527⟩,⟨Z2418,(R (R Z7501 u18 18) u82 82),Z2418,Z2418⟩,Z3174⟩,⟨⟨(R Z799 u8 8),Z4664,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1646,(R (R Z6903 u18 18) u82 82),Z1646,Z1646⟩,⟨(R Z2590 u82 82),Z7650,(R Z2590 u82 82),(R Z2590 u82 82)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨Z165,Z3637,Z165,Z165⟩,⟨(R Z1147 u82 82),(R (R Z4847 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1959 37),(R (R Z7138 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2786,(R (R Z7799 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,⟨(R u91 Z1390 91),Z5384,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R (R Z7402 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u77 Z702 77),Z4344,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1543,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z1543,Z1543⟩,⟨Z2449,(R (R Z7522 u18 18) u82 82),Z2449,Z2449⟩,Z3200⟩,⟨⟨Z826,(R (R Z4738 u8 8) u72 72),Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6947 u18 18) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,Z7682,Z2632,Z2632⟩,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z4767 u8 8) u72 72),Z989,Z989⟩,⟨Z1789,Z6997,Z1789,Z1789⟩,⟨Z2663,Z7727,Z2663,Z2663⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3715,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2076 57),(R (R Z7203 u18 18) u82 82),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7827 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z576,(R (R Z3984 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1429 91),Z5596,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),(R (R Z7446 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3089⟩,⟨⟨Z733,Z4464,Z733,Z733⟩,⟨(R u91 Z1585 91),Z6840,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2486 u108 108),(R (R Z7544 u18 18) u82 82),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3475,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u82 82),(R (R Z4790 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1830,Z7032,Z1830,Z1830⟩,⟨(R Z2696 u120 120),Z7756,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1232,Z4963,Z1232,Z1232⟩,⟨Z2150,Z7242,Z2150,Z2150⟩,(R u56 Z2872 56)⟩,⟨⟨(R Z616 u108 108),Z4060,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,⟨Z2382,Z7474,Z2382,Z2382⟩,(R u121 Z3136 121)⟩,⟨⟨Z777,Z4564,Z777,Z777⟩,⟨Z1630,(R (R Z6866 u44 44) u108 108),Z1630,Z1630⟩,⟨(R Z2563 u18 18),(R (R Z7561 u18 18) u82 82),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,(R (R Z4810 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1867,(R (R Z7092 u18 18) u82 82),Z1867,Z1867⟩,⟨(R Z2748 u85 85),(R (R Z7779 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z485,Z3813,Z485,Z485⟩,⟨(R (R Z1357 u82 82) u89 89),Z5095,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2214,Z7270,Z2214,Z2214⟩,(R u121 Z2931 121)⟩,⟨⟨Z684,Z4268,Z684,Z684⟩,⟨Z1531,(R (R Z6779 u18 18) u82 82),Z1531,Z1531⟩,⟨(R Z2429 u103 103),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3181⟩,⟨⟨Z804,Z4684,Z804,Z804⟩,⟨Z1650,(R (R Z6910 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2594,Z7665,Z2594,Z2594⟩,Z3293⟩⟩,⟨⟨⟨Z176,Z3645,Z176,Z176⟩,⟨Z1158,(R (R Z4854 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R (R Z7153 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7803,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z511,Z3862,Z511,Z511⟩,⟨(R u27 Z1396 27),Z5431,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R (R Z7406 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u77 Z706 77),Z4364,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1547,(R (R Z6803 u18 18) u82 82),Z1547,Z1547⟩,⟨(R Z2456 u44 44),(R (R Z7526 u18 18) u82 82),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3204⟩,⟨⟨Z830,(R (R Z4744 u8 8) u72 72),Z830,Z830⟩,⟨Z1726,(R (R Z6951 u18 18) u82 82),Z1726,Z1726⟩,⟨(R Z2644 u123 123),Z7691,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u18 18),(R (R Z4773 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1812 u103 103),(R (R Z7009 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2675,(R (R Z7741 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3721,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1202,(R (R Z4902 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2860 56),(R (R Z7831 u44 44) u108 108),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4000 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1449 21),Z5716,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2359,(R (R Z7454 u44 44) u108 108),Z2359,Z2359⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u77 Z752 77),Z4504,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1592 91),Z6845,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3257⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3512,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1041 u82 82),(R (R Z4796 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1845,Z7051,Z1845,Z1845⟩,⟨(R u37 Z2703 37),Z7765,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3763,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5006,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2162,Z7251,Z2162,Z2162⟩,(R u56 Z2876 56)⟩,⟨⟨(R u77 Z648 77),Z4104,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1513,Z6728,Z1513,Z1513⟩,⟨Z2392,Z7478,Z2392,Z2392⟩,(R u121 Z3143 121)⟩,⟨⟨Z783,Z4604,Z783,Z783⟩,⟨Z1635,Z6871,Z1635,Z1635⟩,⟨Z2570,(R (R Z7566 u18 18) u82 82),Z2570,Z2570⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R Z4817 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z7110,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2757 56),Z7788,(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨Z497,Z3828,Z497,Z497⟩,⟨(R u27 Z1371 27),Z5136,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7275 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2940 121)⟩,⟨⟨Z688,Z4296,Z688,Z688⟩,⟨Z1535,Z6789,Z1535,Z1535⟩,⟨(R Z2434 u103 103),(R (R Z7510 u18 18) u82 82),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3192⟩,⟨⟨Z810,Z4704,Z810,Z810⟩,⟨Z1654,(R (R Z6932 u18 18) u82 82),Z1654,Z1654⟩,⟨(R Z2616 u59 59),(R (R Z7670 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3300⟩⟩,⟨⟨⟨Z187,Z3665,Z187,Z187⟩,⟨(R u21 Z1164 21),(R (R Z4859 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),Z7159,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2807 56),Z7811,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),Z5452,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R (R Z7410 u18 18) u82 82),Z2329,Z2329⟩,(R u121 Z2976 121)⟩,⟨⟨Z710,Z4388,Z710,Z710⟩,⟨Z1552,Z6823,Z1552,Z1552⟩,⟨Z2465,(R (R Z7531 u18 18) u82 82),Z2465,Z2465⟩,Z3208⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4752 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R Z1737 u38 38),(R (R Z6957 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2648 56),Z7700,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34256 ok34256)
