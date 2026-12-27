import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s24354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001419) (lf 57349) (lf 57349)) (node (lf 11879653541) (lf 846751500763291656) (lf 11879653541) (lf 11879653541)) (node (lf 21744091140) (lf 9445471634152094990350) (lf 21744091140) (lf 21744091140)) (lf 16980549845)) (node (node (lf 95118293049477) (lf 1135043458626453624) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 792718204798894106) (lf 16040452263) (lf 16040452263)) (node (lf 16846119067) (lf 8191201135623248773156) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 136352327729216) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 1112518865231642718) (lf 2023615) (lf 2023615)) (lf 1108016365720846502) (lf 3162395)) (node (node (lf 10625756967207516225564) (lf 9150395804158429397038) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 9445804897225986129928) (lf 106115557073053) (lf 106115557073053)) (lf 140203907735787) (lf 3195229))) (node (node (node (lf 1597603) (lf 1144021519011135528) (lf 1597603) (lf 1597603)) (node (lf 128655344124076) (lf 806229005090111500) (lf 128655344124076) (lf 128655344124076)) (node (lf 778319) (lf 6493974574551758274586) (lf 778319) (lf 778319)) (lf 8658034745)) (node (node (lf 927837191354310790) (lf 131951865233436) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62126769446953) (lf 846775146974248992) (lf 62126769446953) (lf 62126769446953)) (node (lf 105785658228184424395685918) (lf 9445795912016963928112) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889590897)) (node (node (lf 4093878299) (lf 139652339056726) (lf 4093878299) (lf 4093878299)) (node (lf 12953526453) (lf 6936606350433440595976) (lf 12953526453) (lf 12953526453)) (lf 16711753897) (lf 3408169)) (node (node (lf 1008911880453062808) (lf 9298185936127558189114) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 8781343810401557757964) (lf 4228341791) (lf 4228341791)) (lf 13577380161132323242032) (lf 3178861))) (node (node (node (lf 1006706695) (lf 1008913531800387648) (lf 1006706695) (lf 1006706695)) (node (lf 11879686285) (lf 1071955127001006092) (lf 11879686285) (lf 11879686285)) (node (lf 16107962574) (lf 8191201130125690634266) (lf 16107962574) (lf 16107962574)) (lf 17114816731)) (node (node (lf 954862087519223940) (lf 139649252048936) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466419) (lf 999889283538378788) (lf 1466419) (lf 1466419)) (lf 6510338081) (lf 141304358772929)) (node (node (lf 846764701413228684) (lf 1008922874964869144) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107355) (lf 6936669400828223897608) (lf 12685107355) (lf 12685107355)) (lf 2056427) (lf 3440955)) (node (node (lf 99517145063587) (lf 1135043458961997944) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 8191147079233580695564) (lf 35738356162593) (lf 35738356162593)) (lf 16175177905) (lf 3473779))) (node (node (node (lf 1188972293469052934) (lf 131955624009840) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304812884109) (lf 806241099852414990) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967255) (lf 8781442900588476366880) (lf 8120967255) (lf 8120967255)) (lf 139104664527037)) (node (node (lf 2214797321) (lf 13423198254) (lf 2214797321) (lf 2214797321)) (node (lf 12685058213) (lf 1071955129416925232) (lf 12685058213) (lf 12685058213)) (lf 7315693605) (lf 3211529)) (node (node (lf 122606352326799) (lf 9297942731852075089960) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919687708) (lf 8781388844198808289288) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 132507057823917) (lf 3162439)) (node (node (lf 11745435815) (lf 1112466082901360648) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 6493947546356924235790) (lf 141300197728417) (lf 141300197728417)) (lf 2056371) (lf 3441023)))) (node (node (node (node (lf 155655) (lf 15302418532) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 1062924286098300936) (lf 12416589993) (lf 12416589993)) (node (lf 1646729) (lf 8781442890692871716878) (lf 1646729) (lf 1646729)) (lf 16443416757)) (node (node (lf 94568470126724) (lf 98966247473176) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403384938639) (lf 1062947928685772826) (lf 131403384938639) (lf 131403384938639)) (node (lf 191321466421276) (lf 8707863092075386617892) (lf 191321466421276) (lf 191321466421276)) (lf 9445881518900173848766)) (node (node (lf 120409073901723) (lf 15302459492) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 1153057309192093790) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 16175128745) (lf 3440925)) (node (node (lf 106113677910173) (lf 9297996778346138517550) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 6493893502061884063756) (lf 139100905971885) (lf 139100905971885)) (lf 140203773485231) (lf 3342685))) (node (node (node (lf 2483101701) (lf 1135014320024813612) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 720652914179440652) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989263) (lf 8781370839695903424538) (lf 6375989263) (lf 6375989263)) (lf 17249018041)) (node (node (lf 1728659) (lf 117658348077086) (lf 1728659) (lf 1728659)) (node (lf 11216124835161333661736) (lf 1062947929088426016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 140202833862815) (lf 9445732868219250393148) (lf 140202833862815) (lf 140202833862815)) (lf 70926889525313)) (node (node (lf 4093878285) (lf 126459138850916) (lf 4093878285) (lf 4093878285)) (node (lf 12953526441) (lf 9445363544462503018504) (lf 12953526441) (lf 12953526441)) (lf 1117019166727536808) (lf 3211569)) (node (node (lf 1368227) (lf 9371981922920320254016) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 6936696424625011425292) (lf 8523341855) (lf 8523341855)) (lf 141303419363565) (lf 3309933))) (node (node (node (lf 319495) (lf 1116999922857476160) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 1153019920293822476) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 8707863086577828479002) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 10268893331) (lf 105564659515436) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 1071946878650048548) (lf 417811) (lf 417811)) (lf 8657838113) (lf 141303956119745)) (node (node (lf 18144022421519) (lf 6641602571436743295004) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845856923) (lf 9445426594857286320136) (lf 16845856923) (lf 16845856923)) (lf 68727060930661) (lf 3309885)) (node (node (lf 125906229469349) (lf 1117015867118256224) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 8191201122429109239820) (lf 70922862469153) (lf 70922862469153)) (lf 17248952497) (lf 3375481))) (node (node (node (lf 900803497552822404) (lf 1117015865977405536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 1062947927880466446) (lf 61026049777679) (lf 61026049777679)) (node (lf 189124053827670) (lf 8781496943784004911136) (lf 189124053827670) (lf 189124053827670)) (lf 1153060609606910140)) (node (node (lf 88520954929289) (lf 131953073193006) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 1062952873400696883) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 130307497681061) (lf 3178765)) (node (node (lf 122608365592731) (lf 7084387486198430908456) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187765) (lf 8707655911099364409352) (lf 106115557187765) (lf 106115557187765)) (lf 1135039063399415980) (lf 3342663)) (node (node (lf 15503581351) (lf 1112467182413004808) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 9445426598155821203470) (lf 141300197630113) (lf 141300197630113)) (lf 9224480056518695862450) (lf 3309953)))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (node (lf 11745468579) (lf 1071931485487259656) (lf 11745468579) (lf 11745468579)) (node (lf 1486246157188972554) (lf 8781496933888400261134) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1040503)) (node (node (lf 9961593105863866925062) (lf 131951596797976) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 806234503990509600) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826911) (lf 9445795905419894161444) (lf 1826911) (lf 1826911)) (lf 70927023841393)) (node (node (lf 981886983818403986) (lf 16913072252) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 1153051258992459884) (lf 3825639449) (lf 3825639449)) (lf 16175112393) (lf 3178785)) (node (node (lf 123708011454623) (lf 9150620984139798331438) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 8781289767206029213708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9372026984762365821102) (lf 3277151))) (node (node (node (lf 303109) (lf 1026927929504596020) (lf 303109) (lf 303109)) (node (lf 59927477755949) (lf 1112485874379390988) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695887) (lf 8191093043734633545754) (lf 1695887) (lf 1695887)) (lf 8389615723)) (node (node (lf 12147990681) (lf 95668786282536) (lf 12147990681) (lf 12147990681)) (node (lf 132503030833321) (lf 1112519960582537248) (lf 132503030833321) (lf 132503030833321)) (node (lf 9371954918371161194654) (lf 8781713150650979549278) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926620958785)) (node (node (lf 103914654638235) (lf 139654083887216) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 6493893499862860808200) (lf 16711622825) (lf 16711622825)) (lf 7449976939) (lf 3375413)) (node (node (lf 55528357404707) (lf 9372062987713613070400) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 9445453618654073847820) (lf 17114341567) (lf 17114341567)) (lf 1974511) (lf 3244399))) (node (node (node (lf 10134610055) (lf 123158725681248) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 720654009127665678) (lf 103915728511141) (lf 103915728511141)) (node (lf 712787) (lf 6936714450018637217824) (lf 712787) (lf 712787)) (lf 8658067517)) (node (node (lf 10671546515) (lf 123156845821996) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 846773490995847216) (lf 1466515) (lf 1466515)) (lf 17248821409) (lf 9482770504547611443392)) (node (node (lf 86441664369572614550798358) (lf 9371756723147742019612) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311931) (lf 8191075019440519381000) (lf 68723839311931) (lf 68723839311931)) (lf 13429788193594314408036) (lf 3522881)) (node (node (lf 8412526040113757855906) (lf 9372081028500401651824) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 8707863078881247084556) (lf 106115691421857) (lf 106115691421857)) (lf 2007267) (lf 3473785))) (node (node (node (lf 106507) (lf 1117018065000661092) (lf 106507) (lf 106507)) (node (lf 11879702671) (lf 1152999578522771470) (lf 11879702671) (lf 11879702671)) (node (lf 745555) (lf 9445732852826087604256) (lf 745555) (lf 745555)) (lf 70927023825007)) (node (node (lf 101715631349897) (lf 138550545711156) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 1071960072789655603) (lf 1515687) (lf 1515687)) (lf 134706081079461) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 9298023796645367906344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 8707709954294892953608) (lf 103916399665325) (lf 103916399665325)) (lf 69826572574823) (lf 3260747)) (node (node (lf 10920724719606218145828) (lf 720650715156185096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595480224) (lf 8191075022739054264334) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121131061) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 878307490923020316) (lf 1335431) (lf 1335431)) (node (lf 15772115117) (lf 639588116323221516) (lf 15772115117) (lf 15772115117)) (node (lf 1794243) (lf 9445732842930482954254) (lf 1794243) (lf 1794243)) (lf 2089207)) (node (node (lf 95668115988614) (lf 105563585773596) (lf 95668115988614) (lf 95668115988614)) (node (lf 62126769446959) (lf 806241101060374560) (lf 62126769446959) (lf 62126769446959)) (node (lf 69825364418591) (lf 9445579739234849751088) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808609)) (node (node (lf 33537319477275) (lf 16107864176) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 5682227753418909384712) (lf 8120705081) (lf 8120705081)) (lf 15369576617) (lf 3178789)) (node (node (lf 864779649745649816) (lf 9371810779537410097204) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 6493947545257412608012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129856946225) (lf 3391845))) (node (node (node (lf 1155205) (lf 1144021519816441908) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 1112511163147206668) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079625) (lf 8191147086930162090010) (lf 16175079625) (lf 16175079625)) (lf 16980599019)) (node (node (lf 810733705035399300) (lf 14228455464) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1080961229026328744) (lf 806241101328810020) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 794719) (lf 141304359002337)) (node (node (lf 10805813389) (lf 954857689203441688) (lf 10805813389) (lf 10805813389)) (node (lf 11585104751533025091634) (lf 8781289765007005958152) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1941739) (lf 3408183)) (node (node (lf 88255274378863047984037892) (lf 138552693817468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8707601870102859120652) (lf 12819226783) (lf 12819226783)) (lf 17248952557) (lf 3441009))) (node (node (node (lf 9740061028098481635332) (lf 139651400097918) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 738668407637180430) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254830145746) (lf 9445471644047699640352) (lf 135254830145746) (lf 135254830145746)) (lf 141304224768189)) (node (node (lf 14429642887) (lf 139649520484396) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447589) (lf 999897535378866224) (lf 103916265447589) (lf 103916265447589)) (lf 7181492323) (lf 3252619)) (node (node (lf 122606352326811) (lf 8412679154799943008286) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977629) (lf 6493992579054663139336) (lf 35738221977629) (lf 35738221977629)) (lf 13429788193594314358828) (lf 3227973)) (node (node (lf 8412526040113757855876) (lf 135805524607027) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 9445795892225754628108) (lf 106115557171377) (lf 106115557171377)) (lf 2023651) (lf 3391869))) (node (node (node (lf 1206980094170578948) (lf 1144040762276560998) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 105015240155279) (lf 1112477079225761818) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967070931) (lf 6936768495413189017636) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634616894)) (node (node (lf 85232590831888008332066826) (lf 14228652096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 1153024870713393212) (lf 1466535) (lf 1466535)) (lf 7449927719) (lf 3244303)) (node (node (lf 18144022470681) (lf 1008922876307046444) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 8781650052977196253192) (lf 139100906021021) (lf 139100906021021)) (lf 69826438324271) (lf 3195219)) (node (node (lf 11879653543) (lf 792708304630841352) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 6936714440123032567822) (lf 1859779) (lf 1859779)) (lf 16712114405) (lf 13087752250))))) (node (node (node (node (node (lf 90117) (lf 14362894422) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 846775145363636232) (lf 101716168319113) (lf 101716168319113)) (node (lf 179227241136206) (lf 6936768483318561112078) (lf 179227241136206) (lf 179227241136206)) (lf 16980549813)) (node (node (lf 10470137988) (lf 1144050657881211000) (lf 10470137988) (lf 10470137988)) (node (lf 12819226767) (lf 1112485875318915098) (lf 12819226767) (lf 12819226767)) (node (lf 1126021967331868826) (lf 8707709969688055742500) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9445881521099734106334)) (node (node (lf 120407194837147) (lf 138551351017536) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 1071978764487606323) (lf 1368215) (lf 1368215)) (lf 15504023753) (lf 3195163)) (node (node (lf 10625756967207516225560) (lf 9297969756748374245422) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472877) (lf 5682236762817187397644) (lf 139101174472877) (lf 139101174472877)) (lf 140203907735783) (lf 3244381))) (node (node (node (lf 873787397950718084) (lf 878307491996762156) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344107682) (lf 1112473779751305228) (lf 128655344107682) (lf 128655344107682)) (node (lf 909391) (lf 6936696432321592819738) (lf 909391) (lf 909391)) (lf 13872528070710259515448)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 846764698862321696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 140202833862875) (lf 9445804919216218685488) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590881)) (node (node (lf 33537319477261) (lf 136354475212896) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 8190984947447971807240) (lf 12416622761) (lf 12416622761)) (lf 1117024664420122824) (lf 3457321)) (node (node (lf 11208532131) (lf 1080973874617516096) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 9445426597056309575692) (lf 8523341883) (lf 8523341883)) (lf 1657395039200722992) (lf 3195245))) (node (node (node (lf 73735) (lf 1026927930309902400) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 1071933685114978316) (lf 15906250925) (lf 15906250925)) (node (lf 16107962568) (lf 8707709964190497603610) (lf 16107962568) (lf 16107962568)) (lf 17114816699)) (node (node (lf 954862087519273092) (lf 95669054717996) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 434227) (lf 999897534573559844) (lf 434227) (lf 434227)) (lf 1056865) (lf 141304224751841)) (node (node (lf 1302559) (lf 1080980469002928152) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 8191047997842755108872) (lf 16845873339) (lf 16845873339)) (lf 1941613) (lf 3506491)) (node (node (lf 99517413531813) (lf 1144052857240010876) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 8707655913298387664908) (lf 35738221944865) (lf 35738221944865)) (lf 2105585) (lf 3506547))) (node (node (node (lf 1188972293469052932) (lf 138552693776508) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8707709976289488437388) (lf 846754799298174990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272537) (lf 9445525687243228184608) (lf 6510272537) (lf 6510272537)) (lf 1153060609606975724)) (node (node (lf 3825410057) (lf 14228504622) (lf 3825410057) (lf 3825410057)) (node (lf 134702859460773) (lf 1153018270220443696) (lf 134702859460773) (lf 134702859460773)) (lf 13134604257418382426148) (lf 3227913)) (node (node (lf 87421577519247) (lf 6862999535715749363752) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 9445471630853560107016) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 139104396091565) (lf 3211591)) (node (node (lf 15503532199) (lf 639585917299965960) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 6936669404126758780942) (lf 106115288670369) (lf 106115288670369)) (lf 1859795) (lf 3473791)))) (node (node (node (node (lf 286727) (lf 15436636262) (lf 286727) (lf 286727)) (node (lf 11879653513) (lf 1062947927477813256) (lf 11879653513) (lf 11879653513)) (node (lf 745551) (lf 9445525677347623534606) (lf 745551) (lf 745551)) (lf 9298276040562678857908)) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1062934182441615386) (lf 131404458745999) (lf 131404458745999)) (node (lf 1567320846489042972) (lf 8781650068370359042084) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 9408965512754617893054)) (node (node (lf 837756402579759250) (lf 15436677222) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 1071986461069115443) (lf 1515577) (lf 1515577)) (lf 16711999689) (lf 3490077)) (node (node (lf 123705863954589) (lf 8486367060699206123566) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 6936615359831718608908) (lf 139100905971869) (lf 139100905971869)) (lf 140203773255855) (lf 3162463))) (node (node (node (lf 73733) (lf 878307492533633076) (lf 73733) (lf 73733)) (node (lf 26941055082509) (lf 1112477078286237708) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731087) (lf 9445453626350655242266) (lf 7449731087) (lf 7449731087)) (lf 1153058410315284664)) (node (node (lf 10403111059) (lf 123155906297886) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 1112518861070893088) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202699612319) (lf 8781713131959281877052) (lf 140202699612319) (lf 140202699612319)) (lf 70926889394241)) (node (node (lf 10478020867438799962124) (lf 139653278580836) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953526425) (lf 5682236760618164142088) (lf 12953526425) (lf 12953526425)) (lf 1117024664419893416) (lf 3260721)) (node (node (lf 1859747) (lf 9150666030031676768320) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 8191075021639542636556) (lf 12953575611) (lf 12953575611)) (lf 16175194349) (lf 3342701))) (node (node (node (lf 9597689991) (lf 1135014321366990912) (lf 9597689991) (lf 9597689991)) (node (lf 12684992653) (lf 1152998479011700748) (lf 12684992653) (lf 12684992653)) (node (lf 14698569875) (lf 9445732849527552720922) (lf 14698569875) (lf 14698569875)) (lf 8389615725)) (node (node (lf 10671562903) (lf 13423181868) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 1071955128611618852) (lf 1482931) (lf 1482931)) (lf 17248821471) (lf 9482770506747171700960)) (node (node (lf 52229017165839) (lf 6862963500321660567580) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 6051252706886319079432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129722662957) (lf 3350935)) (node (node (lf 125905424130181) (lf 9298240000213807661152) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 8707709956493916209164) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 111830139851395718072385586) (lf 3408249))) (node (node (node (lf 900812293645844612) (lf 1135030264486920288) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61027123585039) (lf 1062927585371848718) (lf 61027123585039) (lf 61027123585039)) (node (lf 189122443132952) (lf 9445579730438756728864) (lf 189122443132952) (lf 189122443132952)) (lf 1139548161054703804)) (node (node (lf 10805780617) (lf 102266661453876) (lf 10805780617) (lf 10805780617)) (node (lf 93696104730989123072213014) (lf 1062952878165819452) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16443613413) (lf 3195149)) (node (node (lf 122606218043535) (lf 9297996775047603634216) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 8781442887394336833544) (lf 106115557187757) (lf 106115557187757)) (lf 1135037413930598572) (lf 3162443)) (node (node (lf 8486285992611741450374) (lf 693629112828510216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 6051252710184853962766) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007157) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 12550791341) (lf 1071955126732570632) (lf 12550791341) (lf 12550791341)) (node (lf 1695939) (lf 9445579720543152078862) (lf 1695939) (lf 1695939)) (lf 974951)) (node (node (lf 9961593105864873598986) (lf 136349643374616) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62125695688749) (lf 738678307805233184) (lf 62125695688749) (lf 62125695688749)) (node (lf 69825498701911) (lf 8191201142220318539824) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841377)) (node (node (lf 981886983952621714) (lf 17047289982) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 1153057310131617900) (lf 8120639541) (lf 8120639541)) (lf 16175112361) (lf 3211553)) (node (node (lf 123705863938201) (lf 9298194936729743179822) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 9445372553860781031436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9372022478413690945710) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1035935128759353396) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 846775145632071692) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 8707601877799440515098) (lf 16040845519) (lf 16040845519)) (lf 8389615675)) (node (node (lf 14295474329) (lf 98967321215016) (lf 14295474329) (lf 14295474329)) (node (lf 132504104607917) (lf 1153009474127421472) (lf 132504104607917) (lf 132504104607917)) (node (lf 9371954918371161129118) (lf 9445795937305731367006) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926084087873)) (node (node (lf 10537361549) (lf 138555109113976) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 6936615357632695353352) (lf 16711622809) (lf 16711622809)) (lf 7315742819) (lf 3391797)) (node (node (lf 55528357437477) (lf 9372081002112122585152) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 6493992581253686394892) (lf 12819325103) (lf 12819325103)) (lf 16175194289) (lf 3260783))) (node (node (node (lf 11208351879) (lf 131954818703472) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 806232303759261710) (lf 97318390243469) (lf 97318390243469)) (node (lf 778327) (lf 8191093047033168429088) (lf 778327) (lf 778327)) (lf 8389566573)) (node (node (lf 14429642899) (lf 131952938975276) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 846775148047990832) (lf 1482805) (lf 1482805)) (lf 140752589668512) (lf 9482761497348356702400)) (node (node (lf 88521357615255) (lf 9297996768450533867548) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 8707583853505326350344) (lf 68723570860085) (lf 68723570860085)) (lf 13429734148749317144620) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 135800423866400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 8781650055176219508748) (lf 106115691323553) (lf 106115691323553)) (lf 2007251) (lf 3539321))) (node (node (node (lf 122891) (lf 1135032463510175844) (lf 122891) (lf 122891)) (node (lf 16040468655) (lf 1153019920428040206) (lf 16040468655) (lf 16040468655)) (node (lf 1007707) (lf 8781713116566119088160) (lf 1007707) (lf 1007707)) (lf 70927023726687)) (node (node (lf 828750302635278472) (lf 105565599039546) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515671) (lf 1071960077420576828) (lf 1515671) (lf 1515671)) (lf 1099008066820260004) (lf 3326221)) (node (node (lf 8191210140627843072142) (lf 9371810772940340330536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 8781496930589865377800) (lf 139100906021045) (lf 139100906021045)) (lf 62129856897071) (lf 3293515)) (node (node (lf 10920724715757726105608) (lf 1112477078017802248) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9445602264933327044768) (lf 8707583856803861233678) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389566565) (lf 13087637548)))) (node (node (node (node (lf 1597575) (lf 116558701756427) (lf 1597575) (lf 1597575)) (node (lf 15772115119) (lf 806222408020246540) (lf 15772115119) (lf 15772115119)) (node (lf 1925315) (lf 8781713106670514438158) (lf 1925315) (lf 1925315)) (lf 2023655)) (node (node (lf 113260302033030) (lf 13423050780) (lf 113260302033030) (lf 113260302033030)) (node (lf 35737416605737) (lf 792721503333777440) (lf 35737416605737) (lf 35737416605737)) (node (lf 105785658228184424664186958) (lf 8707863098672456384560) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808577)) (node (node (lf 2214830107) (lf 16644735096) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 5903588682303826657288) (lf 3825541145) (lf 3825541145)) (lf 16712081609) (lf 3227941)) (node (node (lf 1008894837821505688) (lf 9298185932829023305780) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 6936669403027247153164) (lf 4362592315) (lf 4362592315)) (lf 70926084202545) (lf 3457381))) (node (node (node (lf 11074117765) (lf 878307492936286266) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 1062947927746248716) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429406408) (lf 8707655920994969059354) (lf 131956429406408) (lf 131956429406408)) (lf 16980599003)) (node (node (lf 954848893111255172) (lf 131952670539816) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1080969475564880044) (lf 792723702357032996) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8657838175) (lf 141304358969569)) (node (node (lf 12684894365) (lf 9150395792063801491480) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665754) (lf 5903651732698609958920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943843) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 1117024662405972080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8781388846397831544844) (lf 17114325167) (lf 17114325167)) (lf 1974509) (lf 3457393))) (node (node (node (lf 1188963496369373188) (lf 117661972848726) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103915460010125) (lf 806234502782550030) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 6936768493214165762080) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067180221)) (node (node (lf 7895918115861830975622) (lf 98967723868206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090997) (lf 1112511165563125808) (lf 12685090997) (lf 12685090997)) (lf 15504023779) (lf 3326211)) (node (node (lf 88521357582479) (lf 6641611585233067819048) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 6936714436824497684488) (lf 68723839311925) (lf 68723839311925)) (lf 139104127639781) (lf 3260741)) (node (node (lf 3154452519) (lf 630578718045208584) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 9445804899425009385484) (lf 106115557171361) (lf 106115557171361)) (lf 2023635) (lf 3416479))) (node (node (node (lf 1206988890263601156) (lf 1117024662070427760) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458762415) (lf 738675004706947098) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846151899) (lf 8191147092427720228900) (lf 16846151899) (lf 16846151899)) (lf 141304358985967)) (node (node (lf 85232590957989897477251082) (lf 123158187999296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 1153024867290767420) (lf 1466519) (lf 1466519)) (lf 13208400242012121219110) (lf 3260687)) (node (node (lf 35736342732825) (lf 1117009267364134956) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 9445732839631948070920) (lf 106115557138605) (lf 106115557138605)) (lf 69826438291503) (lf 3211609)) (node (node (lf 11342766217) (lf 806241099449761800) (lf 11342766217) (lf 11342766217)) (node (lf 2654308) (lf 8191093037137563779086) (lf 2654308) (lf 2654308)) (lf 16712114389) (lf 13087801408))))) (node (node (node (node (node (lf 155653) (lf 15033171979) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 1112492471180820488) (lf 12416524453) (lf 12416524453)) (node (lf 179226167328774) (lf 8191147080333092323342) (lf 179226167328774) (lf 179226167328774)) (lf 16443547861)) (node (node (lf 11543879812) (lf 1144052856904466556) (lf 11543879812) (lf 11543879812)) (node (lf 16040583343) (lf 846761396367941658) (lf 16040583343) (lf 16040583343)) (node (lf 8389353501) (lf 8781496945983028166692) (lf 8389353501) (lf 8389353501)) (lf 9445881521099734106302)) (node (node (lf 120409073885339) (lf 139650862661696) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023591) (lf 1071978769118249054) (lf 2023591) (lf 2023591)) (lf 15504023721) (lf 3277083)) (node (node (lf 10625756967207516209176) (lf 7084387489496965791790) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 5903597691702104670220) (lf 139101174472861) (lf 139101174472861)) (lf 140203907735759) (lf 3277149))) (node (node (node (lf 1089541) (lf 1026927928967725100) (lf 1089541) (lf 1089541)) (node (lf 128655344124066) (lf 720652909616037900) (lf 128655344124066) (lf 128655344124066)) (node (lf 647183) (lf 8191075029336124031002) (lf 647183) (lf 647183)) (lf 17249018101)) (node (node (lf 1237139) (lf 138548935098396) (lf 1237139) (lf 1237139)) (node (lf 11216124826914795126824) (lf 1112492472791433248) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123710025195679) (lf 8707863105269526151228) (lf 123710025195679) (lf 123710025195679)) (lf 70926889590849)) (node (node (lf 2214830093) (lf 138553498501216) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 8707493781512778776584) (lf 12416622745) (lf 12416622745)) (lf 1117024664420122792) (lf 3522857)) (node (node (lf 1351843) (lf 1135017070146060352) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 6051252709085342334988) (lf 4228243487) (lf 4228243487)) (lf 1657395039200706608) (lf 3244397))) (node (node (node (lf 122887) (lf 1035935129564659776) (lf 122887) (lf 122887)) (node (lf 12684992677) (lf 1112519959240359948) (lf 12684992677) (lf 12684992677)) (node (lf 1522266157846519826) (lf 8781496940485470027802) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 16846119099)) (node (node (lf 2080579607) (lf 98967589650476) (lf 2080579607) (lf 2080579607)) (node (lf 483379) (lf 1112511164757819428) (lf 483379) (lf 483379)) (lf 794657) (lf 141304224751809)) (node (node (lf 18144022454287) (lf 1117009266021957656) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 8707556831907562078216) (lf 138001394393243) (lf 138001394393243)) (lf 68726792478821) (lf 3522875)) (node (node (lf 95119098552453) (lf 1008923978503028822) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567473) (lf 8781442889593360089100) (lf 70922862567473) (lf 70922862567473)) (lf 17248952497) (lf 3539315))) (node (node (node (lf 110512261111943) (lf 1144031966183538774) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 846775145766289422) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 8191201133424225517600) (lf 8120885273) (lf 8120885273)) (lf 9445872513900345131196)) (node (node (lf 10805780631) (lf 123156980039726) (lf 10805780631) (lf 10805780631)) (node (lf 16443220149) (lf 999902477677985843) (lf 16443220149) (lf 16443220149)) (lf 15906676963) (lf 3260681)) (node (node (lf 105014032031887) (lf 7084360464600666636328) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714816837451367415836) (lf 6936768480020026228744) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1135039063399416036) (lf 3227975)) (node (node (lf 11745419427) (lf 806222407751811080) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 8707556835206096961550) (lf 141300197695665) (lf 141300197695665)) (lf 1859763) (lf 3539327)))) (node (node (node (node (lf 9518673074317735018500) (lf 16107724912) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12416524425) (lf 1062924286836965384) (lf 12416524425) (lf 12416524425)) (node (lf 876623) (lf 8191201123528620867598) (lf 876623) (lf 876623)) (lf 2023543)) (node (node (lf 9961448981879698046982) (lf 14228324376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 1071941381091909658) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 191323345469468) (lf 9445732855025110859812) (lf 191323345469468) (lf 191323345469468)) (lf 2105473)) (node (node (lf 981871590655615122) (lf 16107765872) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 1071986465699643500) (lf 4362543157) (lf 4362543157)) (lf 15503794345) (lf 3440927)) (node (node (lf 106113677910169) (lf 9298023799943902789678) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 8190993956846249820172) (lf 139100905906333) (lf 139100905906333)) (lf 9372026984762366017742) (lf 3211615))) (node (node (node (lf 2483134469) (lf 109964250480692) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 806234502648332300) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827023) (lf 6493992588950267789338) (lf 1827023) (lf 1827023)) (lf 2056315)) (node (node (lf 10537345171) (lf 139648580960286) (lf 10537345171) (lf 10537345171)) (node (lf 132503030849705) (lf 1071944679626792992) (lf 132503030849705) (lf 132503030849705)) (node (lf 9371954918371161194702) (lf 9445795918614033694780) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926621089889)) (node (node (lf 10805813403) (lf 136355548954736) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 5903597689503081414664) (lf 16711688377) (lf 16711688377)) (lf 1117024664285675688) (lf 3309873)) (node (node (lf 1351717) (lf 9298239982621621616704) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 8707583855704349605900) (lf 12953575599) (lf 12953575599)) (lf 132507192107185) (lf 3162479))) (node (node (node (lf 10134560903) (lf 1144021520621748288) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 1153057303689166860) (lf 15906349229) (lf 15906349229)) (node (lf 16376307922) (lf 8781713113267584204826) (lf 16376307922) (lf 16376307922)) (lf 8658067565)) (node (node (lf 10268893319) (lf 14228488236) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 1153019921904435236) (lf 1532083) (lf 1532083)) (lf 15101321377) (lf 9482770506747171700928)) (node (node (lf 52228882915343) (lf 6641611578635998052380) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 6493974564656153624584) (lf 1548349) (lf 1548349)) (lf 68727060930605) (lf 3375425)) (node (node (lf 125906229502117) (lf 9298276037806919712880) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241696) (lf 8781496932788888633356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023669) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 1144037463741677664) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702695) (lf 1112518859862933518) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 8707863089876363362336) (lf 1794139) (lf 1794139)) (lf 1153060609204256956)) (node (node (lf 12416458905) (lf 105565196386356) (lf 12416458905) (lf 12416458905)) (node (lf 1515699) (lf 1062952874139287612) (lf 1515699) (lf 1515699)) (lf 15906676901) (lf 3244301)) (node (node (lf 122608365592719) (lf 8486367057400671240232) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 9445525674049088651272) (lf 106115557187741) (lf 106115557187741)) (lf 1135039063399366828) (lf 3195211)) (node (node (lf 1384489) (lf 720650710592782344) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 6493974567954688507918) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8389599349) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 1116999920173121560) (lf 1597573) (lf 1597573)) (node (lf 15772016813) (lf 1112519958971924488) (lf 15772016813) (lf 15772016813)) (node (lf 1794255) (lf 8707863079980758712334) (lf 1794255) (lf 1794255)) (lf 974935)) (node (node (lf 81605370723245044522893318) (lf 92369446043676) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622121) (lf 1112479278651703328) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690001951) (lf 8707709976285125509168) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841345)) (node (node (lf 1286173) (lf 14363033686) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1153052358504087662) (lf 4362543145) (lf 4362543145)) (lf 16711983305) (lf 3277089)) (node (node (lf 123708011454621) (lf 9298276001523035996206) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 5903651734897633214476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1974385) (lf 3342687))) (node (node (node (lf 1122437) (lf 1080971125033140276) (lf 1122437) (lf 1122437)) (node (lf 33538124849165) (lf 1112492471449255948) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972559) (lf 8781388854094412939290) (lf 14966972559) (lf 14966972559)) (lf 8523833403)) (node (node (lf 14295670937) (lf 102265856147496) (lf 14295670937) (lf 14295670937)) (node (lf 864788446912544936) (lf 1153057305031344160) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9371954918370892693662) (lf 9445804952201567518828) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 116061638510497148122693696)) (node (node (lf 12684861595) (lf 139654620758136) (lf 12684861595) (lf 12684861595)) (node (lf 9150449853405299277976) (lf 8190993954647226564616) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040960235) (lf 3473717)) (node (node (lf 55528894308389) (lf 131955624050800) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 6936714439023520940044) (lf 12819325087) (lf 12819325087)) (lf 17248952559) (lf 3285391))) (node (node (node (lf 747680011046158471) (lf 136352865214584) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304007577765) (lf 720654013691068430) (lf 130304007577765) (lf 130304007577765)) (node (lf 712727) (lf 8707601881097975398432) (lf 712727) (lf 712727)) (lf 8389500989)) (node (node (lf 10671546503) (lf 136350985551916) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 1112492473865175088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6913040483) (lf 3162371)) (node (node (lf 88521357615247) (lf 954868684588318748) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 8781370829800298774536) (lf 68723570860077) (lf 68723570860077)) (lf 13429788193594314407980) (lf 3178821)) (node (node (lf 8412526037914533249156) (lf 135801497608240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 9445732841830971326476) (lf 141300197744817) (lf 141300197744817)) (lf 2007219) (lf 3187075))) (node (node (node (lf 221195) (lf 1144039662764933220) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 720660606197432346) (lf 97318524477583) (lf 97318524477583)) (node (lf 745499) (lf 9445795903220870905888) (lf 745499) (lf 745499)) (lf 70927023726655)) (node (node (lf 17044376608787) (lf 138550948364346) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023609) (lf 1112519962461585468) (lf 2023609) (lf 2023609)) (lf 1892455) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 6862999537914772619308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399599773) (lf 9445579717244617195528) (lf 103916399599773) (lf 103916399599773)) (lf 69826572574767) (lf 3342667)) (node (node (lf 92919941079177) (lf 806234502379896840) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602263833815416992) (lf 8781370833098833657870) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8389566517) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 1144021518340046878) (lf 1335443) (lf 1335443)) (node (lf 102266259734690) (lf 639588120886624268) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925339) (lf 9445804900524521013262) (lf 1925339) (lf 1925339)) (lf 2023639)) (node (node (lf 113261375774854) (lf 14228357148) (lf 113261375774854) (lf 113261375774854)) (node (lf 62125695672361) (lf 1112485875721568288) (lf 62125695672361) (lf 62125695672361)) (node (lf 105784551419033653416149022) (lf 8781650074967428808752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023743041)) (node (node (lf 33537051025421) (lf 123159664394326) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 6051162634893771505672) (lf 8120639529) (lf 8120639529)) (lf 16712081577) (lf 3309861)) (node (node (lf 1008911880453079196) (lf 9150449853951027707962) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 8191048000041778364428) (lf 4362592303) (lf 4362592303)) (lf 70926084186161) (lf 3408231))) (node (node (node (lf 1351813) (lf 1144021520219095098) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 1112518859728715788) (lf 11879686309) (lf 11879686309)) (node (lf 15034073288) (lf 8781442897289941483546) (lf 15034073288) (lf 15034073288)) (lf 16980598971)) (node (node (lf 954862087519273106) (lf 136350717116456) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1080969475564880040) (lf 846766893926080548) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6510338081) (lf 141304358969537)) (node (node (lf 103914654638221) (lf 1135017067461705752) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819341499) (lf 6051225685288554807304) (lf 12819341499) (lf 12819341499)) (lf 1958123) (lf 3522871)) (node (node (lf 88255274414894044227608580) (lf 1135039060915486832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 9445471633052583362572) (lf 17114325151) (lf 17114325151)) (lf 16175177905) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 123159530176523) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884133) (lf 1112479277443743758) (lf 130304812884133) (lf 130304812884133)) (node (lf 135254360342678) (lf 8191147090228696973344) (lf 135254360342678) (lf 135254360342678)) (lf 141304224719037)) (node (node (lf 1253401) (lf 102266258800686) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 1062947930162167856) (lf 12416622757) (lf 12416622757)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 122606352326807) (lf 7084333443002902364200) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311901) (lf 8191093033839028895752) (lf 68723839311901) (lf 68723839311901)) (lf 139104127639725) (lf 3293509)) (node (node (lf 6912548903) (lf 806221308240166920) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 5903651735997144842254) (lf 106115557105825) (lf 106115557105825)) (lf 2056419) (lf 3359103))) (node (node (node (lf 1206988891270258698) (lf 1135039060579942512) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403519221903) (lf 792718200235491354) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967070875) (lf 8707655926492527198244) (lf 14967070875) (lf 14967070875)) (lf 141304358887647)) (node (node (lf 85232590957988797898440714) (lf 126456722931776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 1153057306910392380) (lf 1564839) (lf 1564839)) (lf 16040911075) (lf 3293455)) (node (node (lf 10625612834976808796184) (lf 6862999539014284247086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 8781713103371979554824) (lf 106115557138589) (lf 106115557138589)) (lf 110620845065368920025317422) (lf 3277145)) (node (node (lf 101716705222821) (lf 792708309194244104) (lf 101716705222821) (lf 101716705222821)) (node (lf 2654212) (lf 8707601871202370748430) (lf 2654212) (lf 2654212)) (lf 16712114357) (lf 1638595))))) (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 11342749833) (lf 1112511162878771208) (lf 11342749833) (lf 11342749833)) (node (lf 179227241070598) (lf 8707655914397899292686) (lf 179227241070598) (lf 179227241070598)) (lf 16443547829)) (node (node (lf 11544002701) (lf 92369177608216) (lf 11544002701) (lf 11544002701)) (node (lf 16040452239) (lf 1062934181702950938) (lf 16040452239) (lf 16040452239)) (node (lf 191323345518682) (lf 9445579732637779984420) (lf 191323345518682) (lf 191323345518682)) (lf 9445881521099733975230)) (node (node (lf 102815008776339) (lf 1736904) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 1153043562411065438) (lf 2023575) (lf 2023575)) (lf 16175128777) (lf 3293467)) (node (node (lf 88521357631641) (lf 9150422825756193669166) (lf 88521357631641) (lf 88521357631641)) (node (lf 103915996946589) (lf 6051171644292049518604) (lf 103915996946589) (lf 103915996946589)) (lf 140203907735727) (lf 3293533))) (node (node (node (lf 872488965) (lf 1080971124496269356) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 806232303625043980) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8707583863400931000346) (lf 7449862223) (lf 7449862223)) (lf 16712114361)) (node (node (lf 1269907) (lf 139648446742556) (lf 1269907) (lf 1269907)) (node (lf 11216124835161333678124) (lf 1112511164489383968) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 140202833862863) (lf 8781650081564498575420) (lf 140202833862863) (lf 140202833862863)) (lf 70926889525345)) (node (node (lf 4093911069) (lf 139653010145376) (lf 4093911069) (lf 4093911069)) (node (lf 16711622837) (lf 8781280757807751200776) (lf 16711622837) (lf 16711622837)) (lf 1080990369708572840) (lf 3178801)) (node (node (lf 15235063971) (lf 9298185939426093072448) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 6493974566855176880140) (lf 8523341871) (lf 8523341871)) (lf 16175194349) (lf 3260781))) (node (node (node (lf 188423) (lf 1080971125838446656) (lf 188423) (lf 188423)) (node (lf 11611185293) (lf 1152998479011143692) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 9445579727140221845530) (lf 14698586323) (lf 14698586323)) (lf 9372081034554964132026)) (node (node (lf 5838675991) (lf 102266124582956) (lf 5838675991) (lf 5838675991)) (node (lf 417827) (lf 1062947929356861476) (lf 417827) (lf 417827)) (lf 8657838113) (lf 141304224686305)) (node (node (lf 52229017165851) (lf 1135023664531472408) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325083) (lf 8781343808202534502408) (lf 12819325083) (lf 12819325083)) (lf 68726792478765) (lf 3277117)) (node (node (lf 125905692598437) (lf 1117010369560117334) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567457) (lf 9445525676248111906828) (lf 70922862567457) (lf 70922862567457)) (lf 1974449) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 1080987068958376032) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060943) (lf 1062927584633184270) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967193) (lf 8707709967489032486944) (lf 8120967193) (lf 8120967193)) (lf 1153060609606975676)) (node (node (lf 10268893321) (lf 125356003328046) (lf 10268893321) (lf 10268893321)) (node (lf 16443154597) (lf 999902479355985980) (lf 16443154597) (lf 16443154597)) (lf 15369789605) (lf 3326217)) (node (node (lf 122606218076303) (lf 9297969753449839362088) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899516968988) (lf 8191147077034557440008) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1080994218402152620) (lf 3260743)) (node (node (lf 11745419399) (lf 639585921863368712) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695649) (lf 8781343811501069385742) (lf 141300197695649) (lf 141300197695649)) (lf 1728691) (lf 3178881)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 1112518859460280328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 8707709957593427836942) (lf 876635) (lf 876635)) (lf 991351)) (node (node (lf 9961593097067773902854) (lf 117657945423896) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1450033) (lf 738678303241830432) (lf 1450033) (lf 1450033)) (node (lf 191323345518620) (lf 8781713118765142343716) (lf 191323345518620) (lf 191323345518620)) (lf 70927023841401)) (node (node (lf 981886983952629915) (lf 16644636792) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 1112519965682810988) (lf 3825639465) (lf 3825639465)) (lf 16712081637) (lf 3490079)) (node (node (lf 123705863954585) (lf 1080973873409556526) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084401006900703232156) (lf 8707502790911056789516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8855513644349823500462) (lf 3244383))) (node (node (node (lf 106501) (lf 1008913530995081268) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 806241099718197260) (lf 33538393350157) (lf 33538393350157)) (node (lf 1958095) (lf 6936714446720102334490) (lf 1958095) (lf 1958095)) (lf 8523849851)) (node (node (lf 10537345157) (lf 94569274638376) (lf 10537345157) (lf 10537345157)) (node (lf 132504104607919) (lf 1071955128343183392) (lf 132504104607919) (lf 132504104607919)) (node (lf 8265145767599913156766) (lf 9445804925813288452156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926621089857)) (node (node (lf 88521223397517) (lf 138554572243056) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 6051171642093026263048) (lf 12416524441) (lf 12416524441)) (lf 1925227) (lf 3326257)) (node (node (lf 24741763391523) (lf 9298276011418640646208) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575583) (lf 8781370831999322030092) (lf 12953575583) (lf 12953575583)) (lf 17248952559) (lf 3211631))) (node (node (node (lf 11208302727) (lf 14228717763) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 693632411363393550) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 6493992592248802672672) (lf 1761367) (lf 1761367)) (lf 70926889492541)) (node (node (lf 14429659287) (lf 117659287601196) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 1153057305299779620) (lf 1466531) (lf 1466531)) (lf 141302345490593) (lf 9482770506746634698944)) (node (node (lf 52228882882575) (lf 8855247889082935050268) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026805) (lf 6936696422425988169736) (lf 35738222026805) (lf 35738222026805)) (lf 68726792429613) (lf 3440961)) (node (node (lf 6641602578041397330052) (lf 9372063014101892137072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 9445579719443640451084) (lf 106115691421873) (lf 106115691421873)) (lf 2056437) (lf 3449251))) (node (node (node (lf 900812294652502148) (lf 1080989267981631588) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819243183) (lf 1071955127135223822) (lf 12819243183) (lf 12819243183)) (node (lf 778331) (lf 8781650066171335786528) (lf 778331) (lf 778331)) (lf 2089087)) (node (node (lf 12416393353) (lf 131953475846196) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 1112518862949941308) (lf 1564857) (lf 1564857)) (lf 16443547813) (lf 3260685)) (node (node (lf 7010483411371519295630) (lf 9150449844055423057960) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 8191201120230085984264) (lf 139101174472891) (lf 139101174472891)) (lf 1957999) (lf 3244363)) (node (node (lf 26940786647049) (lf 806232303356608520) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545760) (lf 6936696425724523053070) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8121131109) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 878300893853155356) (lf 1204359) (lf 1204359)) (node (lf 12550774947) (lf 1153019920025387016) (lf 12550774947) (lf 12550774947)) (node (lf 1925327) (lf 8781650056275731136526) (lf 1925327) (lf 1925327)) (lf 2040055)) (node (node (lf 96217938911367) (lf 102265050841116) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695688745) (lf 792721498770374688) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825498701855) (lf 8781496952580097933360) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808625)) (node (node (lf 18143888236557) (lf 15034122336) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543129) (lf 5239505895649074839560) (lf 4362543129) (lf 4362543129)) (lf 16711983273) (lf 3326241)) (node (node (lf 123708011454617) (lf 9150449850652492824628) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 6051225687487578062860) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 70926084202605) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1116999922052169780) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 999897532962947084) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714383) (lf 6936768489915630878746) (lf 16040714383) (lf 16040714383)) (lf 17114833147)) (node (node (lf 14295670941) (lf 105564391079976) (lf 14295670941) (lf 14295670941)) (node (lf 8855301943827497320616) (lf 792723697793630244) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1843297) (lf 116061638501487749844697152)) (node (node (lf 103914386186381) (lf 139654889193596) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 8707502788712033533960) (lf 1531963) (lf 1531963)) (lf 16846266603) (lf 3359031)) (node (node (lf 88253503491431971867082756) (lf 136353670561912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 8191093036038052151308) (lf 17114325179) (lf 17114325179)) (lf 16175194289) (lf 3309935))) (node (node (node (lf 1122313) (lf 138551888470140) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 1112477078420455438) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609976631447) (lf 8781388857392947822624) (lf 122609976631447) (lf 122609976631447)) (lf 114852675792889672658419772)) (node (node (lf 14429708439) (lf 138550008840236) (lf 14429708439) (lf 14429708439)) (node (lf 11363716799950966136882) (lf 999895880608145456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 7181475939) (lf 3227907)) (node (node (lf 105014166282395) (lf 9298023790048298139676) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 9445453616455050592264) (lf 68723570860061) (lf 68723570860061)) (lf 13429788191944845590572) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 135802302988339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 8781713105571002810380) (lf 141300197744801) (lf 141300197744801)) (lf 2056439) (lf 3219847))) (node (node (node (lf 1155085) (lf 1117019164512288870) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 806232304564568090) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376087579) (lf 9445804910420125663264) (lf 6376087579) (lf 6376087579)) (lf 115457138711704186634747966)) (node (node (lf 32437673631771) (lf 13423345728) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 1153024867290284083) (lf 1564851) (lf 1564851)) (lf 7449927779) (lf 3211535)) (node (node (lf 1318945) (lf 963880282963492908) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 8707863076682223829000) (lf 139100906021037) (lf 139100906021037)) (lf 61030076833839) (lf 3162451)) (node (node (lf 11342766245) (lf 1112479277041090568) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 6493992582353198022670) (lf 1728707) (lf 1728707)) (lf 16980582645) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 878307491728326696) (lf 1597587) (lf 1597587)) (node (lf 128654538801314) (lf 1112467182681440268) (lf 128654538801314) (lf 128654538801314)) (node (lf 128657491869890) (lf 6051252716781923729434) (lf 128657491869890) (lf 128657491869890)) (lf 8658034805)) (node (node (lf 113261375897743) (lf 123155772080156) (lf 113261375897743) (lf 113261375897743)) (node (lf 62126769446957) (lf 846764694902824992) (lf 62126769446957) (lf 62126769446957)) (node (lf 105785658228184424664121374) (lf 9445732861622180626480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969)) (node (node (lf 1946378253) (lf 131955757547606) (lf 1946378253) (lf 1946378253)) (node (lf 8120639513) (lf 6493884492663606050824) (lf 8120639513) (lf 8120639513)) (lf 16174882985) (lf 3375401)) (node (node (lf 1008911880453079192) (lf 9371810782835944980538) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 8707556834106585333772) (lf 8523358271) (lf 8523358271)) (lf 1657395039200723052) (lf 3424615))) (node (node (node (lf 1105927) (lf 109964250579008) (lf 1105927) (lf 1105927)) (node (lf 12685025453) (lf 1071933684510515212) (lf 12685025453) (lf 12685025453)) (node (lf 16107815112) (lf 9445525683944693301274) (lf 16107815112) (lf 16107815112)) (lf 17114816747)) (node (node (lf 954862087250788484) (lf 138549740404776) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1080969475564863656) (lf 846775147242684452) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8657838175) (lf 141304358904001)) (node (node (lf 12684861581) (lf 963886878691082264) (lf 12684861581) (lf 12684861581)) (node (lf 105016045559963) (lf 6493947543058389352456) (lf 105016045559963) (lf 105016045559963)) (lf 1925347) (lf 3359035)) (node (node (lf 95119098552483) (lf 1144046260170244208) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 6936768482219049484300) (lf 1581121) (lf 1581121)) (lf 17248952557) (lf 3391859))) (node (node (node (lf 9740061028098481635332) (lf 131955623329803) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 792711603165724686) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254830145686) (lf 8707655924293503942688) (lf 135254830145686) (lf 135254830145686)) (lf 141304224653501)) (node (node (lf 1677910025) (lf 105564793733166) (lf 1677910025) (lf 1677910025)) (node (lf 134702591025317) (lf 1071953475719815216) (lf 134702591025317) (lf 134702591025317)) (lf 1876069) (lf 3178761)) (node (node (lf 105014166282383) (lf 9150368779262130241576) (lf 105014166282383) (lf 105014166282383)) (node (lf 95507501207548606221221916) (lf 8707601867903835865096) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 139104396091621) (lf 3342661)) (node (node (lf 6912598055) (lf 630578722608611336) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 6051225688587089690638) (lf 141300197728433) (lf 141300197728433)) (lf 2056403) (lf 3383707))) (node (node (node (lf 9887652997285959254020) (lf 1144046259834699888) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 806241100657721370) (lf 11745419407) (lf 11745419407)) (node (lf 14698569883) (lf 8781442902787499622436) (lf 14698569883) (lf 14698569883)) (lf 141304358756543)) (node (node (lf 85232590957989897410068490) (lf 131954281152576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 1062971569863491678) (lf 1564823) (lf 1564823)) (lf 16040911015) (lf 3326223)) (node (node (lf 10625756950164884652056) (lf 7084360467899201519662) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 9445795890026731372552) (lf 139101174472885) (lf 139101174472885)) (lf 110621361578709332567638062) (lf 3178845)) (node (node (lf 97318121808009) (lf 1112485874110955528) (lf 97318121808009) (lf 97318121808009)) (node (lf 21744091140) (lf 8781388847497343172622) (lf 21744091140) (lf 21744091140)) (lf 16980549861) (lf 1736899))))))
set_option maxRecDepth 524288 in
private def p24354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f43364e2b861203b416e80b89c531d5c3704e27847a074a712c20103a5388e2298411080a1db43eb876284eb09d418447b78f261eda710c23d04e2069410e866d082e15041a5809e9c3f19cc2bf4d71886e35c270ec4df034a386e01e81d29a0b00bc11c84e11a09386631e8222833701cc37086f700b6023c06e81430335385e026804f06111c7e6b7805b06361c7a70ac3ff1a26154a709c0330105384602d86e78e961b9a037c20b00db01b4007806e9c1f14f4139821e9c1b19542454e0b808635ba0c2c0e1098a0612704c0431bb9333617585cb199a1ce20ecc205061107460ec801303a10a2602982890139381e0b183089b6b00bc6824db1841a0c2239ec2eb0ea61cf238ac6cf1b621b42381c7d70e051b9637287149a5714fc6da47819a561e02702c52d0a56136c2804e039c062ea408d8b9a9c07049408f8c229c031b84375c7d70dd537fe1e48dfd8c9a240a6e5cdcb11f532de1668cb68f0b1e143da875a9bf704a40908b9c9bf319043434df78caa1552684cd09054d37d614183089be71874028845e86970b341da834a9be3086c20f4def824e04a40908b949bdb19544814d51899635426f5c90511f61a644804de9898e122a6f3c2cd06953796143853d043d117630e845c9bc7367461a4de187860a9a6efc6eb0fae1b846eec0e100b5376e0d282228f3f1f3c3cf472f8e961cba6ecc2dd039d375e29e8d6a8f7f1efc2e54dd5807204cc05380c09ba700640e9470f8f2e1c3a6e8c2d30171373e26f85528dcb1ed43724dcd898a12226e5c8ff087223da6e4c0e100c1018e0b38d7880c3018c00080609b8f0bfc1f54d178196345a6e2c6ef1b2206126e1c5b1087537060d281d49b7f1d5c38947018e021f543884d8d850e363238bc74b0e2d36f61e181809b770f5c18486290da536e626184869b6f11f40874db58356089232ec4cf0cb936ce2da867d0b2136c62fb866a9b2700ec6c94daf87f217a26d6c01d017136ae0d2821c9b5306940e7496b825e020a4b3c96b069e259a6d3c32b07d536962688d509b4703ac0344da1803235ea6cfc011022136761238d149b3700ec0d28d849b33132c2204d97809632e26cac7a706c61d1e3da87468de71d2c3794d93848e02226c8c7b50e2935b629e82251ada08826c7c7d70f01363629e85909b17003c04d4d8999fe122a6c3c53d083d361612381ce9b070a1c6c0c53d0cd935fe093848a9afb012c04d4d7b8a7a08926bcc0a71aef11f40864d75804e01ea6b9c1a5004535c613e809c9adf009c02e47058f6a1c126b6c1a504c535ae0d282248cbb19f425946598cb219742f44d698686191a6b3c2331acb356403d4d6384a20ad26b0c655047604a42aa8cbb00f9357e2aa8d5d8b0a1e1a1ebc3d707ce0c226adc2d1059e008a6acccbb0aa9355e0f781b69aab0a1c04e472d8f261cb23d4c15b02be0c222c2c7930f5112d619780f2896312d420a84b08b0316142c0841e9a5318641db8d288d0f18643434d538c5e184434885750ced35462da84408deb1bd43ea86de9a9f047c5d347758eea10426a6c3b107d91b8e3e386e28f471f5c3d14cdb8c2e336a3efc33319b50cee16280f706751f76162833a82df0bcc177816e8e9b1d343ef87dc9a970bfc1f94d419a8201ea6a4c6f70eaf1f5c3ab4d47997a1ba26a2c02f00f2350e1fe8d418de61d2c3af4d3f8eca1f1c37c473f8fbe1cfa69ec11f167534ee27285e89a731ccc16b455f8bfe157c3314d378bbe199a39bc3bb0b1d1c7e0f882eb0e6e1c7a688c4ef03a91c360a882eb1a221c3216bc2c305ad34d630c86370d0534ce30c86370d06331433147238f7a1c8a698c5630cd11d3e3a787cd8f9e1f32697c5ff0ccd1cce39987ca9a5b1bac695c7d70e251d4630186668dbb1b743a847338fb61cca694c6430d0d1eee3de87ba85d30b2c1bd82e89a4f0b3430c86430bd1349616582e89a4718cc19cc2c50671273e31b8684939b14e4336c1a5043d19a633685cf0cd10fd6300866a87e30fd417783f0935726ac4e68695139d34865c681291819347e0ac8d1d814e043268dc1391a3300e40414d178656063407943d587ca0f54184425f84be345601d80849a271e943acc7c70eb11dee3ab87d70ef534463e7873a9a1f173c2ef844c928b094c0424941928a250449fc461127d343626684b49a1700b4115807b054a342637587d70e51341e139858e9a0b01ec681c6ed0db31b643ac83fe9a031bbc67fc7b50f0933f6270803107fd33ee22385e899f314e420f4cf78a6a107a67ac24f0acd33ce2e0844099e31d7438ec7930e3933be23c85e899db0cfc0ab810a99d716ac29a856699d3099c0484ce7886210fa672c47d083d338e21785b1087d01ee038807a99c3004c66a4cdf8b76159a66ec03103de010c02e4cdb8bee18aa66cc01319af093c042409180e6024266ac2410109334e138809c99a300640098ccf841601aa666c7db0f7d1d863ea8760999716642a947378fbe1cda664c0450121331e103806a998b16ac661c42f087d1ae61de86370d7133063748cbf8faa1bd2074c0e9061132f63ea870099771ea43c986f08e371f1c38d4cb98862027235cc61909521ae434340af815a02bc0114cb7876e190c1a541e983d2140249dc4d509c50c5e10481f90611071626a84fa837f106c0df81c500450c3618683171275) (q (ReplayFast.packedGroup 6 0xfc04d4f478a5e19242b44f458e721e842aa494580762512773c5350ac91c8e39187348e433b9c68e41f183e21c842714d0d8b6634327a1c41d0acd3d061328cc88e431e4c390474f8c461d3c1e54f3f8266347279ec0271e77049403c4e519ca21b7a79cc4111e6f33fc2434d1f825a347a79ac6170a493cce36b86ec9e6310d40b0809a9e5f392c2378ee29e5b099404f4f2b87d20afa794c145011d3c9e0138553197601ea792c4750ed53c8e75385e89e430a940498f1f997e1c9a78eccbf1e093c6e23e81729e331bdc78bc75707f93c5637f87749e2700ac2128d531a9335241ff4ef78c0e3bda74bc53d1d2d3c4605283089df700ac77d4cf199e206e2787c02b1e1b3734785c78507f93c260f682b882d705ac04d4efb9df6337276ec47b1db93c1e2c2873a9e0b0114212808e9e071d943b64f0180560ff277fccff1b993bf66e6877f0f0632f43ac80f9000a0ff277dc6e109c21d5c1ff47958982052c214804508a612743ca8ef98dfe3ae277bc1cd1a493bd613380929de73bcc1fe4ce9885633a2779c7851ce13bc63268eef898e123a776c3130c453bae3bb877e876f190c1db86849dd3050c6a94ee7876a0442772c25901093b8e67f84109dc339c475c8edf8dfe1e2276ec541083d3b6e0a28d529db311d46e64ed789c2332a76ac45309393b4e06b845e999714c46654ed18096334a3bdc3fd0ef611aa6d8c1fb1b613b3e213873884eb026c13a809c9d9b04943e04e91834a3a426fac27f1be93b2e0b5816d061109d61dc82749ce312f47384ec9814e0442763cda51c1139167048043084239126d2c6e10dd63692762c1ed0a593b0e02880530611381e0b28e068e0311d40a280f90e0205fa760c475028a393c07c4ebf81de385a75ec14b09823ae40bf8ebb9b221bea75cc4290296023a75bc045084a051408b808f198201e2713c1a51c4d339629a8ce49d6b038449f4eb39a0601e2758c53d19c93abe10f822303c20ecc1464ead8976121a755c24f01111bd637a805c9d5308ac03d44dd83561372749c5fd1d253a867508cc89d4f02e430480ba9d4b18f41a54d7d82c210d46be4d55886e3552751c3231a493a8637b86eb00f53a7e05c80bb0c12349274ec7571cd13a6e203826509ea163a74cc7650f053a5e1438224869312041a481109d2b090c2b34e93864e18aa741c42b1ccb39940484d3f9d06382a061c4071a7e332205ec0c3002202f2748c24903a5380611581ef1aea38046b74e8f8a72090c10f4e8d844e159a745c22700f5156e2ad841e9d1311fc2f44d0d9a1a09f4144815f02b61ea418b83e305791e763ce879309c53a1e0aa8e389d0b08ac66e8e839c0235d2740c5390acd39fe6608cc89cfb010402e4e7b876e190c3454d3b89d634ea3b8c4e30f361dc273cc4170acd39de04d8051061139d629a85ad0acd38f62158e3c9ce709c44e640fd88ea03f2738c46f091103a607880e89c9711bc7254e6f8de601e2736c3fd1cd71d843aa4e6989be0ffa733c5bd09da159a732c2651399398e1d98de69cc3127472fc7910ecd39763b186eb00f1396e30086669cb300ac3ac83fc9caf19141a54e558612394e06880d50045394665f808e9c9f1c1437d808e8ab319342ce85589c9b09047074ce588663392725c4b909113926326859d0aa9391e01481ef00b9391622986df0ec21012721c77f0911390670b80669c7f0fa40ce4e3d808233a2273c1a709cd38ee1f4819e9c7304b468e4e3784e2027a71ac46f0ee91f9623a80fa8e8b1d143f247d9825a1f6232ec47d0cb938ce33e86ce9c5700f47154e2f88de1daa6d9c4750e71369601380789b1b00bc1fe4d8584e20af26a9c041011d35461198d749a8b0394076830889cf139c27e84dc9a1b09f421b809e927f010402d47e9808202423edc417043d1f6605380ba8faf01143eac45308091f3e1338cc88f8f0024047457f8a62099c2bf47c5808a101238fc0270e3d1f0e01d8d848f8301c46a247bf847a38ba3dec42f1b491ed62198d508f2f10cc6d9465d886619723a9c42d1a1919e6233893e838b184c0e244fb8c2613ea311c60f0c45184630886788cef184433b40ff80ea03fa07ec07501f903ee03a80fa81f301d407c409380e6024a16ac2c305a90236039808c812b01cc04a408f80e6023a03cc07100f101f6038807c80ff01c403f474b886e36323a2c7530e891c963a9872485d71f3c175400d8e96003237fc74b0dfd11163eb84448ed71f5c3b5470b8f2e1c2a3cdc7bd0f351eb63ed87be8f331f6c3ec47938fb61e623c5c7930fd11d263c987488efb1ed43be46d78f8e1b5a3b2c7c70ec91dbe3ea876e8e731f5439c46d58faa1b523bcc7d50f591dde3ea878a8b971f142e547738f86172a3b8c7c10b9511163bc84448edf1ddc22244118ee210423b6c76f08211dae3b684108e771dcc20847398ed61042175c73b05d51b6e39c82ea801b1b6c00646d78dae003236ac6d500193326212807319911f7e30b87de874f0e9c6a949cf8c32273a341c6190d050c3618c830c8d17186434546858c321a12344c6190d1118ae30b862a83d3186c0f445018c36140226ec3f909b9116630e845888b7187422d445f8c3a117a144c437051138c62188d7c939b09244e64e2f84e2055404f84170cd91ece2bf849f0f661e463da8790842f007410b81109c5b) (ReplayFast.packedGroup 6 0x1d843ea47098a72087a36dc5c1087d04260848e5685d733c41ff414f8056053c78b86e0829f11bc214804101220994047814f074a050c24886db005601cc57b8afb00ba016c18d81db05d61c2478087550eb61d7c39c8cff0de614bc06e8c4718d604b48078e4b002604ac03d8227043d1bee05381128db7022c65490470c6b10a4047457d9cd2159a239c42d088111c668d8bce874711bc76742a5845601fa0a4c42d202902be0198409015e01b41d18068815f00cc66a8635015e32a406e8af915fa00cc709840901aa304c08a803f1a363af463540af9932037457c8afd0066384c20480d51826338c65781152002089c216843f087a3f942ca84b7032632b463580af0a62099c215807315ee2bec01f8ce90dee1bf437d87a30ed61cb43db8d910aa615542398471054a40b4153857d02fe13542f987ad078207740a486da8747346c635803f15f22bf4019840901aa304c6718caf2002089c0f6820b1932099c1d18ce919521bf4216872d087e1654152463595f22bf40198e1308120354671900100d202be6578c991826099c3fe88e1042202ba06ac04b1c6203546cb43a38856099c113814b1e4216641278cac86730e8c31a83390e8a19da399d0510e663bb27a7c0a702151f5621087d48b171a2469483b1072916262c4858b083d380e1398f4e9bdf37bc70141c583be15cc0e24d23863a188a39fc73f1a45414e2f6862285af17d416b50518be20b52827c3210c063492362c6c5065a336a826c1ff03a5412e0cb82bea0930eec34446118d2a18bc30850479826053465450459e6601ea6d2c0270082369402e5043864e17f46924e9b884a3a6a820c07f06ca40fe3a386eea07b197c2b4503b8eb21db2403c807004540e619686bd1a9903561dc806900d6035407781e1061140de20e8f54a06b00d4035503387020fc276ac46f1da940c6092807ca05f00dc16c8203039d40b61528315054d40ae034851f00cd40a60168ea88deb1bd471e502785c20742812c3091bea0cf410e4f55826a3d52810c2e1007a0694810502385c200f4810c1d70a26073a80fc2d9040a073a80ec1331a31016607080589f6b10a47da4f1f9e3e0a9280bc03b202d406e09f8d18a03300ec12d8084830b0f0c0c2501784b602227fec3c51ff94056266843c8b2714f42c95013868e08723edc2410fb53946728805aa02303ac036500f814e38e423f900d9d4e113405d4dd3801e374a805c2411ffd40262118fd6a00f00dc713500580663352801c4391245400601980849fff00e40424ffd8ca20d8a7fdc00901f13fe6055815302193fde0938dbc9feb0b840e7466d848a19b27f9c13500c53fc609d83e107313fbe0fa81a3039d3fb612e85391fb13fae27884e90bd11ece04d809d028609943d94d598caa14c46ac4fe9807a0b840ea801d059e068c7154fe7868208823e2c4250f893f962dd843e9fc709246ed4e9b808a32fc3b08e9b01211f6e1388085001e004c3ed809c84c309840434ef98fae011477c87689fc3010c2298e6108093f7e23a811b01f13f7609384bd08de38327edc0331f0b092c0424f2d82863cb23e2c761197e01143e2808f089e3e127ecc1a50682088a7ebc043080d3f56119807a9d8f009c0928ec69fa70ff43c2848687af026c0cf805100a60f5a737ce6f0f113f4626585bf08753f3e08f87c09f9b1e0c7e5c75907f507f61ec81fd057d3e0e7c1807c9f93059c0894fc7803a004c05f4fc5834a075a7e1cdc104c53f060158eb49f7f06cc62a40cf819e11727dec2ff05de03ca3c9c7930f953eee216843c9f7300740ea4fb7884a1f127dac14d1aa53ece11a807e9f6310c404d4faf8c02198a7d6c4a9077a1a22307c60f063e0314175467988b619e27d5c1a3083200dc02780229f4b0104728805c9f3b3e947ce4fa99f3e2f0a7d3ccb70b2105d60658174819303340648022850b00bc03d428185020a141844fa584663e7a2d4c5a91e953e8e26f8eb3805e3aca069c0d300453e367c68bbe9f4308ec11c8c789f3f3e7c64a823518f93e7e117822b19053e767ca8bcb1f3708a45dc48cf91a2233c23088d49f330ee41da8d7a9f2f08bc6a04f95846608b41188bb49ddb17c47764f938f9a1ee26a0c02f1a820ff27c8c61b0c3216327c7c41d0112004c1114f8d846e2eca4e4c03d0171271e05280b8938b106417d80551ab5250665f8cc88cf3250433c89c708c6272233cc67908ca2712788c03d017a02ec1658f109f171ba403d4f89885e16d421d4f87846616642aa4f85828612ba77fceff0ddd1f1e3e380f89f0734042444f81823637327bfc045080d3df620e81090449035606a80cb00d13dee0178f3a9ef333fc2474ee580663b927bbc43108793dd63bb87549ab3356403f4f7388fa05642574f71849e3dbe29c82229edb1e142464f6b87fa1e142444f6982aa026a7b3c1551c610a4601380410fd2023c6b7805b074a031414881db0e3d3d960778f6385b602e27b0c01d04453d7e2a387389ebb010c2024f5b823e3d6601780789eaf07b46b74f55814e0d04088463b8046356c0f283088c7318e431d841e9ea70a2c7a8c15f013d3d3e29e8e2c9e9b0eac6f345838c0618f46f382ef0766273469243cd8d2a0e7c1e645818b061a221a5c5810d090406080834a9e9714d42b44e218b7610ea3dfc7bf1c413d1e7a387389e93))) (q (ReplayFast.packedGroup 6 0x2b8a1c5c38b09be225c823894c912f2b0416281350682225a560c38b09be04045608ea915bd2b0654b8a7d024a3dec09a86ef00c633fc7258ad687170e2c560904181fa2a3453d4ac1871641043778cff15822b7e0928fed151d2b067f68a8f026a018c560846f097a122c3248f3492eb029c09a803d05c203021c5cadf058a0b0c11590290de21c746ab8f351d9e04944a58379071625d24a5c2c5058625241b9894a9d9f3fbc4f64adf82022a5c080807114fa3dec092813500c61ba43778ad719fe11bc25e848b0c9215b42b585ab0a5e3b3c56f505389023a22827c0fd09da29ea0ddc4df15a206ec2768ab6a0833fb47bd8a8e9cc7088c731821ea07f275c1609029157a27340eb82dd1be93f1609881551a8f14e46a34a7d81fa29f279ac5390ad539de16282c3005e08bc09490409a4b08bc1af903f00f52a3601e82e11f8929d601e81d6820317040808ed70a722a344f182c9058e00bc038856709be0ffc3aa80430da9284666285191ce9274e21a8161013d2546184857500a202942098022929f181c69245758f5239da1b7c61b1e690d861e38360820314e4138821f0032088473982c1058616f4508856f0132027415c82bb075e10d41b785691cf618f41bf8f4d020205540b18575062e04944e9494d81fa29d22bac951129e15d44a64a118b7a14e4138821f00322a3416482c7005e01c46b882b9142207b40218e0b201f1b5436f4e1f884e387a7f7c43108123f92546c5c1209e3b5c7688a631dae04a47f78a59201e3e8c5464ed188623b42827c5c106de3b5c01a8071041641645288125155a00fc667436f8a7209c42b4822106de0aea807c1291dae3fbc0d28a589fdf00bc03c86f10e920b14161823503760d9426f86490ad90bae01882ea9d8304b48074d59847635626d9c11b1d811c0608d87009a6b01d46d9458b9a6a162a7f0c4211fc13be62128ef89fc700ac6ee457f8b3215fa6b0c0711ac1333e2048cce9aaf00a46ab473386261cca7d0c6a120a51f5e21287d69ecb08cc7d04e67806a3d924e2c2f91389095612a8e6683a709240e94cd1881233427ecc0371fdd18461cf86109eff10947bf4fd1885a3f427a9c2451fb1160e1b985828cbb10dc7a9453f82b219721bfc37f209d14ee29c8fe289bb14fc26e44e78a76139a831c4170ad141862dd85689d5300bc754505b926a24143528936a0b30f7415f504d9d2614920ddc02f046a06ec03d504b819605ca822c42d19e540d621684cd19e53fd61d6828c9ec30c841f94ea99d5208ac0ddc6f10e3a06ea7adc5390ad13a0e0208e829e671bcc7ac4ed7805e01cc16482c71b1a3b5c3aa4eff840e01b2745c46f0939368e0928eff1ef5351e1a08f6102152c2e0538cc307ba04b47aa8341047e10747a78223071e08840a9801900260b6c31d435f845e0d7a581c273057503f608f8f5b1a8e03f2578c2731fcd1f6601a80eb0fb103f616482c501f92ab616482c7005e3ccc7ac47378e6e1632546c037209928fe204806f0b8e082c82584428483090451f807305920b1c0178a8d1eb23b5c3744a8d848228fc017807305920b1c02286d50dae1ba437c8b0b151a2bc40a1808f08522c0c0ac8f7b15592bc65858a8d048228fc08a8f4f02520d045784b0b848228fc017807305920b1c02286d50dd23d6a564c03d1fe906ee16382c3005a06ea38cc5390b7e15a2120cfff0e322b7c120823d1591090638c8adf16161c6456f8241147e00b411382c70586368c378871d09c206ea6d1c71915be090451f802d1d152c2e1218b0a8e33368c1238ac90062368c1278b0b048e2b2411384e100e60b2416382c303761c6476bc0450da9355e16382c31aad368e6d18a3e836f0b1c161802d036d0d7e16282c302460d7a6d1c2271b462b241248b0b00e6011401782c9058e3ccc7ea4da380e60b24163802d008a4112361c6c30fbd0d7e1e1835e99db08b476b4cc3826233b2656c23f067a09bc10e4c998982114c210849c98d7012c5e7c0351b452dd62668440829f102421f40af815e2f3c0a78b75006a102464c8c6b01d601b40348207041a005c74f81150f8132660578ecd179d321e57e8c99015e2f3c0a78b75044e08cc1158cad190e074e01b8207034a13b40e94afd829e2dd4204820b206a2bf40a78b750812082c03685c7009e330c70283330c5617442fc8ca98a02149a623c3330c5502be0a780af16e9304e127900088e3043420a809a829f3c24635814f08e1066e21482650fd1053e7848c6b0056066c2668ca90f820ff408f8755188e32fc3b0814f182615f62188155013600fc3ea419b83363c2401590591826416c830842d1952053c37b86eb0eae01ec113857ca0c3416c220505f9a8241763aa875f197e1b9c148505b8b76066a82cc431195f16ec220419b995a41643e081151a0a321c7848c6b00560ff46a087570466326470187bf195e304c2158041033541666828c871e1231ac01584cd19520ff46a08755046632fc64c814f0f7e304a82bc317057d415672c86eca0a3010475c5047824a3aca80accb9013e0ae415d8051075e0c5a2bec02b0a7215f2790c2550a72399a6d7c3f71b5d395e0158e569b8710bc6e14f0980560ff475ec75f1caf1b9c7044d1f844e3452678c2651e112bee23784210e712be623e8d1e95ef13d47eb47ad80861f523a2c0430dd2) (q (ReplayFast.packedGroup 6 0x2bec0ce847516ba056459e50a789a2110a852c40908851be637c87650fad428e1008db509be069411e8e1aa143149c27a8f7ea133080484c509f805e04a438c509d84a20afa6acc1291ab1136e26d85ff0a59136e296852b09b613ca38fc0c5074a09a438f504fa09e1d5284ac7d517f502363de85c509a2110c1f4808d044e0aec15f85210da21b4c1dd863708e61a2a046c5c509a20fa4017807b212a1ba43768041197e1b8c6b7805b03da037415e819f04ca050c0465095a12a3c0284dc4130881425626883e9005e1d7c379807f022a068406e819d0dce1d543b080710f5a010c02f81ed213242542709097182e047c0ac8be6a1330fa42e2823d057d425e017875f0de601fc3aa80710a6241042429064a12b2ffc8208bfb02b211d45ef4de98c9a37a206ac03501a928061708a0092d7012c4b550939c52382a7f4c13b1fd13f760528fdca1231eac3798fd4a11f360c5ac508d8a82087a845c155021d42261908308834f068c0d38500998f137c6da496b806e331a238c47112d5421e7b68cfca10b11d409090838caa42067b68f00a0ff3c043c28e4aa0fb3c0423a9078a0f702a42265079a0821d52087cf53068204c420e810e88e3003c0088155025e11c283bc09b002e02e41908198a0eb0b7405e50738cb20e4a30ec61d0c3212c219ac2db066941c66d880e900d941be3b587ae893f3bac24f506d844e398a245c6550242122a835c2270aa941a61228cb690b7114c42d50678732084c1c9506587fe344c2ab504f8ec21eb2823c531074529f609f82e114fa00744e450418a62108c39c503f823640de23a8f0e9fbf08c432a8ab28e573644395468987621a2257bcaf70b193de67bc875a9fbb029c0b84fc58eae3c027c7c75f0dce37227a4c70301f52ab61e28aac9d9314c42aa479d82663b2227dc4d50f3a13ea7a2c02b1c113cd620b809c9dfb137c54642d9834a091416c81d69ddf19ac3664ed7a06e3d4a2c9c4370c32186c14385929d9f14c42cc8df69aaf03bc6ab4ea9800a32f47ef4e9588ea046c7864e77875e0e041f54e7186b61cca571c4e115c502ae05580229bef00c4270822d1c29378616582cf03a9376616882cb017d367e0028fde83eb080c0fa83089b2b04d40884d5f81960c226abc2dd1391350e1188de09a4b069469243b5876a0e4a083c023014a37d2068c09d0826105c21a8023044a026406881069a4b09145644bcf848a360a571c5311c292b7e23a811b1df92b5e01b82031bb12b4600e81ce951b09145464ac1823236f255ec2311bed122623a8488956714c42cc8f44955b08c42ce864f1b2a1552244c11b09112a163bf8fdc94f7069453d4a7d84b62b220ecc1f703b129ee1a08245043929c62c2855694c7051c23b849c949f293c1544a5f9fba19546af4a5984960d0409b8f8f1b3e0222527c7a30e512806053813513911bee23e86fa93d70ed40b849d7875e0faa4eacf9902e1041e1da810702e1254609384bd1fba1e046de47798ef21e824a6c279013e0ebc15d494b805e047c4a58d0100fd05ae028816a929711d408f848a84eb014c13a48c784f2027a462c129023e311244bc12918d11c666a1807e8daf11d42378b428ad70f8c10482be86e714e474a4365824a39c2161c4231eb90b0629c8271044106de16882cd0221040608f8c1e81fb3b5c07e8101036e092452c41b78202089c017807b0de21c7407e8ed70a720b047548d57036e137c4f181ed0b761024296856508861b0c03642c181fa040476b824314bd06ee29c856481fb10c4080822705920b1c017807100f61bc4374871d0daa00fc0dd82c10136055412488c501fa355c7f789ea858306ec0178101044e01ec378874905820b0c124894c85870404113802f00f61bc438e8d571d9e15ac7f78a00837710c40dd82c10dae0dca0ddc2c1112e0404113802f00f61bc43a482c5058614e41218ad106ca19240dd85bb0ac91b5e121810085830934080c1011dae0b0452f86d714c608bc16282c3005e04a403f86f10e923ff41b28a710c921c6236bced70582231c0808a5f05920b1c017807101fa293c36b807b0dd21b5401f804313c625262048bce918f3b5c160810114be29442b58a63058603f40928a4f026a1b5c4a5894905c2296475484df1e691b5e1158fed14b115ae0178d248717069473143618dde0d7e67f8e4a85830d841af843102020dcc1c584df05823acc07e812915090b0626f8ea905920b04163802f00e2055404d8017007e1b5c55686ed022a01ec086810b045e11fc32289d71fd62af21c5c10108620d7c1b083730716026c0aa85390ad6192407e8e7715090e2e1b082c9058e00bc038800f003200fc02886d70dda01ec117903e86e701c45688a7d025205547a48aac86c30dcc080843106be0d8426f8ea90716413a1b9c10108620d7c1b0837307164102462c0fd14f50e2e7e2835e86e70b14161822b1e6a23141b988c686c30b044ea8a7d02620554053809b1986003c00c805312a235141ed819886bf0e2c0178361112e01e437687591cd200bc03c86f10e920b141af8a9f045e39dc7fe8649156615b62df856c86bf00bc03c86ef19fe1bc43a4835f0a72159c2b585bf0c923bbc057494d957a0d7c54748978252049454f436182020e2c5688a9702523dec37887490a723e8c16282c30ace15ac2df864906c2) (ReplayFast.packedGroup 6 0xdca536c5c717e62cdc57e8c1514da41fa844c47d1ea939060738e40a01f34ec7a14ddd8dce37727d2cf55014e0d247a18eef88fe34ea678c7550ebe32fc3738e7d19e21fa22edc5db08993afe7e286e09cf3047c7aa8bdc9c1f16f473c4b0b8a7202f42c18223003a383a536ca6d1616047c5f24e2b80823e9402e80f5201d383e00980ba9b6b052c78248c5806a01ac75f806c84f70ec42c841bd918a06f46da827a918b06f413d80370416089c70e85c70812334466782b9057e38b456b83ad1c2d136e3b090a084f706f420485c7118a06f4105854309b509de13b827a918b06f410585430b8e10244624db5998e38aa656c4cb0885136e221806d09b636d21efc04f041638b411f8e0f195a0afc7028e1707be17543154e2d8c36185c2954db59b6a42244864e1d85960b3c0e74d07886a059c04d4b6387be42aa1e7c26f079e0ad2547c53d1a0d23160368443118a136e36184da918b24342a6891084f709ec18442e9999215cc7bf41bd85d206f238ece9303a106f685181bc85d30ba409281bd0402089c70e8eb285d302344628eef037b0ba4462808d005e2a3c5b18cfd0ebe1bcc03f8115086209c404f8cb9002e003c02885c719fa1d7438e84e103792d8e46282e9151e231471682e9005e09c45b187189e830c5c15c4b638246045c5ad8b3d047e3cd2547c431044e08e44fb89f50b8e2a3a174cf411c5a425c462802f05d201fc37486ed0eb233f459785c716c642a42178dd18a7a3a6a5b1c8c5005e01fc376875919fa1bc42c286e900e214c4215873908da37445ad909d16c632fc0228eb916ba10b426587c49ba32314017807f0dda1d6467e823f1ba142a66828b609e83425c462802f05d201fc37486ed197e1d6467e8f41165d0ba6462808d1a0a0ba2716c8c51c59425e462808d005e089c11c823b16962d6c59782e900f21ba465f8f411ba300bc75b8f3516790ba60928b4a83fb07f44a68308837b0ba40f684b51ba206f2174c2b9057a345c05c8ea706420ba284ac3d90579374e0f68dd2a113152448848c5918a350282ec2cb211140561398d7a9bbf00bc2ab82e11592137c00e83ff13921d7c06e86e7127d231676388c4952704946ef8078918b089c4628a930b8e080484b4a93811a341411d88c504022a4601e802f1c06389c69284df17de31a454f8aa307fe10ac82e48c5844e34140468a91152a171c4628beb08622a3e1389014918b02346828a93151e10947e288c49e6b3d5420e8fe69c5b02346828b4a9ba708f41388e2d1ba63cd2777c23b040234945a747338d1e1cca3dfc66f1bd61a6c34f8922831717342eb86191ddd023604690a90f7e42a42e3808d0862027c65c8017001e425415e8209057608fc0c58440a12b062484a47bf84021efa856c5cd0bb2185c27985229d3f0b3416782248317063c0c58e9ea15708042e282be8f6304b43d850a984e2023284ec64f0f79413e8278f00a133089c84bc2710571358e27090648f7f1efc1ee8d62a12b0f741f1818d1d3d409e32687bca00f08fc707452989e614a2208c4111e3b33fc2464e518bbe198a715c1ff200d352629885970aa1321e0208e5096173d5420c8b0a96070b6c1844af5803a004c06048c58dc21bdc148411d84023492046c08d023a350411382390b8e28fc4628af507ba0aec15f826503da2c0c0208d6f12821b7a581c3dd0b8e00bc0388b0307fa2d843aa853115fa0e8c5ae4af5847608e42a18c8716b619a43268f0109861d544928761099a1f5c64048c58b8e089c51f823b0a86080438f82bf0572321c1e982650cd2380c1368e2b1a922bd4579864d09861f0449288c5007a35140c88ec09a9300bc2cb842b125e1fa42a78d489c572dcc2cb864d125d344616582cd071d307611e82b89803102480849cb847a28fa4a5ce931a2218aa3d8c0a71c55047604685c7023a252c1138239047628fc6008bf907ba2c0c15d8bff04ca165c2988afd17f6387c3d8876513952bf62668472929704740468afd1295272e59780432129252e0178c1d0c9a252c27089cb19f930760178c01183a0ff4270909697d313342214afd823a023484f8afd07ba2c0a4a5c64d005e0ff4261875b129633fc5ef848715f211bc5fd4b03847e2c0a57ec02f17f22bf42708cfd0c9a272e26190650eb6103c79b411d8b8e0234100871f023a089c11d8c87147e0ae45998273182214c42cb854300e219a4780864d09861d544e583a3099a303208ec5c704021c7c08e806f213e2cca037c40901d601ba581c5b316051ef62cb8ec8823b02342e382010e3e047401787bd07fa1d6c3af8cff0de62fa403f4db78f5a30325f4c11f0c9a130c2438be308de2be460647bd805e1ef43af86f3025201fa3dec201007a00bc1ff84df1c4d047601780af07fa1d543af87610de601fc08e8be915f21eb460c471f87ba4272367c6170c321b4232ccf1d0dd1155e128902682b3056409883411b6d137621580410dd21bb465f86e3011e024438f805a88af1724853408d811a171420490a682bb19bc367408da13202342e283e90f7a42a41138239047627dc4fa8b5b09a2429c15d82bf04de14842868519062e1b4436984dd0c6e19643458457085a11e40ae84ae890b01c43ae87550ebe161439c86f30aae121403f50a99a0a1ef41f48b6109a214c40388d8d213e1d545ad813b2082)))) (q (q (ReplayFast.packedGroup 6 0x26b634b868f1359274635289d0a0270bec2f3845a9f8f00bc681807e9e3f3c7c0484fbf806a3b027bac6ed0eb236320f3c09b013e003c0f38d4520ee15d2770c453097236347ba8e8a9cbf0d940928ee10f1200043798f3a99e312046784c998faa397c64c4fb3822a3aae01c8eaa827300e409c8eaa9f4732fc6744f71805e01c423a87390dd201e27b7c43502ce2a4c109809e957b14c42cc8abc802702140098e629c67133c7194ddd9e0200ac0208ddd0ebd1dc632f85a88c6319a41f889028a8b16ac22044d789ae151431887709ce3009c7224e61849e3ffa09bc137202d041e0d281069ae710a42298e611f6d355e3528e708e470b5439181f28347029c6ab85db1e46343c01b8e171ae602d4073830903ea068c0ea80230c0a36ba6b9c0a70bb63c8c6878ea71b5e35ca2edc5cd0bb53c8e2f385d508993c6e01e82e103ad033606580cd01353c0e34789029ddf1efc4934ebf8c9a359274fc09d0772026a253c4a70946107a03cc11f00f1321e02081451b6600146434e9d8862110231ac0410c693a3e2fd862a916322ec45b8299116139e61d883ab0c8d042e16682d102aa04b40854e438baa179c16582d1089a03026ecc035089a3762715c2cf059600f40ea4e11827a09826ecc0eb1bb1382e17c82f71c1536b613282671b59382e29c828d1d3d36de16782cd1d2d36b616782cd1af62c32699ca1b028a34ca6d2c2271af136561268d79859e0b347b74d3d87861fea411c3c31045087617c82f7059e0b3410e82230a7a0a32479c2cd059623b647688f306a6240a69bca1303de2b2a487c2cf059a3dc2129c253121d34d616782cd202934ce0a182cd05a2286c510814b022611f451b41b785ee0bec16682d102163c6c0db4d1d859e0b341218f6e9a2308f4487c1ff121d16b613e84370a6a16b42c74d018072376267dc2ed05f603ca444c0e111110c9605d83250181242e4858bb699e3029c1a28d9494a7049c52942df85be13bc0e84c259a02123a5c0c0a702812d8e01382e1007a010c705805b03da03746d68ac8961f38443af4b0b84a22d8a554c42308a61eb433987918ece1e4424d4a9382ce1bea548c0a71b2929e623a811b1bd129de2378a6d9e061eb2531c1671c6d295e3268d4894a719542474a3f89962ec2250cd351c850d262118673097e114c25042c184860b0208cc02d1f6503e6229814714c611dc08c878d0f1e1c0c3b2834901f105ae21a816a9423288c5108308929f09c4747490f806e3872485c673177923de5868b0f061115ae2e98d368aaf2aa455583088a5708fc10f44dd824a34f21efc129023e310a1ecc425190d0e3e137901286ff04a40928c6686e711d4246435f8b7a0ae4707906309ca1b0c0f4852a869300243ea42e58c76079c18442b782521f02158ce191cc50ab6053812d022107e6121856883670cdc37d41b182760f740d041af85620ab410f400d801a350207ac5c106e5003600687c081471944247400d8252003202ec04115250036766822701ea003402e8aa51542082c2e3840905720afc1d688c480bb089c51f400d81ea06f4017800d03da028c5a78bef18ce01042e38e9d00b9028e11382e503f208042e3856b0a720dcc2b484eb0a32253c22b86670bae1784687863d0442088c1378d451f8d003607a8227037a00bc14781b1169e2fbc6338a9f1546003408a8eb31b4a01e426f81b309ba39d4634400d81ea2fbc00681ad152100360de8c670b8e01045508aa5044e00bc0388c510a720dcc2b484df09ca13ac1ff8eb30eaa1d7c65f86e71cfa24fc0d780dd0daa028c1af8c6508521fa4006808f04ca308c0a182b70e120d2468e837f19f63f1a1afc4251e0a00340a18d79184506c611385c703620b962e381bd005e303c5b88f010f82047c6788c4308522be465241b1a06a0ae4132802f06e6137c1ff8755197e1d840d884250fd21f5c5b741b19b6e2cca07ac0f5006a089c10585c70812334466782bf07b20f7a07ac0f51dde03d473c80f514a60b940f685c7044e00bc29c837314ae15a426f84e509d6141428b85190cb6197c1ff87550ebe1d8437381b11cfa0f740a48a11121e24344858d3311ee244c357857117010b9611385c720b203d4529802f0a720dcc2b484df09ca13ac32d83ff0eaa1d7c3b086e703623d541a08f351a8e11fc23e822304de05cc16783070bd106c629c8227005e047c59d8a7914ee24fc2f48daf01ba2c2c223841f085a1eb461240f594a606f407a811502762d4c6d28eb303da137c0d9855718a903d652985c7037a00bc0d880f503da36945a983fd15fa1d6c1af8b768363294c2e38227037a06c40f68a6d014e3d5479a83410692105420e847f0556088c1ca838f088234440d582e50bd2198c2688aaa9bbf047c6134a6d837a00bc08f8b451d7e39f20d8c5c7044e06f482c8aa91556047c6138f551e6a0d04053841d08fe120423e826f1e9e088c0b980130356032c79140f5844e06f482c8b531bbe36947df8eb2801b01040d883ff0eaa1d7c65f86e7011e39f407a81af001906c60d981b11c55294e0de8a6d14a63bbe08a8e7894a7294c0de8a6d1cf3171c7d1837294a706f4536907f14a6295e2e38f5506e6105428c86da94a7029c2e3822720b2295c5298e7906923bbc1b9507f8b8e089c08f8bdd16560f7415f8f0103da424a74ec6e11d3a) (q (ReplayFast.packedGroup 6 0x11d461b8d0702ce2a4c00d8df1013d39de6ce8ae518f2325c0188fff1ede093c61b814900ea11d4270907908013976820877e9c8b331464b4c6b879e325c6608c03081231aa0a3c46f097a39c47f08bbf028e39726f9c02b1c8933062048cc118262efa660c0450b763f94221842d096e031c2378df318b63dec6608eb89be741fc05786731be513c629c82490a7606942b3856909e213a4158863d1b5e17a423f841e9cc7346c62d4e5da03a30da35cc02b1a0635d22d6c53504fa16b4281809f0b221ae42b240c3808a10940614df38852371622987910fad36c62188cf29b333cf40928dc49b13052c1d245ef8bde188a6b1c63f0d0534e62618f6a9a1713846854cf783c20a32671c43719ed19fe33f83b9096532966f9809a844314e41104c9f8c8a398a633c7d71cd633f207cc42101f1318e78e87a6987f3f342474c2b99fa2f1c3ad840f1b112f1e0188d6294ef108453b4b6d8d92134a2f1c5e30ba211323f1cc670c4519de2b886770b461eec3f14701899611ca130c13f04c11b9601c8cd71a3631d43728b5700724074041901b18560454057847521051b9668d8e13203a406c08a8c2b015e11d46098c750caa12343c1875919fa367462c417f82361c040a2800502fe1b9475a4a85950a346c6318bc7022a04cc61f8c9f16da2dd469c8ae8993f2a145e38133187e11d408a8d1b1e1e318a5e3cd19150b2f1c7ba8bc71eb22a1464f812518c6047c57c8c3e994710b4266816102d6027c2208c95194a1172650c0271cba3dfa605c6f300f12a166718bc71a36318c6058ca30072021480e901b187e02bc03a8ca108de41045424c0b9b32302c6718bc71df2346c6314d9999c62f1c6c5d01b15c9351e7358d8c99c710846718c631ce22db477c8c0b1c62050c7704ce3805e114c3e084b91b1a1dec08f875501ba30fc3b08d8b19c534e60a18e311815342e11c8fc6871714e41c54ce38fae302a224c449088e0442650c24f1941128623a811b094132ae0998d92994b177c23c89d10965325625784b108f62742641c79f0f71319e7c985a298870b2c1918308981f17c469c8eec979705247ca89ad177d004e12780128a8b16fc6cc43cf885e151211fc23f079d06260c48e7696e309346a3457f885615fa390c0a70e410b7e10282de92d710244b54af18a7a2bc2577c31d1f411ece21387b295db18fc20f43df898a3e0a0a4c14907be2f2c1bf83df0f822f2a1efc14918ce0f7c5b88e13022a2bbc6078aed16eb05145744aef9c2604546338e3102862ba4576d01d18852ba626284751b9a3dac754877e87bf0524633901d1a32310c08a903682930f7c607814916e22dd464a802b15da2ba478087550ebe32fc3738d1b1cfa2f2c0f78d41084a0a42575c0a70e42068a0a4c409202210240a480c708de2dd464a83df181e338c655826720fe02bc25f859b03da081c64180311a162f2c70981151ed50f7e5778aeb07be2dc4718840902be056c7bb8db1031e01b21efcf01194a1d7c06386f307be3a8a652cca5209e2dc2751cd1b179532967188d7d0286031c68d8bcb179310847704b7596ea2dc4768800d200a2f2a5bacb75181e00345e48bca96eb2dd43ed8bca992712540634c65808a19f421980c38b22163413284f501852f266ee8d1b18cd2dd6006802b00862dd46338fe31c8a1b8406386eb07bf0f7c7ac4b758862171c78087550ec21eb45ba80c696df10a4039873895cf0a2432e8574929b132c063416982d20d1c37d43df86fe2be41ef45b39ae2014413e85b3129a3d02318c5311e0e332a063c0c71792346c57385c30b7602bc652864d19260a3c63283c90c612b9e57380c71792053c5b78f0100861d7c3738fe31a363192653c40919c51cde2c687371bf1320605785c3087d303671e8fc50ded2b9e0638bc9192610c42178c0d194e1f3c37b87a30eae3c045b790011d462b9c6404ea3818e2f24649842f194e10c460687cf0dee1d5c7808b6f121b091c80040c7921a031c3e04e7f8c9a24426bdc2271a8134861e480ae921b10246bd8ca5121a3314653490d9af632942dd8d21121a3094632490d8812324c83f890d015d35ee2048d21192608cc6bd8c6520fe02bc671859d194e14c40178d649af734846124d6f8a623e1a4a0c2671281348664984091d9a319483f8f9f015e338c6528ca70b7624362cd890c9993099c73f4c25824a3dec2628c249927324c664900b179133266648ecd18c933266648d1b179133262e3800d1da22dbc0138431011a3c04652875b0ebe33cc67f86f3096e031c247807f0c92089c7ad4c418472165c2988ebe95cf33b41278ca495cb10c46aa853d050e006400d841f013e04246bd43a588563bd218dc40901a9031e5b78125023e3c043af86e71882319403b80430056031c212805b1a4203746c540c798823194021802b15ca2b9c3aa875f197e1d843738405080e016c6b780c701ba077418d8d8b181a332478283a50e19362e21881551b163b020e0c1c11d452bc611f8af0a0ff102480ac5c3214d3e7e3268655015d376e1228dda915f0a84457419981d604ec0cc4119825204627b2c02d00f535ce23a84b9029a35ca38cc02f0e3127462c383bb0d0926be008801700d526b67b28f9e82eb0ee40ba494192821e824d5d05b135e26ac4e889ac935f1a5c34e8691135d2746357869b13a1) (ReplayFast.packedGroup 6 0x6fc0478a2f03b627ec2ca8add1b3a2ae40148e1483b716ec56e84e11b3a2ae20dfcae10a6206fa047c595011e076c2a981be83b700bc36c87a4811f023c0dfc5bb15b9023e02a808f12d637a2047c4df011e38ac6f4408f93f607b469f40558b62178417c82f7059e0b34168828d00aa06fc5708a610856076c12d89fb008208741548a2f1aea1ba465f808f0286089420b841d022629fc76d8fb515322b6426684b30b861a12154c4df15ba36ac6f4421d837e16540ed8add0b622b84298825b13f63c9c517821d0496170c6db425b8b6206fc0ed80550b2a2b7412d8add15c214c416782cb0aa61eac37982a915721f0c1428a2e85532b742a987a50eb233f212dc4df09c2378455c41db8b62382a0dfc1bf05f216c42f28500837f170c0ed805505f20bdc2d8828d0b2a0bb40df8e0b04b614441f685f10552284c1338508855317542f086650552242458a425b837e10e40ed80550b621654288851b0be2096c50582a91619096e12d8a13142e099c29885291bee277480c89f484b70bec2f3845d0552233c2068efb04b62b2a206cd4114810aa60208267181e103415381ef055117c65378a690a6237dc7158a5a8a5314c44738528855338f437b86fd0dd61e8c3db8d7505522b348138ac685530aa4298857f0be229246e78daa8be31a543de42a9962228ec1e2803b0292096c70e41bf83b60bdc2f085b10d0a015417c828d0b2a175417682cf059a0b2c2dd81bf043a089429785f104ce36b45098b150e460aa452087c3049634dc1f6866515e6193c4b842a99426009c6b2807b0c9e1bc4579872d048a34dc1544723852a0f14579824b1482009c6b28695118117c617c82f70b620a34470452993ea00b46b28f650de21cb43db82a70d2a15fa284ca0b142e17842ea82f705da280c1f686650a11103602082f705f20bb417d87290e4e1e8c65f8e3d012223dc58a840d1c9106fe2dd82f70b6216541768a6f14d229cc4f28531037e0fb410e824b1436009c75f41bf8b6216ec2ca8a6f0bc2175410e852914b609140df4529843a27940148a690bc217542948a1b049606fa294c5311d7e29ca0edc05503b616ec2e184090bca175429485618baa0bb431541db80ae01542d880371bc238742b0892903b507ce46d834f11b9076e0d682f905ee0a342f085d505da0b3416585c30a1e0fb433281db03e625744bf89851316263418785f50e4907ce16682cb0e660c543918983131226544c9834f0be207ca391c315059a0b2c4958991130e26040ee83510bea1c8a495c2cd05961a946ab80af06a225f2399c95b12be355c4b041db83b60a544b18af304ce29920edc2f70bc21a1416682cb03b626c44cc89b3133e26a44b9831d0bda1c961a981f383ba1c8a0edc7331206076c16682cb03e6265c4ce830f0bea0d4c39141f38bda07cc34787250fa6348a399c2cd059625944b4896f12e20d4c399492980aa00dc1228e1c9213341c57948e7848a0872284c3c50c9e26320dfc6651af901562ca85b10a12144c28f85c30b76239c10382f905ee0a3417d8055059e0b34168821d037e0892473c2f905da0bdc2f0868503da0a3417d892911ce23dc56584e11211239e473892b09c2377c52d492b9bbe29a2494cae115722b7427088e79252239c2bd892a9bc300dc6f04dfb808a3e8a6f8cabf03de280a6f4c4e11571377e0228c0f884a099c78f49678626303a4b1c2cd0596259c16682cb06a20d6c4b14aa1878a0f245504db7950a17842ea82f705da0b3416583ed0cca2b4c32788f111e5269e50b8d07140526866db821c933717842ea82f705da0b34165834d0c9e0fb433289a713360d3c4d04dab8076378247ac64d138123c6478834f11e935f65398a651a0f0f144794923924624943478926990317048318cf28b730fe420d84f30b723202660c3691bb5325e3238dae990f1a3c4604c818ad213ca63cc3b10d0d31ae1d886bd07e5316e5ea823319652a460928dde915b2a446788e8884eb0c1413a48a9901a1fd414b87f086770e8419d48a388ba11e4259449980ae03ca24ac8a5114e1a3c45141f3863a076c0f94493893212544568493115130de6fd80c6892b125424b892098571724220491d82362f8a24cc927123a12644554c03847a36aa5dfc6170c321b2a5b2c4ed0a592b8e0cb80f295ab06f40a44aa588122312068c1a900a603424bbc127046e19546154949929228ac0938a34929304940948aa48a8f014c7d840659c963a643ea405d80ca2d9402e845fa09e031a02ec05d18b6346c5df8af91f9e30da032cae3177e00bc1fe875b0ebe1d6467f86f300ca017462d8ae3177e00bc2668d7d180601c457c8c3708ea047c2128c6b0eda123403f854702910196032805d1802316a032c20700ca01744a48c5a80cb012c6018065009a031c571845f08a62b541318bcb12ed2b8e02e8e62828f03ac7df405d80ba3b345df405d80ba051c6018e13203a04545ba8c3680bb051c6018b6501c210946438c3700ba40745df405d804e017256accc11c89051e2188d07018e11bc0a38ae3177e049456a8b651e7a1bbc67f8c79029237a46404c799a0e051c2188fe495ab341c0a38ad515a603520a3c0c7028e10245b24ae39ffe367463c8031086210fc2ca8ae5192e089c1278ae302911e8682087a08abb15743344d079cee2efc2188da308da))) (q (q (ReplayFast.packedGroup 6 0x9666708e4c84ab095459d855704b21704204820b088601b4121835e84ab09542a98c1e84ab155c20b82548aa7155c2188bdd0aa615822abc5610aae2f742d6c94f04e2006465c45578af62cec2ab8553183d15ee20486da8aaf1b6c2ab84091675155e2ab8e7317b9155e4a2825918523a0c37b87570a5109662ab842f0b8233cc25b800d172a09640438f4b1cea045432484df187d15868058b948aaf10bc2e08db10b5a339a2a9c08b001a3a1461045299b1a2e52289c2071a491446017811f0a1311d47b544738cb617a2238c89511420a8444c4107807a041a206c32d0d923a3a1c8c3b91ca90b3e1dc8d5e857f386c82140d98bf6311a069c0d901a50aa63cd873484a7103c25c848681d303a4027804d20e103a6034806b03f603a20f9c4bf1551073e0e7825300aa07cc15441cf805e094c0df805505f20bdc17682fb057e282c00682cf0aae39c47048aff0dc2073c3758a911eb10b3e0068431005e042c544811f08ea34e47b58b11096e30aa15fcd1d00a90aa668e8a3a84a7015480582bf00aa06f451381bf13ba094c16582cf143634cc1548f1309be0872167c43100aa0afc0de8a27037e27741298543007617842ea82ed0bce0bec22080f3089a03846f98939128628dc2a684cb0cc6251a15fc055011a094c16582bf043a0b3a15fc1bf00aa02344ee803b0056094c2a185e50baa137c27983ff04021c7c3ae82bf146616141f48a491a6a193c6a48a4084a7015411e805504a60234167ca2d09c206fc02a808d13ba00ac1ff87550ec200ec3d68afd146d0aa64ee8a2d144e286c2708d331e25096e298842b0ee9094e0df8055037a27745168a2700563af467e421d840207420dfc21d00aa34740df421d9a2201520dfc5e50baa13cc02a81bf0ade00ec2f282f90812082c65441bf837e00ec216814e83e7402c02a41db8caa30fa0dfc1bf0baa179c6ec41bf80aa06fc69a8aae837f01540df81db03e6052c2f382fb08b6015476882f702e6087402a85e50baa0be417b82ed05f629041298ee508a613cc56588f709c2256210ecd3500a907ce02a8ed12016286a0edc0551da200320e7c2cd05a211f47e441bf9a6a2c1209ec67d0e29025e0708892810310245f440558102298421880548103020417c82f7059e0b34045828d044a105c02ac0550076053a040c055007610bc0a7405580aa3c8c4fd804305da0bec78087550ebe1d8437987d515b2133454c80f31e7a3404517405593f601548278ad880ab11cc01dc0550b8e00ec0408add027a2ae411c8237145e025c02e413d80aa089c16782cb14ea015411382cf0596144c047c03d039d00ee02a82271af2023c01d8055027a08b41188a2d157e025e2e38055044e17842ea82f705da0b3416585c3012d04f6047803b0b8e015411385e10baa0bdc17682cd05962b1c51d85c30452052404bc087027a198c1f98390811f00ec02a823304563694563403b80aa089c6bc8055007608cc11781491a4a144c546403b80aa089c16782cb0076144c53a403b8b8e015411382cf0596073c0e880250076137c51d89a11482170c52483ff0eba161452b40819b4a01562e385bb00aa10c42d885e105ee179c17d8097161a02042e186851622023c0b089d3099a117464a408f8bce0bec57f845b0ce6114c4904081812e023c0408a3b05ee0bec17c82ed0aae01542ca85c316220f24017807b0de21bb439686e3054e09946cb8e091415025e2e18096830f102421e40979a8216c4040808f00aa16545208a490a62025c132818703b606fc51b8e1f0f5e1e8c72441bf9e62003c0df8f7683b714c42668a371c3e1de4813418781020bdc04782ed07e6289c52483c90bc217543318dfc812f02042d8808f00aa025c6cb89dd148214c452482f70bc21a1421885e505f20bb465c809f0a02003c0df818707e6289c1e489050af623f20c3c14305f20bdc17682fb02c2055451b8a1108ee061a0dfc5950596144428f8dc11bee28b204bc0550b6229042988a49011e10c42ca82f905ee0bb417d809f0846025c0b08155146e284423b8e1f00ea41ba0c3c431087a12dc7f0409794920bdc17683f3144e0f2446f4081a0363ffc68c85b100aa023c1768d9d0862178417b85e705f6020400d8097013e085420f818707d60fb423884d10d7e120c22e84b0830f076c17c85b100aa023c0c382ed041e06fc4798df1116d06fe0ed82f90b620154047818705da083c0df83c512c6170c4d381ef1599076e2f085d50cd506fe02a808f0bc2179c2e180af154211c46518482812f16c402a808f1b3a020417c85e50a02061c176820f0bc2175417b80970312170c3428665037e076c4b180af1a362a820edc2cd05960a540f98df0837f06fc4798df0837f0b34165895d12d225b44b2897312e215ec1a98af28103020417c818705da083c21885e50baa026c6ad84f3031220242e181bf09c2282c0a48b11078a07bc40f41bf8baa17843328ac7157e2b341e2864f1095061e2f285e10baa0bdc1768e31009640040198e130312356c123824b09e620240ed85c320561a145668665030e15840df41db8bc2175417b85c320561a1433281870ac206fc2708b10837f2a84424884b0d1e2132047c5b10bca17540df808f145e076c800890f048e092c56e8ab909e62b4c2e184e113362a120edc5b1037e023c517890f0b62) (ReplayFast.packedGroup 6 0x1fca239c70f08cf2a1408981eb08ce02ba149c2930e7d119e1f888228527005400d8293199e2a12149c11303d61ff43f98439101a0a7c149829d0ff61fd43f8832908e511861fb880f08ce11843f580cf10050e6601080150036007c40341139af61b940f58bb10ffe044c7848b28822735ec37281eb176213141cc8419002a0fdc00f844d0eea3a9c06e87ed0db6044c390814303462ef401883fd0ef61d542298cbf17aa3c143a18b928eeb045409a8ba315d22dd40a18e3117251db608b87c08e87059c089c41902251b7e69d85648733006c3a1841307321b7a174ccbf0ec20ba23a9c413087d1b7e3a180150036333c37287430ea616541fc801b08262ca436f8b931972026c6b8909b03d23eb42b88bda8dbf1d4c3ba86df0ed91dd62ca86e50836104c65f87611d360ba45ed476d8dca07ac7e08bb08e8702bc37281eb0e862a123a9c753150a171c4064753815e1b940f5828f0e870fc46bd8d3d17611cce0f185008ae3202c2b888128dcb1ccc0f586e5002a020c04290330ff51b9639987430dca02ba3a1c0151f091b9654283c30dc91cd6415835310751cce00a8cd48a0f005404283810105124e2b385691c3234ea1ccccd3001907ae3ff8d1b0e6a00541fb801f1e46343c22685db0c0a1804304876d1d4e07ac2838493032e0e62249c02f07fa1d7c37983f7019e104c22085c70b6216ec542839907a20634342875300f6124c62d43999af60e62283c0af02521d0a0f5c733005e0ff43af86f301ca03b420c8021002a006c209801f021a3da4390818f1a2e0c2421e8441001a141c2dd851f150a07ac0ea807b1f2e419c5e5476d822a04ec09687438836008401783fd0ebe1bcc836807e8e6b1ccc00a83f7003e2ca4021802b0e6a11347538f0101ba2c3a39ac1150e662ca4015804307ee1134059812d0bf63c040328ba30eaa2f5423a876119463dac5c98fb708c6118440a47338e7e1cd4399473f8826061a39ac193099a005400d806700d214841fb84590fd6203c23288028e6700541fb801f01d64032398c81910760d5c425472985e6352a1a7c34f06b6254a1bac1310e51044e00f810d06ea044a394c15516e11c9e75d8dbc81f3130407c4725817a41ec05c47238b7e134474e470f815e08bc54246f5915e234a36dcba302362ec2249c19d09260f8463c45b3885e16ca0d8c32f03610c4e18985ee8da70efc2ca82a11161168e0d28245205d02ae49c846712f5013602680aa8ae73f2c3b6452b888e113226ec3af075a027a239c3ad05560fca16ac2ab08e50aa616a82a912750f2e35482a1079510ee39f87c886970c841bd83ea862315cc0e28c830b450b5e21d82d682a32bb41a540f781ee0542050cec301410b5e18882d688771cfc39842cf86420dec1f6416f82de275a051c4c7014509ce03a907c84af09cc2954175822a13740948b41005e0b3c0468725168a095c0ba84b70e5219247ad42cf859e1bd416787270c9a0b3c2ca8b3f005e359c298870e859f2cfc26e8129168210ec5a486d3168a1b6c01782cf09be13845468b3c8da704a45a086d30e451ca657e86d71fa51c8e59f8b3d045614e41268cc70acd1b4e2768a8c8adb09747ad443b967e13740948b410e522d141f084d10cbe1b4c391843b1a821454113856c8e5304a45a0802f1faa1bb43ac802f19fa100477e8b3c859f42442ac41b183c20b3a0bad0351b620f740d88257057605d40ce47278b762d12392c5c1011a2d12391c42d08622d0c59587159a8e1f5a387c5b1168d1bd62e18b488db3192436c46db8466023459f46d985c209147f846bf848a3602335c08d029115b632f856c8b53197c12685a88ccb33040eb465b8c021132327c65b0cc236ba2f8c46f0c9a3ab20d4c1a904fe1c222abc1ef0052155a0a8c3a10fba054438787428bcf0ebc0b945e588de109c79c454188de2dba158c2b10ad113ae0998eaa89af1af434244738652078410742298202089c5d68473029208a468a8c5488e7040480d8bac82030404119822f029208ac62a8a8d046604041158c55045e05242898101005e137c115823318aa08bc0a48b5307fe3acc3af86e7022a089c5b143439a4a02940fa42618a820d0c6ed41ab885a11e420f410184c213b413084df045608bc7598c51152a089c6bc853909d606ac080435f8b7613ac239856883570d0411181ab11590986113853919bd097e2f984d684ab097c1af822704aa30845ca822b046608bc60f8c27184606942768f1a83cb0794146425f86be09546108261184608c4114825f184d098612a8c2106be179460f822d04c2309a2f2cd1f06bd178601785e08b4f263c82489be8aa73a7c0b8425f84be307a294c46f1c960d74243435f8aa62e541af8b3b005601ec37687590a51158632a8f791e010d7e1af8c1f121a2e542b08c29005e0d7c60f896b0b6210bc5ee8ea104ca06946eb853d043e41a42c84561805e0d7c60f8255184201ec3748cbf12d61f3c5ee455386be367460f435f8ac230a4217835f184e169c0a785528bc33a6c7c545538aa62cea2b0c35f184e154c59d803104aa30847f78bdd04ce3a846098b948aaf010437a455384aa30842a98e851729154e1af8e61184d105e23785590c9a12ec79b87a686bf095461084e119fa1d742c28ccb18520d7c6538b3a86bf095477d8c2084ab095461381bd0ac1)) (q (ReplayFast.packedGroup 6 0x145c36686cb101e17b43118eed063e1fdc3f582cb0392181c0cb85b904ee0d2a0f1c811018a078c36086bd06750a661fc873283c7204406283990ff60e7c0f186bb2135078e3fa880d05320e74062868d0836104c40785ed06320e842c781e30a1a14143118f9305550e8618c85ed018a1a3473d87f906a21d3a1cfc399018a132c84d40d788ba035c259439b876614ea19dc021002a006c00f833a8733147c3fe4359802a020c40b81c304c50d3e40787f90632188c1cd835108750cee2308806863b21cc42188711aae20c218ac0f70d1a2044405880f10121fec3f985ed0632153c26a86230f26138a188c0c508e62212159c31110520acc41343118dca15342a588728527134484d41af852606bc40842ab901a031434683f91012148c2a485010ade16820d7c0c5035e2034346828f082610fc28c85210a1a2024407880b0a920c442d287f50f720aac3e687fb063217ba187c549101106be20d8021035d0a4e14787f110220314149880f055e172440642af95de1f4c36e87d10f7616542f6831d018a1a34209909b087e1f8c2d284cb0ade152440485030ae21b0473d87fb055e1fe2149c0c50d1a0a3c20985c5101a426c21f86c90d76142c3fd88130526202a171c3f90bd617cc2f684f310e10abe18a839b06a20f2a149c62f073e19da13bc3b10925095e1ac834e83570fdc0d541f1886230aa068c27f01a107ae1958ae283d300bc1ff41df88623da2062c649018907762128c6481db03b483b418b9c5a3812089c11b16e9033e30b818a81972044062c113018a032c01080150036007c40786a3100d032e3fe84390196044c350880c819703140f4887a818b032c3ba81dd065a185c062847307f2077c23383ef05ee0bf41d883ab04f636bc7498839107a14042f585f906a6216429080ce83bf077419680c508e6106c010834d0ea6148428585151d2618ac2f585cf019e0ec4635825709ad033e43f882110f221d441c8549061e06d415440cb82261ab414980c503ba0cb408984730d5a077c635828f039e0ec430b841b08320fdc20981eb019e18ac28585cf18f21a14257858f019609da0f5c1dd065a3a3c062811308e61ab40ef83b107de005400f81eb03e20df405d41f1905e1a9c41a41eb85a61a920eec5b305c60abc17185b303d620ac2fa81130e7e211c41f85210a2a142c40f8843108a0c3c0da81dd0a9213540f8859b09f50b8e08985b30e850b160a6825483d716cc749884902261a8c0f58840855f210408986a7108e146c41f40c581ee031415781950bf6007c00a819701750abe062847308320fdc20982af05fe0bdc1d883af0756124c1e8886d107a207425985fd08b620e4432835319250abe15780c50a36104c21e42af855e031419683ed08360084162822306da106c01086db05c50b1615780c5065a0fb41c082cf05c50abe157909a83bf21fc353886c81ef16cc3fd40c58b661fec089880f0d4611cc01080150036007c40381130d460e6408a86a102ee106400f8191032e043440687ef10261fac06286430ff1031606283b102261a8440682c50c660d5c1d0833b01ee1d04248860f0d1216042c3880b03be1fd21ccc399032a1fb2321ccb708360084321836b13a2087a249c41b08320c041d58c9688e711cc089866f0c9e1a3c34c84390925193e34b8691110111ce08986ad0bf6218c348886083d707ac23945b382260efc32784730c9e044c2d983bf03d710e40f5464f8c9e17ec431464f82261aac32786b30c9e17ec3bc8439109d1de608986a910c11ace359851b10a117ee1fb85fa8d671de443e86b310d51de635486ab10cd1dd621c87fc8e8707ac42486a310821cfe21c883e8c9f193c089470f8c0e13ca2fdc5fb08991a3e43d887f0d1e21f2171c113002a007c05c80c1032e0364171427b8836104c1d6827a8567152441242af8566106c01082af043d1b96437854f10f91a66372869910da1a3c43546998d321a8c44246e59102220c34988688db70da411146ad8a361ff22d9c5b311021ac443546a5802a007c05f464f8d4a203a2d9c6a50d5621a2249c85510ae1a3c42c4473907e2154352885688cf106c20c832d1cf20fba0f5c1eb10fa21ec352884685c70b8c434886b0d42219a171c2e310fa1ab444042e38d4e1a8c43d429390a2215c353885283d707ac42586a1109107ae35786a9110107a6089880f0d422042089c2e30526044c0f5802108ce124c5bf8c7503d22a142398e85069a324478d8ac905c2146428b882d12ce21520f4c64f08ce0b8c2498b131622044c1fc801b0826003465c85b3088220340f4809a8c9f171c171849308ce0a4c0f58c7516fe044c0108a8508e63a148118c90892716ec233802f0226106c2b384df1a06119c2498a850836044c2b384ed0ad200bc814807b159a2b3c327870e8927119c010894f0019119e17181130dca106c01083f7149229345ec84930dca0b8c2dd8bd883d307a465a8fad0ae10b8e23381bd05c5119e17181130dca008400a846709be13847128bbc88cf1b941498b2900560ffc3af86e70dca0a4c594802b03d638245d842e385261b940f586db17622ca401582e309be3af41ff42e38dca1b6c542829316523bec5de8a4d1492044c010801503ae119c11880af05c61cfa233c11300421b940f58bb11e36119a39fc2611b5d1b6e54282330226) (ReplayFast.packedGroup 6 0x3458b437b86f60ac6143874b1aaa32dc6d041a3806e03ac3ec812d1d82055c0d1412f806a3902043c24f056204bc04342a9884a0114154437b8a6a3554126837a8a2b00c478642c582960b12286ccbf1cc9141e0aa81cc8a0b04a47fe44fb9eea40a2271c3c9098e0602154c1450551135e210845309723a2a1efc4b90a510d9e09283de85a70b4c1b344838152029c2414217842e199a20cc03d017e2e0420c44d582820302259ccb115f2313212ec25d19d508ee11d823300b912be08f8174857706740d081b10575028617280a0894f0b8409d89c88687137c5468148867b069406dc0a70045034e170803d034a14f41228ddb0b4619b47ec833d05020cec70b83430192034c06d4497889e3dca245c4750915124e1248e8088e700447dc43f98a6e0fe2233c53908cd0dee00c837a88cf09347f343dd849a031a04cc24301310b062c98d0c81330b044a7827100320aec04e809907ba418c0aa8ea488c32be45cb445b95f230b222cc6810b2104f61a7813c84430cdc110443d8a323caa21dc5c51e5509de0d28276883f364c5ac42b1849e14e466c82b0883711b41644419a0ea3c42209cff90f610fe623d82c887ef2be461e43ef8a7a3d4a0c2c12703090bf617e818a878f0df454283c700b90fb617882e487971a5449843b19eaa2c821d3c46d1ea90dc621982e306e10e862378f151b690e7e52c8b5a873b19546bf43998c26185420140a3824e028a1c8c53919e90df61e18d2086f70a1c10f437188663e4467782c886d3049c48e4359824e046c5a0435780ea3c921a7c43305c501361868482802b0054026434b802a156a0a8c01502a10d1600a8e52867700541c842e5802a0b92069c01501a5032600a80c886470054671431d802a339218cc015094d041e00a8106862b00542c44313802a361a188c0151d610c3e00a8d5a861b005431c430b802a18ea171c0151db90b5600a8cf88593005420f4023802a008a163c11f04a90afe74d875485673db41fd42af88f234ea155cc9f04450aa672787e483cb088c1dc81e48533082484a42939ae200648038ae484f7092c57242778a720ac212bc1291c19085e2e9848283c711d412a41cd825a3d3a0e4c2c705921b520e2c101050906d600a80a7007204343908173042e394a0d7c6950d3624ca0cbc045084a36cc0028eb6831300546fc8aed0d0d045e2378e2281ef04946a78254819708941b8821e818b0bcc6e340b7846602ce133802f1d4100861c68d30803f170c2dd866880370bd418083ea802b00541fb865b0ffd005600a88110b86031200ac01b002a007c2a182d5039a072200fc1af003602dc00f80f72136132c1fb84590836008430386090aca216c64d402187ee11343ff40158826007c07b909b09960a4c21f8197016e006c16580b3035e106c20c83f9004200541fb80850ad2045c36685fd0a2a17a415f82b30c8e0d140654117803e03dc84d80b701661aec0c440cb98be2f0c64d802f15223bca00fc41b003606d41bd856906d2007c20c837d0222141c05b81af0196204412b87ed18be2f0c08b8c3a81970f8406541b580360c840d781b50526353418841b580360c8416580b3035e0fe41f582fd04ee09ec30385fd0a02149205bc0b30fe2204400d80b305520c8420d880d11520a743f9837b1dee15940f1821302921fe41ab87ed016e1ffa00dc811018a1a3400d880f0fee259c0da80b30fe2203414e87f311521fdc408835304261fe20dac01b016606263f88811101a0abc407401b8532006c0598021002a075420d8565035e062416a8c7c831302cc0da401b8166008400a81d508361594155834d035e0aa4196903906221b240e28fc30106062400d81b58fe21fdc0da88088037106c2b2801b05ab078c408401b8832104c259801b0042005400f8c891026201c24b87ee838b02cc010801503aa106c2b281af010a0acc0e242ab9022426c30b80b3035e0fe41fb80c50d761b2415481cf00ba0aac31285e88557106c20c8d6885531fc440682a10ff50a662098515087d095e406854d0fe507261fc870e838b1fcc0e1c149135a3e6c7d441978c2e186436640b3902203140cb81e1073206bc20d841907f2008400a83f70826007c84d843f09a2071414c85190a42159436686190776070c1978cfb01e6083c06681c919ee3674546867b029217a4173860b03ae02cc10981110e62095c6f7835883870e644088413087e14340e285190a420aac0e481ad062a070c18e85f3018a1a341548845109220ac49d879306250aa62f9830d05aa21dc41b835b05510b562f980c50d1a188c6ab87d110661e6c49d41c9835a0acc0e181c90a920c72155c399101a0e64209843f0a42203c0cb81e1035e0a64107830b10220e64209843f018a148420d85190aca0b8c0e286cd0776426c265868d0c461f443dd82ab1a1e1a2c2b7830f0b3d0aae3e58799032e07840d78299041e0c8c17688110732104c21f80c50a42106c28c856505c6071436686190d1a0fe41fb860b1a4e17a431688090a92195c39a80c50d1a0d3a14cc3990826053a0f1c8090a9220320e4c84710f6355c41a41c58732426c40880c5032e104c21f84d1035e0ca41d683eb0812106c010801505aa14641228664832f0e64209841b03c6164414c81af1022204c3fa880d1016031434883a70fc21e7c3e681c51012))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec2e840e9832203a46068613164503a613380311d9e183c83f84090ade28dc51c8bd517a2166c2dd85a7136a263c337803501d20bbc1d68e8f052d06462158bb708de12e46068b1d20fe242c6e2411983220fa421581cf08ae075408c845a846b00b4298823909c2121208cc02d02322a142e1860f005a2b6c5b387c11a821b346828115044e08d461c8fa51935116e5ac8abb156e417c78041d588ae41fc542845b023300b430784c315b63634288875f18721bcc08c805d08f2326c2dd81d488f300b4620445b805e183c63d44579782184c5d943e983220fa40c38457181a13ec017842d13ee1b044fa85bb0a720b8c0d58d3b1d1a350222bcc0d163a10f6018864e87d310b42668191039e061c21e83e915f2115c2dd8d411b1a3f3c113875515061f141718479201d115e3e08d050d3110f62158073163e010421dcf010eaa32fc3b08af9173211d439c8f7f0aee02420c3c42d099a061a20ac2d90f8105660ac8b3e87d31f0408f845a855b08b420b4191801a0642121c4d11c7507ce6ae8a5683230a3c0e781f307d201bc21d8613206a1704215807316462f5412180311e02130c3aa82ad03223d1c7e94191947211b423a8b9d025a38e43908ff9032216f2156d0350b8233cc2218c81082a383c32484df0a3230fc82c8c371a5e18f4156443b8b82134422b8cf3048610f470743e983e601bc23082b50052171c1f4860f17a10fa621580730a6229dc51c8f0109c209cc3ae8573173a1614236812d055a295c3908ff917aa0c5c1f4843b04260af2230c5c715f907ce2309035176e01bc58e84b908de35cc0f98fe1172e2ef40a1812d09a238fa230c073177201bc58e846120821d54780446188ea11bc2308bb68d9b10ac0398475023e01e465086e9197e1ce42bb87e8844332fc65e8095044203ea364d03b19f902ce08080b28d832d6403d8b5e8a533fd41d685288c4f171c100803719a210246678eff0886013c265818b1296189c62342d588fa0b5235fc14b028a2e7215acb2518ce2c8a136ccfd164904be0d2823d15ae0ad4137826d025d0ad60d2823d0569188e5a58b530c462d3235ecb6916ce319c5ac46bb8df21f3a359c20716c906ce0a181b285770fa479586cf05751766045800c8b1f01743288a8489e704d42c7436f8b9a1764279836e8c8f3e547c640f9985a03e463d45f18be232722c0c159095d0b6608f858081a30694068824505b240922d7c47d059110ce21985ae83cf05540e68e87025a0d1c20a81e681db026c00780ec8b3f06943238d248353092429d89cd1d22167c0d483b318851ac608d8b1888770c5c21d42b5a11a300c7a682b48d5f2b5459043598d1e0d645a746ad964602345bb466b8cd62c82353c11f02422c82352caf9167d048e02e823b0246317a148cbe115020a422d7c67d0b5e163216ec03d139a167c16e81068d471f0408f8c3c8d4309e47a845bd8b7a415a157c3f907220abc16a463582aa38da162c2c50c691a6608f8c3a8d1f049c09082548d173d5402e46898dd61c0c6cf8f3a8d0f380c58e46838c9207e629c81f881bf037c38643d79a8a0f5a2c7c2e10b1d19ee2cc8abd04ce1eac3978d428cef1954336c4e119fa421c3ae840f14e10ebe09384bd0cd90eae1d583af0df519b60a587271b11199601b81f500cd12162428cfc829b130c2478f330f1103fe23b814d01fd19661178233029101ee1198cc900f5195e753852b017517761e285dc8c9f3c643e746478a720934757428185021afa322c46d0625190e3348cf10cc5117623c845c8c8337ec3aa419d8262067231dc53d1f4e35b2152c02d054910de21b8e908c73196403e463394b20172316c75519f91896000806484af1f5474c82568c4714c46fb4619884229b230ac1a3173d184e018860f9cda1f5a12dc25b1b11182e022807308421f5c08b8e9904a5182612d87ce88271c8420946079da632922fec215059117ee0948f828bf3052c4a8436788de0d9a2fac7451aa115262a48f388be7051456045ef8466350212dc6ff04b517ae6b186830c820b222eec22f1a120a122e8c0c71862075612681311f4902ae0558978834f069c0ea4297934626ec34d89be852b22c414a86d3052d0a5647f829511d1116629c82490ad110de4e6839b873633da145c437051611622e7c43715cd171620a87368a0b08bc28242a982360aa213bc24904ed03de03b80f689cb049444b444b859a112a043ce11010d0976276825c85571074155427585f209d21afc4e506bd0d4e5df8dba85af0d4c16b425b80e6096a13ac30304e90a5e14b88de8b7317442ee86668897191422585e88b670c840e845a59bd61efc77786b11269143e28781ae879723fc1e5892e80230044568435b86b61694357869d12691696496869b126106be82d81af1e0624022d1c8bf190e22f21dec3bd031116863df905a86b723fc480869712090cf601e833c86a323b4478835106b623aa2cfc1a50492075a2c8c3bd07721642086d0530219164e33e84cf0da1163e053803d15d603022c4cf011c52391a07fc0ff001202522c0caf902e9154e2a9809a8ae311d478643658dde33fc1b2455b8e261c443818cbf0f8d04be09783088a9b00d406d452985e20faa110c265044108d611a85288a97385c06d452984560172072c03d05c204ec07289c68a4704a408f8be28a3f) (q (ReplayFast.packedGroup 6 0x9ae215853109422e6423e84f300ba195452987870efe16142988a3100aa05a40d2854d1c2e0ba48358ad6847f08dc34540e9885603a211ec12f009e3b3458f42218812388210fc67b164208cc6649030841705142448edf074907fe236860883f310b42d7412f9bba3034097804f00b607e47808755197e2a7402a84eb058a317421685bb055d07e66ee804f025e15bc04580ff005904be6068ddd009e016c215807318be14c4097805b1bba013c045802d02472e9c3e08d4101ee3b5c09141db885a0fe20dfc3c9037d07562e18cac837f03842628d9882af11f407a41539cbe2d7207ac0f5069607e2043c5c70812110c105828f037e231404382fc812b412c32b404f8bb2013c6ee8094823b11fc2408feb1e850256805808b023a013c020842b012a075208ed00b023904be7808755197e1ce4236847504aa3ba479f411d809e016c08e8ddd175904760278ddd023a016c21580730a62013c78087550e7211d412a83a317561d7c373876100563d740a980dd140204bc5d44153927e013a097c0a71e021d5465f84630ac204547748d76823b022c0278ddd0059013e027811d025e055c4a2811316321704262894501ea3fb40fc84df02a62c8208ec04f128a04bc0ab8b25040200f4262811d1c4e2c8426f812703b504be02781ff051e073c2e384091c5a04ba0abc04f128a0a3c0e7805b145604bc58d409189c2295a027d00b011600b4262804f163a00c410f8b2504422c844f085c7051e073c0ab86b101210886027808b005a131458e821f164a00c4093809193c2024407a8b2309be392c3c28400843f10ac2988cfd023212843ad846d163233fc52983b0809f171c14781cf00b615bc204820b006a110c716804f00d5062e4a680ae82bb32f47fd822082af04d422d41538c92049c61f4139885a0b52097c1ff007a08f40d28d25025e0e3c56b854a809f013c0c58087918a26bc01a808704de410c15e8b6d081a0eac26a40e980e60e82059c3570dee3ca2043c23f1189016e04380b3011601dc074805b0ade03fa087ce6f1c9502ce02d808b010e01dc79080e8810f016c045856f010e02cc07fc03d09da10da059c05b02ee022c09c81d4812b3c042868754810f016c790805b0b8205dc045808703a901ee5bb8c0d1935016e68d805b011603a403d8153012a055c23784b9016630342888b451dae052432c85fa8167016c04580e900f6054c04a8157097202cc3e08511025230ec76b81488167176404ac15300f6022c074805b085601cc51d8b2517a201040158c0d1e0211bc25c8f6b17861d547e98115197e32f41d1852f047a069410f82230166099419b8bd9012a03fc3288143173e043c0a4415781162ddc15d800d1935054e03d805b04ee054c017860f0736326a0a9c07b00b62f4404580e91ae6185203dc08b01d2016c0a98157005e183c017807b0a6210ac6a08f7104763b5c61c415784d6054c298805b085601cc0ab846f09720e8c39d8f390eaa1edc324864d0caa3c045948b21163e13442e183e102ba15fa0abcb23181a2f020a9c26b0a62022c07480730b8e080438f815309720e8c2f287550caa3c043354153811603a410085c7011a0a3c0e7826b0a62016c21580730d5a28e478087550e7211b423a8b9d007a38e41f480a702a6055c17882e518390a9e2048efe84d705dc045826a84ef022c4e580e8839310ac03985310caa1042009c5390025016e68d805a835b2af432a8c6280f3099c29885990afe155481682a7079a1d34308405b890a05dc045805b04ee10b403c81c9057606b4148438b89da124a15dce3d0dee1d5c6c642918a720b8c2d7838a839301e46068177011609dc2428d410cb206b62c087c080f301e481a842d02ee022c02d856f15f20aea03cc08b02ee09dc006802f00b606b4242842b00e636343aa875f197e1bcc373855700821f046a087e9039201e40948265052229ec02e4557885601cc5b485310e7211d43524485811605dc68d826a88b709347d241b5826606d2214c0e51fd1024668e809083cf042c0f34237846e19da07fc42901fd115e2108ed4871709241c5443b851e3e72209c41d0b890dee2d5837a84eb0bc413a41178842045a1afc35f19bd0fa60968412873719046c642bb834a0e6a13bc02d057609a42158073181a19041fd84df15f22c6423a8a8d16423f7c59285bb04ed0e6e4e6824905c60e6c564838a857709ac2158073008a118421d8b1e84d700b4134c2071801037e1868662816713442e482ba805b03a402d81d501be09a4059802d0c1d02ce0598c5c84d300340eac05b01d22e943098baa823310ac03985310d91038e3078c5c81bf1c54629405b81d210b402d80df0b76110425b811881bf10ac06f800d046a064462f40df98aa00bc03d81bd189d016e0748a2b174a289c0ea8b1b0aae2e9c02d8bad012310b407a853905c606ac69d405b9e021d7c3738755197e01040188a251452124421580730a621ce423a8d530122016c134826b01c6037a0eac0e9174a00c40ea8bad075b10b42048e21096e16ec5138a2b0a720b8c0d582c91a7611b42b282978c923f4a0eac4091d9e138467e8ba70eba171c2c2844314ae28fa0c8c1011a81046628882d504a903a61f4811901d2064427d8c0d0d762d720c8c4fb20fe1aec017826715862b14646807b0b36130c64485dd0a22) (ReplayFast.packedGroup 6 0x16c248804f027a0df43348903098a23ec2d888ff00f61674328814880f701ec5bf41f582d2016c027813d06fa07d209ec5b5099604f20fac31103cb05046f7889882d337740b4805b009e329c77c80c716ee2d7411881dd8caa049c33641c9898a25da0b4c05b085e06dc0b4805b0292013c77c8f9717a105a602d842f02d206de12381a51b260c4c09982aa82d3016c0278ca701a605a48188365025e031a0b4cb230bf22c82069c28f047608c459040c3a0620d94063405ba0363b3402780d3098a10bc0e4805b02d214f42d881dd01863a6c0db866f0fce0f24326859d0d69078e57a822280b742246ee805a8393377459241b79bba2ca20bfc89f08722282069cecd02fe16c4217811314422e7c511853d01a63a6c3168b9682d305a435f8ade82ff42242d8808b006a10bc04ac135068202547a74173823629e43c084e2812b04d4053853d1eaa164404a41699df22e720aec0e102fd054e0a284750be610942ad412f8caa309207cc48b0f0217ca051c4c91b95024e00a80f8810f1afc04380e100560f62043cb23163211dc3ca404f9d9a0054043804f178a40740898c3c809f329c6ee8ecd010e013c5b48ddd098a044c59f8133083e25dc319404f9bba2c7c0898b991786131420485b11df22f0423e809309e6081c02e81270caa294c61f804f0efd024e5e18bb312ee1a2a043cecd012640147668093002a028c04380f99df22f4a043ca450c4e021a051cecd194e024e8058ddd002a2c9c262811316321a1c592897715e21aba03dc6550c9a062a03cce9b0efd016e77c8b22809f137c26d402d8812370a00ac02d0072335c016807b002a016c0278e131fb604540998d9d04aa11d403c8ecf0392314203cc02d002a016c709813304aa11d408a8c55006201140328f6b18da102425b8fba809f00b403d8015025e013c02d8b530b32188c6c99019022a04cc5a781e3039100b600a808b005a013c2b780ff002a022c016807b025e016c215807300f2095423a8fcf175a2c6c7ef8513175101e60d2803d1dae036c01f8079175a2ea44a08abc80f310ac039810119d21bdc37e86eb0f461cb43db807d02520dfc03c85311c5d01ee00a812f009e016c5a6803500f6024c66b8c5e8127005402d807b025e013c5a68e130266095423a813f00ba04540e4407b80b600540278ba7011600b4215856f00e603fc62f853100f6095407b8475005e072439c805d0eaa39a4546407b9dae08ec84f805c802b00547308ecd00f6131410580a3025e2c640498513087a2e5a074c539049a0d0423381e516e1024e00a80a300f61314105805b1bde3b34215826701262e74216804f0ade022c29c80ff05922e5c2368514816b3b8c6e640a3802a01ec766804f0ade022c07f86bb002a14e40fc843d176d01ee00a804f0ade022c07f84c5002a013c21580a300f63b345cc811b028a11d4244877f049a057203dc4c5002a013c03d81131731028e02780a3016a2ecc0189089009e183c5e040b59ef604943778cff074e3732051c015098a013c215805d024e01ec051809302722f02049c14b1c963b7c04940a3802a1314027842b0a7207e45e0814b08de03a47258579093d01ee02e81271ef63acc37784df19fe123c0518649150a16fc0dd4015816a01ec486807b01f2131410580b5002a099c027805b023230cc70990010062045409f814907860ebc624842d02a60854164846d1e1904660998e1280f702d400a812f01f213141058b4514b202d401c8015025e03e4262820b168a04cc044804f02920ebc03d811188fa10b408c879c816b005407c84c5041602d40888b9f024a3acc0fa8342822302d4088801500b6022c053816902920b84279813512ea33c45008e6708fa11fc7d581b70bb6178c2f480e70c020c2419f8f4f0bce0e4a0b4c4c5006a005407c8267009e016c2b7808b069a0f0c1d781f517a228ec51e816902a7239446f84cb07e102d607c84c50416005405a839b173d02d600a811102a6052426280f904ce016c0458135036e029c01a8f55068211f423f86571e9e039c2f3817306020ee447288e31a56134c05a907282a703e4133804f00b615bc045834d0786098c21d815282d3029c0b4828d06060fb20fac1270f81054e46485291185044600a812f016f3b345924015802a03e4298812f085613142508ecf0cf602dc8008e13026604fc1238c2e816f02dc80c8cab168102de1cf8b3c802b044407c853100b610ac262867b09423b3c00a81530a2602dc5cb41539bde2e6c6648f58802b03e40a98ecf022200540fa81ff09e507d684480b7176d005607c867b1d9e087c0a980c70bde28d4519803502d2069400a81f51549087e05b8bb482a711bc12d41118a6203e4097842b098a128408880b71631044609780f9043e4224097821f1d9e3b5c0978153163903e6027823d01f204bc5b48e13022604cc61d40f9847a03e402781112002384c113813f00ba14c4262865514a61e1c2c2909d0aaa2a142ca8700822308f407c842d007214c4027812f085613142508b3f0266029c23e80890222046610c82c881f303e408a812f009e384c5b3846f024e046402e901716b103e6039842b009e14c4097823f1c2604cc09f805d1b3a013c11b80f8847f3cbc5b3423d847a013c2158ecd1786131429884a1173203a45e0847d04d62ecc11f81270d15))) (q (ReplayFast.packedGroup 6 0x17c4542406f80de006a012c021002a2f5c5e98bdb0c9a182a010c021003604ac01083cf004210bc058830d0a6a0b2400d84d1004a04b6096813b042d009600d80210162134429a842f0592048c2d5841309fe0c347c880250ad61d44333804d017a17540c78d45068e0732012c01b004202c42688535085e0b2409185ab082633142818ceb061a120c25b864908da0e2406080251fa502c601083cf004216ac29a8565085e0b2400d84d10162104a095c5ab15f9048e300852a8043006c68d802082331384832840f1fa5044e23a8121210104462e98e508043008421785b11e0237443aa40f98866142c2c940b3a09e2f42043c5b715f90086217808b0042329c07c80b316be14f40068b690456021a059c0f90042329c2f7801b011a2d6435e8239016503e60108ca7085e006c5928b1d008a0ad4212826d099a1d543ad876119fe3dfc20284f5089e3dcc58c853d08ea10cc02d8b288187094c2a0405b8c9a36e2010c02100b6030c7018b691a821f0432c83ef095d030e02d80210a7a030c07c8233085e021a07cc01b011a00bc0598d8d04761d7c6058158818714f421780c30466021a061c01b011a00bc3078b6681670b6438c40798b620202010c01b004209a4592402180b6277c4f089db13ba14f4217801b0b6201140328b2315f22c6423a802116421a9c32a80790919008601e80e50041019600d817700e611bc307860b00ca045c6b987d708a6001432a86530c9604ac2998763088a1c2c3b9405b84d2006a027c0eb007a04ec07282e1094e390c05e8725002e176c300866507a20ed40cc4021834a091480f82808037005400d804f0042022c02d8b5500823c043af86e701662ebc8058c611c8e03fc62b405b8042006c00a804f0166304c5d74021803600540278c7301662ebc0108b5500563c043ad875f19fe1b9c8058c611cfa3bec49f81ed18ae037453e8c690caa016a010c0150036013c0598baf18e6384c8008409022a01140328c6f085a07540a78c77004239fa059c01b002a013c045800d01f23182049d0031381013e21780930b560c4c236804f049e0e447a584df0c923ecc159404f8036044405980c3009e2d32059c0b30223024c29e85ab00360444089819103a6006c5d280310c1e0eb45d54113885e006c5d382bf1b190446217857a81f3006c0c84093994e024c071842f0a7a03e4217801b16a62d2c2d882bf19f903e678085b1057d013e78087550ec216c4015853d085e11040278319084a2bda071c42f018b40640db4093994e006c05980c3174e317c0498d05189d030e29e801b032216c4217801b16360afc78040b3885e006c04585b7151e13d40068b1b1e0210947358fd68127006c09140878b62178202dccab04aa1a3c1b9404f81c6006e043804f0036044c02d401b8036304c04940958a72106a049c04f010e005404987c1002a044c5d0408780360f3c043801b194e10bc2d585350116025401c82c9069e06ac4e283910a6a10bc2d58f911a75025600d842f0a6a16ac04380b30aca02ac251858d08f613f404a40b38036021c21785ab0a6a02ac251858d0163140c66240ab885e0c4a04ac095010e132c02780aa812b198404a40ab9cb605046f7889c80f701ec0a04087803639840278ca71d9a021a04ac5ab0a6a36541b84089885e14d425282c880f716ac29a8ceb071a159202dc0150165013602682c8809f006c275801b0272016c00d8535085e0b24236804f0036049c21785ab0a6a01e46e6404f803613ac00d831d009e01ec06383cf09a61dc41138d411bba2c8a03dc04f00360c7403d83cf0b52134a03dce5f1bba2c82027c01b085e16ac18e808b006a3be404a80c680370054027801b00f6022405880ab098a030c626815d16f9030e262801501f202ce6ee8b468157013c00d807b0156022405880151c26045426280b302a63132059c4c52002089c07c801503ba378a058c015188a05240a28173098a0054212804505523be40598339018e062c2978927085a22ac25582c8811302ac01c813301120444055803902660224061804f018a0f0c00d8015011613140da846d02322df40588cb0823300542fc839d16f21e2438b8184818b01ec00d8015018637745b940c3823202aa058c0e10982052c8288ebb030502ae03d801b009e005405580b10186031462684c5028a1a2438985f2818b013c00a801b00f602ac058812f01871db462240b1802a2f5c5d08bcd098a03e2055c07b0036013c05580151d9a2f5c5e684c50caa08c4093848f024e0f0c3c387890e921c5c1b181b31fed02ae03d801b009e0054055865909ca030c0588367196102c6262807d0dde33fc52940ab97ae2f342fc8bd280f7406c2628015009e006c03d809301561f0400a8bd71742051477c88ab02e62f4c2658bda8157006c03d80150126013c0a180ab032e313411986388157005478286f71b1e3b645d04093823604945d0407b94b2006c844805b9d9a024a00dc04f051e022c02d816900f6031414783f1099619f42da801b0756369c1f582f106420cb436580ab069e0fd2055c28f1baa106421d8263015501ee027805b00f605a43da81f506220d3c334837d01c2015c68c888b01623ef46f38351029202bc264859d1b9501ee0b4805b009e0a3c045831100f6031621783f1018a05bc33e84cb114612c203dcca702d2) (q (ReplayFast.packedGroup 6 0x13a03cc08f04ee0244153864d085e370c20482a91e020024261802b0eaa09bc7e98761081611d403c8f5c812316c4047827720fe0aa4048800904de14fc71982e707c2421416a409181220f8416a864920fe0aa4004811304de14fc17340918a7a134434685b106c2002407c826e811f0244155842f008e06dc14680ff0b560694124853b0626116408e8583011d03fe04882ab0b5610bc02381b7051a03fc124853b062613c41868ceb023a160c1bc8661039613a47f5844b088e030207fc5350b563d2c0e38564812302442b780ff008d02467908046809316ac7734047812209dc004826f085a011c2e08217006201241a183fd098a1d6c67f848902ae0b9a048c217008e01241a184c5001209bc01883fd0eba1d6c67f848902720aac3af86e70b0a024415384cb031e3d14154413985ce0c7413b897715e20b52043cd1301210126023804904ee40d4027404980920aac0238217006200241fe826f0eaa10b42668761031e0aa413982c300f3125c1734049808e0024043826e808f011c15480430522162410b40478092011c03c804e80930a4410b82ab00923b3c13b4049808e0a4410b803100120ff4137875f085a1334373822119ba0aa2023c291042e011c13b8ecf09c23bec1168cfd05560aa43ae84090b0a0124027c00904dd01262ac82a709960d82023c343042e00c400484c507fa09bc3ad8cff091204e41734009897211bc0e1834708a60d8c00383fd009e00041a187d519321d9c0bc877d08d5001e2298421097211bc3aa875b0ec21ddc3be8cff0faa100c22b849b08d211ac24380070012011c02483a90c5e17b418f8afb0ede1cf426c85ca809f413c15484b906c6114c210846f07fa00c410b8147009e0b9c09082d4828f051c0d18143042e12740188f170f190d8e23786251ed50d867c482a6802b00542914357802a147a1a7c01506d10d2e00a8a6a869300545334347802a28721a1c01517090cfe00a8b368673005459c4319802a301a188c01517e50c0e00a8b3085fb005460842e9802a2f8a173c01517050b9600a8be685bb00545f042d9802a2f7a16ac01517150b4e00a8bf6858f005459942c5802a279a15fc01513d10aee00a8bf88573005459742b5802a2972159c01516590abe00a8bec855700545c842a9802a2c5a153c01517250a4600a8b88851b005450f4281802a2f9213bc015171d09be00a8b8c84db005460b426b802a3022133c01517e9096e00a8bee849f00546024247802a2fc2120c015166908f600a8c148447005460c421f802a306a10bc015170d082e00a8bfe83ff00545fe41f5802a2faa0f9c01517f5076600a89e483a7005452a41cd802a29420e1c015143106de00a8a1a836b00544f140cb85b637d406541b385ce11ca0d4c91512361194446407389da01ca0cdc017001e02e20ccc0191d2d065e1b0807e829708cc0a5418f8b8e429208cc78d0f5e0d2479681188317114c3c887d48047084401141839d92344c1fe40f588da03d20b9c1f31de101962a1828f02ee19a41f883c71bfe01920b7c5c30e01035e2ef847b02d2035c256416988f618fc164415d964e295c594415988ea3b8c53c41538a72093481e41198a6204620a7c0bb017a0294581414b80fa32ec6b741459a5a138a09ec59f052104662cb8e1e81872af46ae839c8163294c6ae8abc808b1bcc022408d830a36fc780408b957a19541e1808b0f4e07b43a382d31b35022e2cc8abd0786293a039c03d05ba01440d4406f846608e45ac40659bda02ba022cf7b0389010609282c6804b191c0e140218bfe190a00dc3fd0f0a3bc200ac065008a01040128021002a022c3e08115023e04a400d80ff00de380461a80e9190901be04580150042009403287c10252006c08a86a301d2017200dc04500ca009c780875f0dce39f40f68755197e350411387c10252009400d85c1206a4164063819b0571019602280410042006c00a806f00ca346c5dd858917890196032806f808a3c043ad8cff0eaa0094010801b002a170481a8d1b17a61a0c0614065804a008404580fe808b008400d80151a3601940228b61164e01bc27d8b6a80df008400d8d1b002a2c9c0178025206a183c5bc404580e601bc00d8065004a023401780b11b1a1d543af87610de640a402240b1804200543078c8a80e7006c0128073011b10b4266822080e7019400d8d1b004200545dd861317a501960128021011603fc7908025804a346c00d4025804a0194324802100360054039860b027901ce0398024808b008400a87d719390096010801b002a0114012406580ca008400d8015005e051403280738bde006c046802f0042005403984251b1a183c3aa875b193a33fc57c8c3d023e11d438c8f5f09190196058802100360054022ca4317ae171c0228bd315f22e8423a8065164e3c043ad8cff0b86016c5ed4065978a2f5c075907f054e2f6c5dd864d098600c41168118808b011400a802104820192058c0250042006c00a802f01620516307813d8f82047c25940b1816217bc04580150036008400687c1023e0fda058c0150042022c00d800d1a0a02c46a08227046608ec7f882e118fd00960128021002a4294593904f17a62bf400d412f83b210a2012c01b099a134401285d9016300bc01080150162183c65840b1805e363401080150eb61d7c67f86f31faa) (ReplayFast.packedGroup 6 0x55c73080091f9e2be416e415788c2053c0b0831915f20b740ab817588ea047c68582d3005e1c641fe8f6b04761d6c2618cff150a1b64246416195f2053c0b08281029e05d42f7800882eb053c57e80110b620b920b6d0551aa105860a78d1b0012047c68d87c10011055e68d8008829f328c267814f00763a720a7c161099e10d40b589d3029e19fc1dd845d0961053e26781610c3a151c21a83d6829717dc331414789723daa04cc2870a7a1d2c6948d6a80e7088c5848b0700e60c6c5bd407380e632cc04c813917a902660398cb31a36402c80d8c7100ca2a12039c22300e63fbc5bd407380e639845ea407380e63b1c6384073844616ec0398099150901ce68d8bd5044616ec74e84b7028e2dec0218b09160e3804039414784463d9c2888c4a80e701cc64641399e0206f43af8a850de6354208ec11d00220ce209bcbcf163904ce7308b68823b398419f411982322d1408e8e611631046608c8b19023b05d43e0411982ee406c1ac8b41046e367459e410d8cba173c14480ff87b604ec6a280ff09a2068207fc3db086204ec6a282db017a066c687809d1f5e419a07cc67301f103ee0b688c681eb14e406cc1ab0dbd034612081b5058a02440474095898a277c4ed800706c60ff40938031164215b458e408f9cc20aa2045c045056610c4657804500262d440688b55011e19cc5ab808b1cc22c6a047c4b7008a03445aa801316a2109c159843108a6023c04a849a811f004c5a880798f1a1e3c3ab87650faa00041fe4045808a004c1598f77086210fc2e184d2808b03445aa8b5300262d442378531084e0acc21889ed13e2011425b84390c0e114c003891f100215241fd404596a603445aa8013011e2c6c159843108822d442378531084e12e4402876b01b22d5c2e480791699004e0688b550026011458d4013a0360acc3ed8b4d08620b8c07a825500ea03445aa8b4f00262d4c23a87a1157903d62188167152607e410d809e81a314f4159828701ea2d443cb8b570862355404f800f0032050c0b382251bca09541bd8293066e089c5a98b4d01a209ec58d40d188ea0acc0b589f313de02d407d87070e0a16143a486ef0ab2141415284df169e03445a540f5856610c42488313017f0a1c6aa809f003201447cc8f7d02e102460038d8c808b01145a68101056602d438c40458566011421880b5208a170425b802f01ea3daa022cb53008a2d5c04880be811f0acc21889f313de03fc5a98531008a2d5c05f859708f205ac0478d6116962d345a782750b8e09440fe40ff856610c43e085bb016a11045a8808b09a500a6342816d005103e64938913087224c2045c04516a616fc1598431088212dc237802f1ed604a40a98b4e808b022c02240d9856610c408c407996a2109c68c901b02662d3c36b8078808b2d440de8b4d084e14c403880451c6902fe5a881bd169a0404237842700e21934559408b8566132c04581f11699022e15980b500e204040a5807d0dd219545a782b30116410205ac11500c60102048c08f037a2d32047c5310566023c0318a931fe6045419b8aad169d023e32680410295022e23a8ff304a90206210818a80b30eec0c44047886a0fe2014c3bb013d00460088081011608b4023802903de138466587a50dc61c6c0dc800b00b1011e02380110102022c116901b03ba0b1a045d00b0102004480d81c900b9020600880470102023c04580910116011c040808f0022251481f82dc8117011c040808f0022022c4a2813700ba02a609384c50ac1022e040900b05a5020600880a90102022c65580b4811702a40088047011502060548011008e022c0548011010202d604682ba810300441a78081206e0ba2040c081002102a680c8a590022011c15c8091a07e0b62047c303128a0ae2045c2c7057202061188127011500460088d1b20160aba008cd9d1d9e004203cc25500ea3f7a023ce13022a346c09f81332016011c12d8255055e013e23a81ac808f13142988047084600b2023c2dd01620ba2016c07508ea02d2010c0751e5d004668d81f4801301e41548047001209a41a140098012170c15384c3011e09dc03c82a9008e081c027829100220084155400980f20aa40238207001209bc00882ab011e09dc0278291010200b203cc00904de0044155808f04ee010c78082730ebe0b9c3738fe315f20d0a027c0790b921c040274079809e023c13b82a70c9a004415585970a62011c03c82a90402171c0158f0103061d743aa82270b0a1d842a8900909be13d4826821c80f300443138046805b0d0c26280218162349416a4011805a0044265804e8023023c0168047036e0a3401e80211d2601e4088866919b617dc36182f105de0814226814f017e0e3400840798042023c13b82a70c9a01e41a180911372036449e8ca701c20aa2010c02d096e023c13b82a70c9a01e41a1804709ce16c42698091036e0a3407c8021137226f42ce86970522270c10084a90a5a137c2778c3f089a045408d80a9021a0b9a010c02d00f212dc0478277054e19341a185b10122329c154802b01c23c040218fd30ebe11d437382e700be008476240f9812203fc07c8601136d03fe048808f04ee23d415340f98122023c3318d0f136d0246204802d011e12dc13b82a70c9a10bc154802b0c8a3f4a016c091005a0aa2048c0791e120d0a03cc079099a)))) (q (q (ReplayFast.packedGroup 6 0x1be14380c300aa004c591846f0862355404f80190286055474b84b908ae2c6419b8f490f19015602a8081011601bc017801300fe1bbc67f80b51c962d7205acd0b010101be001806e81330a1c6aa80bf013e00640288f5513a9022e0008a8d09be3acc02ac001069a00140928055095d0206009800516ee11bc0408da3011502060028a0f03ce12bc0178013000a2ddc022c46f028d00060008013000600140618081164a27845918b1f164214c4237842701a616647ef8a5f00ea01140f38b18810300040028071010200bc04c80b500fe0494257812900ab015402240b58026000c37886e90b0a411c5b38abd018d02660178081002600145bb81490252065a000c00500022b945be400195ca2dcc0618b270252000c5b5823100262de423781970972000412b408f850e10c404f81550b6218ea040c003000a196411d8b6880ab141c0f3834114090086040805500260014061802116fa2de4593802f04660d9c0228197067228540618b2703ce12ba010c00501860084592833f141e0264009800500422ddc0618b25005e043a010c08f0a6201547678013000a030c05b8b23163a11bc21381ad164202d402280090026030c59189e103ce008458c40b58026030c5918427097a128405a40b7811e01542cc8ecf002600bc11980951ab23f1c5ae8efd018d023e00980050186023c5918241140e026609284af03ce0112047c42708de01542cc8ecf000a030c04782bf03b2002415c8071005e08cc6ac8125095e18c41638045014e137c0728cc3025d023e02a85311d9e030c04c8b1d011e022c093811b164202d676b8b18811f030c4ed89e113be079c58c8075011d02662188115000a049425780450a0e077c0aa810b00a6014404f80ed0766176c18440558102004c001800501862d9c18189ff163e01545b48b6b0862109c04c8235012a2d6408a8125025200f402280a700ba055466180e501da028204cc01300062d9c213800516d214c40618b1f095e030c0018b1f00e2004c11f409588de109c2988071005e38d482384110de61d5403f854f0801020603d8d41000600141138081067e2da46c1822b16bd02061138003046608e4847830280f701ec2da8080811f001c04783fc8103004c0618b23097211bc4ed89df00121d2c337800707fa0004040407b81860014592801300122ca403d84e1163a16c404c407b8186000c58f801316460014592841701a6030c0018b1f00262c8c0028b2500120ab409b4013802a004c26280b500f6030c0018b1f001202540b78b2900ca0f242ce864d022e034403188a1016e16c459340d18186000c05a8b1f012a167400a80130792002406888ff1bfe16c41bc8b27152602da068c0950c9a030c00180b5163e1674004836d070a2a4c4978b190b62034208bc89f11f60e1449240d1818602d45938003163e025400a80130d1a29e43c3858502ba409c26f822d151a2c7205bc0c3016a005400984cb1652025458c807514f211d472e40b5802a3b340094095802a004c00280c3016d000e00280c300062c9419f8a0b141e10c42e3809516ee00540b580fb016a0c5c84c8718812b001400180c3164a28345048090811f000408b4003837a023c14781cf086203440618b2308de000c59382c104fa35c4045809f007e050c64c4003818602540688b2313b6277c001865516422c2c58e800719f9000e29880c301a22c8c25c846f0bca000c7e94095811e10c406880c3037a2c8c594846f0976025459385310ce6165c3d9803f0101034606180d101eb003400440d1837a030c0688b29099607c2068c09501862c9c2988015002610b4138809f02ce108c08c807502b10256149808f818606f400440898a6e011a002c0890b5a0012044c00501860d5a03dc0c30012005404a8012808f10c41644005823a001404780d1018627744f084310b76110425b808b023a0224023854500f62ca459383c90b3604cc32480f48267108c06189db13be025424787870efe1e0c3c587610eb21ad435b83fd0cea19c430f86210002101c20284f709f2114422a8ccc812b030c08a811b00c62c62044c0c3096e022c59184d3012a0d8c32f8127164101ee19182890a6a030c4ee89e1086216ec220804702d60c74145808901b206ac184809b024634ec00b800f00f60c92068c11d000a3b34045408f823a00140458ecd011d001600a80d1002a030c09989df13b62c8c229800708de0ff41fd80010006001401887d5022e1d8c6c7844504be094a099c5bb1d3a12dc00a81331f2e14440638375168504ce01785bb1d3a12dc2378d8d1ed61d5425787610af9047608e808b002a2d9c4fc89fd0186024458f411d81862c7c18184310a720b242368da28187030c08e8189026504760c380c303122dac298811d203600e40b080850caa089c5e38d9d16b106263ed811c82c31f6c02e411d81860c0c12c811c8187398468d81610116406c80e8119098a11d40c38d9d16be2d6c0618b60830f00e404281611b3a09ec15c418388a6223a0b0cd1b0062022c80e8e950231055e7c78f00829f1f045d3413d9a820404157412b9cc23b34004401582ae04ac0a781571cc200240c38415029e055c0b08af91cc20024230842d0a7204f40d58183002a1f020c1c5391cc200246ca824d06be3a1415a41799cc2002408f80150b3e0b620b0c14f08c2) (q (ReplayFast.packedGroup 6 0xa072c0251781038e0128bc481bf00945d340d7886a000a069c4310005034636380de810302044e140c99bea000a05fc02507e20df40f240b78006066c05c8fdd0135024e00185eb01ae00a2008c02500210156001843100a901ee001805303c232e202cc003077a016404f4075860e0c040b840719b16000a021cde50005009e01283951ec20e5a012c0030b5a010c0de8025008601ec0018075004e0f4c1f18043023e005414781cf086201c413a8b010ae901d600a8043004a2a2c54380911891009e0018043023e11d400a828f039e3b440008027086201d413a807116023c047b590810aea35143aa8719096e03fc65e819f0292050c1aa87e480e3000c76880010086009c022403f807e3d5a021c0030fb6000c021802500e22e7c768800108ea3c043ad8cff01263e045d640938006010c7688001004a2e7c780875b19fe28f451d843104ea005403a857517a203fc7258121029100b608d802c80bf413c51c4043808601d42e3805e8103024c34d89a480eb000c21886a080bf010c02f83e3000609c410482bc80bf000c021805f051e073c21882750aea0c1c3ed807480bf0a4c00140438006171c21884410006402c2e3804304e2017a03ac003051e073c2188275004a3b440008309142209cc522405f80060a3c0e7843101f605ac13a8025013e02040a1805f1d96284456f8a2a80bf000c65c843104ea009417a820905320af40a0905d0335010e0018043201600947688001173a40fc5d540438006010c23b807509223b4400086190a5e02da021c0032016009476880010056010c12a80e10f5a1d8c3b487570dce0ffc67e805f09be374c5cb40b7800610c4012827119a6027c00c805113d60892040c0031da207ac25a82bc804b402c0018081017e172421880a11da200940bb84b501e60f946c24025817e17240128071016e02a6268808a8103000c05f802508620284038808104ea3b4400080c9201602dc0688ec700063b44000828f039e2f4451c83d5061202a41048629066a031a068c00300e2009405f80c9201602dc768800101c210c43038182816f034405b8c6c81a3000c76880010f5a1d8c3ab80031da23c0400040c98006055412140c58ca219340a440bf8b8e02fa061c4bf01f102fe00180250862110431a84d2816f06f45d540b599ce000a050c00300a2058c04d408b9d3a000a044c00309020222040c003086209e40b2809e80e316b4001406f9122222c1508886804b000c21a8a62802326b4012400d994e0002004c37b0007000c653800d08420044730800901fa363404887550ec20e62006c00d00de0042006c00308120044730800900e200347e8907f1d9a022a038c003002239840048543049e3b3405a400d8006102401a80110b76003427682070d66149c74981a6801b00447308009001a13ec040400d82560042001c0111cc200240068001000601c40088e610012009c05086e10ec638243d682af002a093a038c0111cc200240138e8501421b843b18e090f5a020412e8f9700e102860088e6100121bac3ab828503d2089c26f8cea802302dc0048d1b00220c448058319014207fc80c8149017e023400040bf802202dc00480bf014302dc0048d1b00220c44262900b063200c404c8001014240742848280813307bc0ab4011816e002468d900b0022026406282af0186099a062c099016e0024008900b018a09ac6538cfd0002395c3af40c5813202dc004822d018600440018fdb03ba0bf2061cca71df6000204cc0b70012004468d8099085e329c000901b018603140fa40c38022026407180a90575026604c8002816f003476680c31a8208cc11d80b7055e3b5c0ba82dc81873b341a4834b06220054048823c817f24340ff40b7846608e416940a1822a049405040b5885a0054188857b055d0286709800881332434105408b839a074c048824680f701043e0406f9cc203d2001c08b000601ec03780090142005404c800100de3b1c00440a1837a093a04cc00d055d022e0378009000205b403d408183e600540fa4071818e005412d4003800611bc03d853100de002400080710c3101ee03d904f000101ee03d806f0012000402180810b7600341278589071607ca040c06f00120054040800d02790206763800080f701ec18c806f01e901ee000806f001201ec74281fe80f701bc004807b1dae3f3c140407b856e0522037c06f0006004473080012016346c18c83111e0202343af81490dce405c6e481ef03fd01be68d800300223984188800120160c6409f8005811a0522001c003001200048058d1b2036099c135808d05f9000e001800d04d5000e002800304cd0016002826d1ce20002002c00100de1b84375800480df005413380271c11001600a8f3d04cd000e00a826d0002000c10f828f004e3504022822f0456045417e80e902f1000e00a826d0bea000600080c30012001419f80030bde0c0a02ace9f061632e2010c0a70136027c7a7800f00a20b341d983250141004e0aa819c80030084061800100aa27844ee8013022a01bc58e80c300062c7c0028b251d9e01ec593406f834a091469282e1007a08140fb80bd01924092009c0c3000a01545928003163e004c591800100de2c9c2988599084e004c0618b2309720084797807510be217440d8b190b8604c4269406f80de004c00084310131) (ReplayFast.packedGroup 6 0x16ec04584b7007e089c14b8568807f034c0da80590b76059429c8053050a1ae437684df0dc606ec0ee85b9061a15ac3338501009a17dc0d1803f0a49004e00f80c10026036202fc11901d2027a02dc02b0093130c7e94013805600b4069818b02d6059c2d8805f038e0bcc0248f010eb633fc052805b00e613441a981b10c92004c5ce811301fe031a009c4d10026023a02dcbd100b611b405540a58b6206d405580a5079e11b420984b71fa6140c0974049805a017c0e385b101a606340da80ab014a0f3c2368413096e3f842818143009203b4186812c831b00b40e385b102ce05ac0ec80ff0379062e0c5904f031a2f447678bb71e0209cc3ae8b9d0b0a2af40cb80c6831b06d42dd808b096e00ac29c80d508da413c0398fd30c9219441ee856881b303048278baa8183030400a812904aa28ac015802d031a076c2dd808b096e11d47e986490a7203620c6c0c1002a06345d7812904aa09cc5d6418d802a03040948255145600ac78084750eb633fc0c68bad00b61ed45d8418d805a076c1e78535096e0a5c06c412f8c920122094d0890011030600a803b803e41540e2402d825e030408a8f2300761754176802d01163984094801509a2064c809862b035104a617682fb0932223407087c1144d00b60978f230076246406081cf05f20bdc176818d0116367402b88b9005a0a740ca8129070223320c6c0c1022a06343e08a3a831b073c791803b123216742cc812f0182045401587c11482292402287b5146d04be0258035061d030679182f905da0b2c06980c11c8602f4007803d006a026c02b818d005b073c01d8919005a22e2060cf2305da0bec16582d1017a030424c803480a7014c09780f88363069c1f381888317413c5e94141a09e314a054c5c3015103be077818b00cd04ce8278c6c826315c409940d78c1a276404840b1809603bc02a408d81a611d456f811b02863c3c025809a809f0ccc24c402d854223e2004c0f5005a0024025804f031e2e82027c04b01ae026c0a18015031e2b7c5d74009805a00540278ba904aa2ebc089865500122eb2027c01f002a37bc046402d802a05046f7802d009e02c45d68ba90a72011c08f8127176219441e2895702462552046c08d1e1e11d45cd40b1898a00546f78141005a013c44f84cb017d013e0ac801f030500b600a8def0a62013c06f802d0261013e00a80b11752013c12a40b18a6202c45cd802d884600b2058c4c50161053e01b814f027a01aa04ec0d300960272011c04b006a008c04e4117809600d404d809d00d301ac0d8800080af015c08b400180d20002035c06b0001019e033800080db01b400040f181e20002073c0e7000103be07780008317080c0004169841a00020adc1fb0001053e1038000827b102400040eb81d60002019c033000100d601a8000806f00dc000404b8096000207fc2f501fd02fe0bb80be81b316ec06c40cb8596032a068c60101a1008605380208127024c2f540e581ae0392014c0d70051047e06b8544821b08a40ab40a581a63f92034c04b00d101ae025806a80cf012c033405d80ba026481b8b968103037c5d6822d174901760a7811b01322e5a01cc3290241008600b80a50385007e08f80212036346c00f84b70042346c80d811f003e407409e8039099611bc23a815a8073008480d8039010a346c08f801f027a11b4023821900ba034c09384d30aba024c08681a1135610e40e48080812705a4014401f81a6022c0bc85c3003e146c0d081270126168209ec0211a32045409bc02b1ed5047e0388020821b3a4c1a840e5894612a418a809e80430084086904f01c90436010801501be03d40a79037026103d607a81f88043008400a904f027a07640ad811f031600540aa813d03b2056c08f81cf04e61c6409b810d0371062e00a813d03b2056c23a802b036a34e40d040219d8e01dc010818a83bb14e412685668043008408a80630081062e827814681eb03d406b818b0436027a0c1c183000100960128000829f05dc07b811b0261035629c8046804b102406a4021804a053a001c021000507660f380028027004c00140298052000a023c047000503fe07f8002821b043400141998332000a047c003004a023a0e9c607000507367b780028197032c00141c9804a163a0e3c5cf0005070e2a98002837b0ac400141b9804a08ea0dbc025078d03de01280f6836b1c8c00141ad804a1ca20d5c025059d069e26e80028347077c001405d804a01720d0c0251509067e5728002819b0334001419d9d3e000a083c107000503b6076800281ab03540014197a116000a0c7cd550005062e5498002831315d400141879c0e000a0c1cfef000505e67bb800282eb40940014171804a40ca0b5c65d0005059e144800282cb1d2c001406380c6000a0b1c7a90005027604e800282c3009454b415f804a2a720aec0251535056e0128c3880a7014c001405180a2000a0acc0251785055e0128c5e82ab009464d4147804a317209fc025146104f60128ada826f009464e4133804a30ea098c025173104be13f800282570a1c0014129804a0faa093c02507e1048601283f2823b009413141198506000a08bc025041d012e0258002821f00945d9410b804a31ea07ec02518fd03ee0128c4e813f027c001409b8136000a07cccb9000503d60b3800281e7056c00140e982be))) (q (q (ReplayFast.packedGroup 6 0x7c0478029024a014a010c003002a034c346803909a602f2008c00f0086089c00c8021001e005c0088003002a089c069868d008e026c0ce8143004e016c0748039076e06ba01cc03f00720cac033405b801e005c00f80c100b2014e08d8049973e08b45cb40478096007c060812502362e7c77d8b9680431a34010802980060054069868d092a011c0144043801e089c0018017002a1a3402180111e6a0d0408c8135004d010e0078003044e00f629c9060802f010c00b800f044e00b4069805300be00f430b805b03120cc40e8403d8d1a0084001803d035d010e00b800f044e000c069868d008600840d7803f007216ca021c017001e089c3468043034a3a4c0eb40438d1a034c0238037003e000c007868d00420124021829f0795012600b800f044e1a3428e871c802f000c3468021007a012401b81cb003e143c00b405b8c2e0c9c0c44049801e089c02d8da9007a1a340108e930091016e01e868d0042000c28b81ae807b034c346803d00b6005401c405b81a61a3400782271b520c8400a803e809306bc001c05b001e089c0248015000606940298d15005a034c06c8a2b010d000e346802d001e089c0298049034a018c02d8d1501a6000c00f813f010f012c04e8037013603bc19d406385fe0c04177811902ea1c2433440038792003c11380491a2a00543468063010e049c334853b01aa000c0828898810f034c0508053001e089c024802d0d1a3fb413080d70cc60b7c1844063801e089c00c868d139e012468a80bf0092098400a80d30d1a349454680390abe145c1ad4003822a034c29d80d501123fb40848e5b1292000a02dc00f00b6007c00a81bf0201016e0a7804880b304940a28f588093003c1138fff00910146052810c8093003c11380190c92014402c80e3021e00c40248159010e33f2024c0d508da012202cc64900b20354236805b03050166028800f044e0054324802d01a61a34008811101ae020432d84c900b2018c24787830eb23c040364063822a046c5cb86431eaa0d04301841d03c50166029800f005a034c0188099045a012c04d8059022a046c5cf8035014e0c940c3405989923c2c247405180a20164324814c80b31a34088865b002a19240078059184a023a02cc1150d1a03dc03184c309a6245a028c0d508da00bc32480488043034c0494017802e0082023c32d007d010e00b890280430f2c45f82a11205005e1e586a90d222412007c0150086034c3468021001e092c02c8051002e34c418686670bee0d6a00bc0590d1a014404f824b008e007c0d780a3016a0f2c290801705421aa445f404781a6012c023809a814710e448885bb0189027e125868d013d016612580d30d1a134c02c809f817602e2007c02100861a3400780a309a6130c05d809f003e02ac47d409f8d1a134c04f80bd81d2168205dcd31011502ae34681b700c1028e0e680a30156053c08e40ab81a6012c04d80d5094a02aa051c68d003e02fc060400f8042010c06480e5001e02ec060801f0792028a05dc01f002e0f2406040178d1a240c34880511209003e346838d0712003c3ef80bd1a1e048c06a814a801f1a340648017071a039406985a506b6158c068800f0175005e1bb8637002d03a601680d30c2e01b2072c0d30096026c0558047894a011c04e40d78b9a175c33140c981921a3426980d30b4a02e42fb87df1d26336c1c6837705e602f40cd81c308921132064c0d30d1a016204fc09f013902e605c890512061a4c47d40b9817224dc355892681731a5434f89248053229c44c86951149008602180d30d1a05c40d38127007e00e40d58383065a0cac01480b900421a342698067003e168c49181ef09920502010c0d30042272205cc68d008605c40698039024e0e0c01f832d065600a424a8063034e06ac80d819b017a019c00f85a303de035c39280b90c0a06cc06440d78d1a010c0b8806301a600e40938383007e0cb41958029092a406c033801f0b4607bc0d381ab033600f4064c0c9124601042638ba48193034c05dc09b01f212942fe402981a600fc195812706d6069c0d58171017602f46878017802e00a205dc0d3007e0cac19681ad09a631e42ef8d0f0cf1027e069868d09a617ac2c3813d0885010e04f804311b1027e069868d01270164028c0d301260394340808b02a2161c255809e8087010c26188d08087010c46984391195010e34886970d3a235c46a86c5119100660218019031d005e0cc818e801f005c0078051064a126405d4047842a011a055c13d02f1029611c80fa811f04040404025805a0092036c13d022d019e01a806680c30054026c0130202029201fc1a7024100e60d38038802b00540c1801502ee346c01f40159a3605dc00a8013011d00560748015005a034c026804b013a026c0798061027a02ac064806c80c3035c580404d82ee029403085b1009903a6074801f011d032607880c881d305dc68d808f0187004c11980a4815705a40ad8162814b3504009408f827a00d40758000809b007c00a8227046608ac32c80610b2a170c0268eb309be04ec546889b02fe324425f8c8880c3007c32c805301a6017c047801512320a746c6890711721d7c29086e703a6246c03084651229023e01680d30bb603fc0c4404d822a00542ca85c30b1640846488c8f0186322201fc0130182035423685390056) (ReplayFast.packedGroup 5 0x243e08004801300540028d41024a0432002c00d0b8600240068701002e007c80d8004802f0054099400d80060054004801f1b3a324404c8c748013056400980b3001202645dc40099b3a004c094808d173d001e1df8007001a002400b401d803a02dc75381c0803300d407380b0802f170c0128183019d00260048007001a007c1e185c3001f1c0422f400d800e170c00781530019003e0018009004e00641a6800700f6015c31482db065e003c4b38888801f009c00c807b00ae0cbc04b8008801b006401380070b86003c004801f077e00340018027003e00c415080070b860efc0048295005600a410a8211069a034c0bb80cd0196013c00b88ee8063000c00385c3077e0024013801f052a00ac0148215042608441a680d302ee22d4018806f019a032c02788b3002f259c00b4031804e00ac0148009003e0f041df817b08e20e1c1c688b305ae22fa015c01f05360a7c45d40298dea007a007c00f06dd009e00c80070b8600940c1813d0c3642b200ccd25151a001c2e185190169005e00f88bd054224b2003c003001206dc80d8019004e292c5238bbd0062005c1fe9089000e01ca013cecd001100860018ecd1499006600481b71dae00240db901b1d9a005e001808d17450036070806e801300540048017001a406c06c4017802e00360c8800c802f002400c8016801b002400f800d01be00660198f84801b00340ab8d0501f61f0476b8040801b000c0b0815d0342398408f80df0122051a004c00902be007c01240098012003400c819f009a39840108029004e000c63b84cb18dd00a60018c75099631b2013cabd1cb21e92010c4b708de00ac09b835d1fa5006600c85b1011500660048019001a000c63b8f010eba022c2c28abd0b7631d200cc5c301150026006804b001200640c7802515562ac401785991ab1006e01a804b01de041a00cc0d3002e00cc0428083004602b409e8000802f00b40698a2b00d9004602580d30136027401980850106085408182c880130034008804b01a6026c0a18e6100122eac1ef8eeb09ad0046080909e801b000c0578aa3153e005c0088ba9001a052408f8091018d00360068c691d9e053c628401780c2004673081491b3a067c6288ecf18d1003e17a830500ad000e00782271ffe003c0018227007a010c00782270032005c00a8011022a0084013802900a200bc00d81308053003c00b80150102043c071815909c205ca013c0d30096026c0a1800f002e00540478059011a0122010c00f002e010c00a801f011e01740078043002e005400f808f098e08ac119851118650046021800f044e006400b801501a61a3400885eb0042)) (q (ReplayFast.packedGroup 4 0xc008801314720092008c0090006002c0028033010a084468d8011068a0102009c01700f2135a006c0030305001e6968006800300240018015001a01dc000801b0042009a000c00d00020054766802a801b00b40048003001600040118029001a00dc0234001800600b401180350012002c0018013002e005401f804700d60004013800d03da0374115812500621cac01d4023800600cc0418085000202b4011402d800604f200fc4c5000d005e0a1800a80270994004400f800a00f2005c005002d0026001809c800b012c001c00500160024001400b8016002400f8005001e3bec014400f801e002400f800520360192007c01300e2002c004801f000a00540158ecf0071002e00f800502da36740164009800a0024038801f1e12030a004c16f001202a40028d9d003e3c043ae87550b0a1d840078141045a07bc27082eb19da002c3ea8c6e801f170c0048f010eb6364400f81852036003a004c009005b005478480d8800b00140048f091cc2004a00ec0d30039006e016801a808f00b4034402381a6008a021c0d30141000e00181388083034c0e1403f8006068201ec0d30339001e00381808077001c0be4039800631da018c007054500ae0018c588053000c5de402780062ad200bc0d3013500360018a4c80130054763803a800b) (ReplayFast.packedGroup 3 0x14000833d0022005c00a800b000e0454092800317922a9a001c001003600140018015001e002c01a80db014e006402a80671ec60072003c0090022003400580151eb21bbc67f80071c963f1c63684e118a5002600a800d0026004400b80091eb21bbc6c8801f011d0026008800b001a00bc0108009008a0552004c0090016004409582390216025407e402180220034005802f00fe1bbc67f8e4b1f8e042c27081548037010c000400b81ea0006000800b000604f480a81d500ea0092003c011002e1314003807c802701dc008c003002204f40ea80008023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24354 : (runProg 6 (evenMask 217) (s24354,get4 s24354 0) p24354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4017 := (m.poolC true [7, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h35 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s24354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4017 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1028 116),Z5985,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z7094,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,(R u121 Z2978 121)⟩,⟨⟨Z290,Z4724,Z290,Z290⟩,⟨(R u85 Z1187 85),Z6247,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2322 101),Z7517,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨Z647,(R (R Z4856 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1389 91),Z6680,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2646 u99 99),Z3441⟩,⟨⟨(R Z801 u8 8),Z5518,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z6883,Z1540,Z1540⟩,Z2834,Z3743⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4312,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6038,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z7295,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u44 Z3071 44)⟩,⟨⟨(R Z352 u69 69),(R (R Z4764 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1219,Z6306,Z1219,Z1219⟩,⟨Z2407,Z7686,Z2407,Z2407⟩,Z3275⟩,⟨⟨(R u46 Z681 46),(R (R Z4882 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1421 91),Z6720,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2693 116),Z3509⟩,⟨⟨(R Z829 u72 72),Z5696,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),Z6930,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2881 u52 52),Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1124 85),Z6094,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z7348,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z510 74),(R (R Z4798 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1254,Z6381,Z1254,Z1254⟩,(R u44 Z2442 44),Z3300⟩,⟨⟨(R Z721 u110 110),(R Z5022 u42 42),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u85 Z1481 85),Z6768,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u101 (R u85 Z2746 85) 101),Z3593⟩,⟨⟨Z911,(R Z5786 u36 36),Z911,Z911⟩,⟨Z1614,Z6977,Z1614,Z1614⟩,(R u104 Z2901 104),Z3839⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4608 u42 42),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1141,Z6122,Z1141,Z1141⟩,⟨(R u44 Z2229 44),Z7432,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3202⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1350 74),Z6486,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u34 Z2560 34),Z3352⟩,⟨⟨Z759,Z5338,Z759,Z759⟩,⟨Z1523,Z6804,Z1523,Z1523⟩,Z2792,Z3642⟩,⟨⟨(R u91 Z967 91),Z5956,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z7056,Z1648,Z1648⟩,(R u121 Z2941 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4028 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1033 116),Z6017,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z7116,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4738 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1193,Z6282,Z1193,Z1193⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z7558,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,Z3262⟩,⟨⟨Z660,(R (R (R Z4862 u8 8) u36 36) u72 72),Z660,Z660⟩,⟨(R u91 Z1393 91),Z6688,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 Z2680 116),Z3454⟩,⟨⟨Z806,Z5530,Z806,Z806⟩,⟨Z1544,Z6889,Z1544,Z1544⟩,Z2847,Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4364,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,Z6043,Z1106,Z1106⟩,⟨(R u37 Z1973 37),Z7305,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4776 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1227 u8 8),Z6338,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2418,Z7726,Z2418,Z2418⟩,Z3279⟩,⟨⟨(R u46 Z691 46),(R (R Z4889 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1425 91),Z6730,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2697 116),Z3546⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5746,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),Z6935,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2887,Z3816⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4544,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u85 Z1128 85),Z6098,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2100 121),Z7389,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3158⟩,⟨⟨(R u91 Z541 91),(R (R Z4802 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6393,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u44 Z2454 44),Z3309⟩,⟨⟨Z729,Z5089,Z729,Z729⟩,⟨(R u85 Z1493 85),Z6778,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2764,Z3603⟩,⟨⟨Z924,(R Z5799 u42 42),Z924,Z924⟩,⟨Z1626,Z6987,Z1626,Z1626⟩,(R u104 Z2905 104),Z3858⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4664,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1167,Z6158,Z1167,Z1167⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z7442,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,(R Z3208 u110 110)⟩,⟨⟨Z596,(R (R Z4822 u8 8) u72 72),Z596,Z596⟩,⟨Z1355,Z6521,Z1355,Z1355⟩,Z2574,Z3372⟩,⟨⟨Z766,Z5352,Z766,Z766⟩,⟨Z1527,Z6826,Z1527,Z1527⟩,(R Z2803 u102 102),Z3651⟩,⟨⟨(R u91 Z980 91),Z5960,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,Z7067,Z1652,Z1652⟩,(R u121 Z2945 121),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4044 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1069 85),Z6021,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z7126,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z323 u8 8),(R (R Z4747 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1202,Z6294,Z1202,Z1202⟩,⟨Z2382,Z7565,Z2382,Z2382⟩,Z3266⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),Z6706,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2685 116),Z3469⟩,⟨⟨Z813,Z5578,Z813,Z813⟩,⟨Z1548,Z6899,Z1548,Z1548⟩,Z2856,Z3754⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4448,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1110,Z6056,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7315,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z497 74),(R (R Z4785 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1240,Z6344,Z1240,Z1240⟩,⟨Z2431,Z7846,Z2431,Z2431⟩,Z3283⟩,⟨⟨Z700,(R (R Z4900 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1429 91),Z6736,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u37 Z2703 37),Z3563⟩,⟨⟨Z890,Z5751,Z890,Z890⟩,⟨(R u91 Z1586 91),Z6945,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 (R u104 Z2891 104) 116),Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4564 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,Z6109,Z1132,Z1132⟩,⟨(R u44 (R u35 Z2172 35) 44),Z7400,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u91 Z550 91),(R (R Z4806 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6449,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u104 Z2481 104),Z3315⟩,⟨⟨Z747,Z5126,Z747,Z747⟩,⟨Z1504,Z6788,Z1504,Z1504⟩,(R Z2774 u38 38),Z3619⟩,⟨⟨Z931,Z5871,Z931,Z931⟩,⟨Z1635,Z7028,Z1635,Z1635⟩,(R u121 Z2932 121),Z3862⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4684,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1177 85),Z6165,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7482,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3213⟩,⟨⟨Z608,(R (R Z4836 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1380 91),Z6525,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2585,Z3378⟩,⟨⟨Z773,Z5371,Z773,Z773⟩,⟨Z1531,Z6836,Z1531,Z1531⟩,Z2811,Z3666⟩,⟨⟨(R Z1011 u52 52),Z5971,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1656,Z7077,Z1656,Z1656⟩,(R u57 Z2950 57),(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1077 85),Z6029,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1898 101),Z7166,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4757 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1210,Z6302,Z1210,Z1210⟩,⟨Z2401,Z7642,Z2401,Z2401⟩,Z3270⟩,⟨⟨Z674,(R (R (R Z4872 u8 8) u42 42) u72 72),Z674,Z674⟩,⟨(R u27 Z1401 27),Z6715,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2689 116),Z3488⟩,⟨⟨(R Z824 u72 72),Z5607,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,Z6920,Z1552,Z1552⟩,Z2863,Z3776⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4468,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1114,Z6084,Z1114,Z1114⟩,⟨(R u104 Z2054 104),Z7338,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z506 74),(R (R (R Z4790 u8 8) u42 42) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1250 u72 72),Z6354,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u46 (R u44 Z2436 44) 46),Z3293⟩,⟨⟨(R u74 Z708 74),(R Z4957 u42 42),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1469 u21 21),Z6746,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u101 (R u85 Z2736 85) 101),Z3574⟩,⟨⟨Z906,(R (R Z5759 u36 36) u42 42),Z906,Z906⟩,⟨(R u91 Z1596 91),Z6956,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2896 116),Z3828⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4588 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1137,Z6113,Z1137,Z1137⟩,⟨(R (R Z2217 u99 99) u108 108),Z7410,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,Z3188⟩,⟨⟨(R u91 Z558 91),(R (R Z4812 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1344,Z6474,Z1344,Z1344⟩,(R u57 Z2499 57),Z3322⟩,⟨⟨Z754,Z5286,Z754,Z754⟩,⟨Z1512,Z6794,Z1512,Z1512⟩,(R Z2779 u38 38),Z3635⟩,⟨⟨Z935,Z5942,Z935,Z935⟩,⟨Z1643,Z7035,Z1643,Z1643⟩,(R u121 Z2936 121),Z3874⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4708,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1182,Z6236,Z1182,Z1182⟩,⟨(R u101 Z2313 101),Z7501,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3234⟩,⟨⟨Z640,(R (R (R Z4850 u8 8) u42 42) u72 72),Z640,Z640⟩,⟨(R u91 Z1384 91),Z6530,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u35 Z2613 35),Z3385⟩,⟨⟨Z778,(R Z5474 u42 42),Z778,Z778⟩,⟨Z1536,Z6876,Z1536,Z1536⟩,Z2821,Z3699⟩,⟨⟨(R u116 Z1022 116),Z5981,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7084,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2974 121),(R (R Z4004 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4020 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,Z5986,Z1029,Z1029⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z7107,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4728,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1188 85),Z6248,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2325 u110 110),Z7519,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3258⟩,⟨⟨Z648,(R (R Z4857 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1390 91),Z6681,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 Z2676 116),Z3443⟩,⟨⟨(R Z802 u8 8),Z5519,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1541,Z6885,Z1541,Z1541⟩,Z2837,Z3745⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6040,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z7296,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R Z3074 u52 52)⟩,⟨⟨Z406,(R (R Z4765 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1222 u8 8),Z6307,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2411,Z7687,Z2411,Z2411⟩,Z3276⟩,⟨⟨Z685,(R (R Z4886 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1422 91),Z6726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2694 116),Z3512⟩,⟨⟨(R u65 Z859 65),(R Z5713 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z6931,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2884 u40 40) u52 52),Z3811⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4532,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 Z1125 85),Z6095,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z7350,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z511 74),(R (R Z4799 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6382,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u46 (R u44 Z2447 44) 46),Z3302⟩,⟨⟨Z724,(R Z5025 u42 42),Z724,Z724⟩,⟨(R u85 Z1482 85),Z6774,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2753,Z3595⟩,⟨⟨Z920,(R Z5788 u36 36),Z920,Z920⟩,⟨Z1620,Z6979,Z1620,Z1620⟩,(R u116 (R u104 Z2902 104) 116),Z3840⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4616 u42 42),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1147,Z6125,Z1147,Z1147⟩,⟨(R u44 Z2230 44),Z7433,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4817 u8 8) u42 42) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1351,Z6489,Z1351,Z1351⟩,(R Z2563 u52 52),Z3353⟩,⟨⟨Z761,Z5340,Z761,Z761⟩,⟨Z1524,Z6805,Z1524,Z1524⟩,Z2794,Z3644⟩,⟨⟨(R u91 Z971 91),Z5957,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z7057,Z1649,Z1649⟩,(R u121 Z2942 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4032 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1034 116),Z6018,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1879 37),Z7117,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2998⟩,⟨⟨Z300,(R (R Z4740 u8 8) u72 72),Z300,Z300⟩,⟨Z1194,Z6283,Z1194,Z1194⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7559,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3263⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z6701,Z1394,Z1394⟩,(R u116 Z2681 116),Z3456⟩,⟨⟨Z807,Z5537,Z807,Z807⟩,⟨Z1545,Z6890,Z1545,Z1545⟩,Z2852,Z3750⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4428,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1107,Z6044,Z1107,Z1107⟩,⟨(R u37 Z1974 37),Z7306,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u65 Z443 65),(R (R Z4777 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1232,Z6340,Z1232,Z1232⟩,⟨Z2424,Z7730,Z2424,Z2424⟩,Z3280⟩,⟨⟨(R Z692 u10 10),(R (R Z4893 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u91 Z1426 91),Z6732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2698 116),Z3548⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5747,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),Z6941,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u104 Z2888 104),Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4548,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1129 85),Z6099,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2109 121),Z7391,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6394,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u104 Z2469 104),Z3311⟩,⟨⟨Z733,Z5090,Z733,Z733⟩,⟨Z1496,Z6779,Z1496,Z1496⟩,Z2766,Z3613⟩,⟨⟨Z925,Z5848,Z925,Z925⟩,⟨Z1628,Z6989,Z1628,Z1628⟩,(R u57 Z2929 57),Z3859⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4668,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1168,Z6159,Z1168,Z1168⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z7443,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u74 Z602 74),(R (R Z4826 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1377 27),Z6522,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u116 Z2578 116),Z3373⟩,⟨⟨Z768,Z5361,Z768,Z768⟩,⟨Z1528,Z6827,Z1528,Z1528⟩,(R Z2804 u102 102),Z3661⟩,⟨⟨Z985,Z5965,Z985,Z985⟩,⟨Z1653,Z7068,Z1653,Z1653⟩,Z2946,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1070 85),Z6022,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1894 101),Z7127,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z324 u8 8),(R (R Z4748 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1205,Z6295,Z1205,Z1205⟩,⟨Z2388,Z7638,Z2388,Z2388⟩,Z3267⟩,⟨⟨(R Z670 u69 69),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),Z6708,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2686 116),Z3470⟩,⟨⟨Z816,Z5579,Z816,Z816⟩,⟨Z1549,Z6900,Z1549,Z1549⟩,Z2858,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z6058,Z1111,Z1111⟩,⟨(R u101 Z1998 101),Z7317,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z498 74),(R (R Z4786 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1242,Z6345,Z1242,Z1242⟩,⟨Z2432,Z7847,Z2432,Z2432⟩,Z3284⟩,⟨⟨(R u74 Z702 74),(R (R Z4901 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1430 91),Z6737,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u37 Z2706 37),Z3564⟩,⟨⟨Z896,Z5752,Z896,Z896⟩,⟨(R u91 Z1590 91),Z6947,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2892 116),Z3822⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4576 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z6110,Z1133,Z1133⟩,⟨(R u44 (R u35 Z2175 35) 44),Z7406,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u91 Z554 91),(R (R Z4809 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z6450,Z1307,Z1307⟩,(R (R Z2484 u108 108) u110 110),Z3316⟩,⟨⟨Z751,Z5136,Z751,Z751⟩,⟨Z1507,Z6790,Z1507,Z1507⟩,(R Z2776 u38 38),Z3620⟩,⟨⟨Z932,Z5894,Z932,Z932⟩,⟨Z1640,Z7029,Z1640,Z1640⟩,(R u121 Z2933 121),Z3864⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4688,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1178 85),Z6166,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7486,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3219⟩,⟨⟨(R Z616 u108 108),(R (R Z4838 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),Z6526,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2592 u98 98),Z3380⟩,⟨⟨Z775,Z5372,Z775,Z775⟩,⟨Z1533,Z6837,Z1533,Z1533⟩,Z2813,Z3668⟩,⟨⟨(R Z1013 u52 52),Z5972,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1657,Z7079,Z1657,Z1657⟩,(R u57 Z2951 57),(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4153 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1083 85),Z6030,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1899 101),Z7170,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1212,Z6303,Z1212,Z1212⟩,⟨Z2403,Z7679,Z2403,Z2403⟩,Z3271⟩,⟨⟨(R u46 Z675 46),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1402 27),Z6716,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2690 116),Z3491⟩,⟨⟨(R Z825 u72 72),Z5641,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z6921,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2868,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4472,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z6090,Z1115,Z1115⟩,⟨(R u104 (R Z2058 u102 102) 104),Z7340,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z507 74),(R (R Z4795 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1251 u72 72),Z6355,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u46 Z2438 46),Z3296⟩,⟨⟨(R u74 Z709 74),Z4988,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1470,Z6764,Z1470,Z1470⟩,(R u101 Z2738 101),Z3575⟩,⟨⟨Z908,(R Z5783 u36 36),Z908,Z908⟩,⟨(R u91 Z1597 91),Z6957,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 (R u104 Z2897 104) 116),Z3829⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4592 u42 42),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1138,Z6114,Z1138,Z1138⟩,⟨(R Z2219 u108 108),Z7423,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3193⟩,⟨⟨Z560,(R (R Z4813 u8 8) u72 72),Z560,Z560⟩,⟨(R u74 Z1345 74),Z6476,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u121 Z2516 121),Z3327⟩,⟨⟨Z755,Z5327,Z755,Z755⟩,⟨Z1513,Z6795,Z1513,Z1513⟩,Z2784,Z3637⟩,⟨⟨(R u27 Z941 27),Z5953,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z7036,Z1644,Z1644⟩,(R u121 Z2937 121),Z3875⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4712,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1183,Z6237,Z1183,Z1183⟩,⟨(R u101 Z2316 101),Z7507,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3239⟩,⟨⟨Z642,(R (R Z4852 u8 8) u72 72),Z642,Z642⟩,⟨(R u91 Z1385 91),Z6531,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2616 u52 52),Z3386⟩,⟨⟨Z789,(R Z5478 u42 42),Z789,Z789⟩,⟨Z1537,Z6877,Z1537,Z1537⟩,Z2824,Z3726⟩,⟨⟨(R u116 Z1025 116),Z5982,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z7090,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,(R u121 Z2975 121),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4021 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1030 116),Z5988,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z7113,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4732,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1189 85),Z6249,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u46 Z2339 46),Z7520,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3259⟩,⟨⟨Z654,(R (R Z4858 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1391 91),Z6682,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u116 Z2677 116),Z3446⟩,⟨⟨(R Z803 u8 8),Z5521,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,Z6886,Z1542,Z1542⟩,Z2840,Z3746⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6041,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z7302,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u116 Z3089 116)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4766 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1224 u8 8),Z6308,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2412,Z7724,Z2412,Z2412⟩,Z3277⟩,⟨⟨(R u46 Z686 46),(R (R Z4887 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1423 91),Z6728,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2695 116),Z3515⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5715 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1570 27),Z6932,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2885 u40 40) u52 52),Z3813⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4536,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 Z1126 85),Z6096,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2086 u33 33) u42 42),Z7351,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4800 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6384,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 (R u44 Z2448 44) 46),Z3303⟩,⟨⟨Z726,(R Z5026 u42 42),Z726,Z726⟩,⟨Z1483,Z6776,Z1483,Z1483⟩,Z2758,Z3596⟩,⟨⟨Z921,(R Z5789 u42 42),Z921,Z921⟩,⟨Z1621,Z6980,Z1621,Z1621⟩,(R u116 Z2903 116),Z3841⟩⟩,⟨⟨⟨Z177,Z4648,Z177,Z177⟩,⟨Z1148,Z6126,Z1148,Z1148⟩,⟨(R u44 Z2233 44),Z7439,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3206⟩,⟨⟨(R u74 Z592 74),(R (R Z4819 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1352 74),Z6513,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u116 Z2568 116),Z3355⟩,⟨⟨Z764,Z5341,Z764,Z764⟩,⟨Z1525,Z6818,Z1525,Z1525⟩,(R Z2800 u102 102),Z3645⟩,⟨⟨(R u91 Z973 91),Z5958,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,Z7065,Z1650,Z1650⟩,(R u121 Z2943 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4036 u8 8) u72 72),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u116 Z1035 116),Z6019,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1880 37),Z7123,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2999⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4742 u8 8) u42 42) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1199,Z6285,Z1199,Z1199⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z7560,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,Z3264⟩,⟨⟨(R Z666 u69 69),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),Z6702,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2683 116),Z3463⟩,⟨⟨Z809,Z5540,Z809,Z809⟩,⟨Z1546,Z6896,Z1546,Z1546⟩,Z2853,Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4432 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z6046,Z1108,Z1108⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7308,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3105⟩,⟨⟨(R u74 Z486 74),(R (R Z4783 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1234,Z6341,Z1234,Z1234⟩,⟨Z2429,Z7731,Z2429,Z2429⟩,Z3281⟩,⟨⟨(R u74 Z698 74),(R (R Z4898 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1427 91),Z6733,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2699 116),Z3550⟩,⟨⟨Z883,Z5748,Z883,Z883⟩,⟨(R u91 Z1584 91),Z6943,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2889,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4552,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1130 85),Z6100,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z7395,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4804 u8 8) u42 42) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6398,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u104 Z2470 104),Z3312⟩,⟨⟨Z739,Z5102,Z739,Z739⟩,⟨Z1500,Z6781,Z1500,Z1500⟩,Z2768,Z3614⟩,⟨⟨Z927,Z5869,Z927,Z927⟩,⟨Z1629,Z6990,Z1629,Z1629⟩,(R u121 Z2930 121),Z3860⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4672,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1175 85),Z6160,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2276,Z7480,Z2276,Z2276⟩,(R Z3210 u110 110)⟩,⟨⟨(R u74 Z603 74),(R (R Z4827 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1378 91),Z6523,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u116 Z2580 116),Z3375⟩,⟨⟨Z770,Z5368,Z770,Z770⟩,⟨Z1529,Z6828,Z1529,Z1529⟩,(R Z2805 u102 102),Z3663⟩,⟨⟨Z989,Z5969,Z989,Z989⟩,⟨Z1654,Z7070,Z1654,Z1654⟩,(R u57 Z2947 57),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1072 85),Z6024,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1895 101),Z7164,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z326,(R (R Z4752 u8 8) u72 72),Z326,Z326⟩,⟨Z1206,Z6296,Z1206,Z1206⟩,⟨Z2389,Z7640,Z2389,Z2389⟩,Z3268⟩,⟨⟨Z671,(R (R (R Z4868 u8 8) u42 42) u72 72),Z671,Z671⟩,⟨(R u27 Z1399 27),Z6710,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2687 116),Z3472⟩,⟨⟨Z819,Z5584,Z819,Z819⟩,⟨Z1550,Z6917,Z1550,Z1550⟩,Z2859,Z3757⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4456,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1112,Z6060,Z1112,Z1112⟩,⟨(R u101 Z1999 101),Z7318,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z501 74),(R (R Z4787 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1248 u72 72),Z6348,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2433,Z7852,Z2433,Z2433⟩,Z3288⟩,⟨⟨(R u74 Z703 74),(R (R Z4902 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1446,Z6743,Z1446,Z1446⟩,(R u101 Z2729 101),Z3568⟩,⟨⟨Z898,(R (R Z5757 u36 36) u42 42),Z898,Z898⟩,⟨(R u91 Z1591 91),Z6948,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u104 Z2893 104),Z3823⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4580 u36 36),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1134,Z6111,Z1134,Z1134⟩,⟨(R u44 (R u35 Z2179 35) 44),Z7408,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u91 Z555 91),(R (R Z4810 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1329,Z6452,Z1329,Z1329⟩,(R u57 Z2490 57),Z3317⟩,⟨⟨Z752,(R Z5139 u42 42),Z752,Z752⟩,⟨Z1509,Z6791,Z1509,Z1509⟩,(R Z2777 u38 38),Z3632⟩,⟨⟨Z933,Z5906,Z933,Z933⟩,⟨Z1641,Z7030,Z1641,Z1641⟩,(R u121 Z2934 121),Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4692,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,Z6233,Z1180,Z1180⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7487,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3220⟩,⟨⟨Z619,(R (R Z4847 u8 8) u72 72),Z619,Z619⟩,⟨(R u91 Z1382 91),Z6528,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2594,Z3382⟩,⟨⟨Z776,Z5431,Z776,Z776⟩,⟨Z1534,Z6838,Z1534,Z1534⟩,Z2815,Z3670⟩,⟨⟨Z1018,Z5974,Z1018,Z1018⟩,⟨Z1658,Z7080,Z1658,Z1658⟩,(R u57 Z2953 57),(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6031,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z7172,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z4759 u8 8) u42 42) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1214,Z6304,Z1214,Z1214⟩,⟨Z2404,Z7680,Z2404,Z2404⟩,Z3273⟩,⟨⟨Z679,(R (R Z4876 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1403 27),Z6717,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2691 116),Z3495⟩,⟨⟨(R Z827 u72 72),Z5660,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),Z6927,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2874,Z3786⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4512,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1122 85),Z6092,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z7341,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z508 74),(R (R Z4796 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1252 u72 72),Z6357,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u46 Z2439 46),Z3297⟩,⟨⟨Z711,(R Z5019 u36 36),Z711,Z711⟩,⟨(R u85 Z1475 85),Z6765,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 (R u85 Z2742 85) 101),Z3579⟩,⟨⟨Z909,(R Z5784 u36 36),Z909,Z909⟩,⟨(R u91 Z1598 91),Z6958,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2898 116),Z3830⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4593 u42 42),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1139,Z6116,Z1139,Z1139⟩,⟨(R (R Z2220 u99 99) u108 108),Z7429,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3197⟩,⟨⟨Z565,(R (R Z4814 u8 8) u72 72),Z565,Z565⟩,⟨(R u74 Z1347 74),Z6482,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2537,Z3339⟩,⟨⟨Z757,Z5329,Z757,Z757⟩,⟨Z1516,Z6801,Z1516,Z1516⟩,Z2788,Z3639⟩,⟨⟨(R u27 Z945 27),Z5954,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,Z7053,Z1646,Z1646⟩,(R u121 Z2939 121),Z3880⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4716,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1184,Z6245,Z1184,Z1184⟩,⟨(R u101 Z2317 101),Z7509,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩,⟨⟨Z643,(R (R Z4854 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1387 91),Z6532,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2621 116),Z3388⟩,⟨⟨(R Z798 u8 8),Z5509,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,Z6881,Z1538,Z1538⟩,Z2829,Z3729⟩,⟨⟨Z1026,Z5983,Z1026,Z1026⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z7092,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,(R u121 Z2976 121),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4024 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1031 116),Z6012,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z7115,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4735 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1190 85),Z6281,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z7521,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,Z3260⟩,⟨⟨Z656,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z656,Z656⟩,⟨(R u91 Z1392 91),Z6686,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u116 Z2679 116),Z3447⟩,⟨⟨Z804,Z5529,Z804,Z804⟩,⟨Z1543,Z6887,Z1543,Z1543⟩,Z2841,Z3747⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4356,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z6042,Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z7304,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4767 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1225 u8 8),Z6332,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2416,Z7725,Z2416,Z2416⟩,Z3278⟩,⟨⟨(R u46 Z687 46),(R (R Z4888 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1424 91),Z6729,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2696 116),Z3545⟩,⟨⟨(R u65 Z866 65),Z5741,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z6934,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2886 116),Z3814⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4540,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u85 Z1127 85),Z6097,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2096 121),Z7352,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3155⟩,⟨⟨(R u27 Z522 27),(R (R Z4801 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6390,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u46 Z2451 46),Z3304⟩,⟨⟨Z728,(R Z5027 u42 42),Z728,Z728⟩,⟨(R u85 Z1487 85),Z6777,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2762,Z3602⟩,⟨⟨Z922,(R Z5793 u42 42),Z922,Z922⟩,⟨Z1622,Z6981,Z1622,Z1622⟩,(R u116 (R u104 Z2904 104) 116),Z3854⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4660,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1158,Z6157,Z1158,Z1158⟩,⟨(R u44 Z2242 44),Z7441,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u74 Z593 74),(R (R Z4820 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1353 74),Z6515,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u116 Z2571 116),Z3359⟩,⟨⟨Z765,Z5350,Z765,Z765⟩,⟨Z1526,Z6824,Z1526,Z1526⟩,(R Z2802 u102 102),Z3647⟩,⟨⟨(R u91 Z979 91),Z5959,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1651,Z7066,Z1651,Z1651⟩,(R u121 Z2944 121),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4040 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,Z6020,Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z7125,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z322 u8 8),(R (R Z4743 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1201,Z6293,Z1201,Z1201⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z7564,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,Z3265⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),Z6704,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 Z2684 116),Z3465⟩,⟨⟨Z810,(R Z5547 u36 36),Z810,Z810⟩,⟨Z1547,Z6898,Z1547,Z1547⟩,Z2855,Z3753⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4444,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1109,Z6054,Z1109,Z1109⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7309,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z496 74),(R (R Z4784 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1236,Z6342,Z1236,Z1236⟩,⟨Z2430,Z7732,Z2430,Z2430⟩,Z3282⟩,⟨⟨Z699,(R (R Z4899 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1428 91),Z6734,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2700,Z3551⟩,⟨⟨Z884,Z5750,Z884,Z884⟩,⟨(R u91 Z1585 91),Z6944,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2890 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4556 u36 36) u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1131 85),Z6105,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2170,Z7399,Z2170,Z2170⟩,Z3173⟩,⟨⟨(R u91 Z548 91),(R (R Z4805 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6400,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2471,Z3314⟩,⟨⟨Z742,Z5123,Z742,Z742⟩,⟨Z1501,Z6782,Z1501,Z1501⟩,Z2771,Z3616⟩,⟨⟨Z930,Z5870,Z930,Z930⟩,⟨Z1634,Z6991,Z1634,Z1634⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4680,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1176 85),Z6162,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7481,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3211⟩,⟨⟨(R u74 Z605 74),(R (R Z4834 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1379 91),Z6524,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u116 Z2582 116),Z3376⟩,⟨⟨Z771,Z5370,Z771,Z771⟩,⟨Z1530,Z6834,Z1530,Z1530⟩,Z2806,Z3665⟩,⟨⟨Z1001,Z5970,Z1001,Z1001⟩,⟨Z1655,Z7071,Z1655,Z1655⟩,(R u57 Z2948 57),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1073 85),Z6026,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1896 101),Z7165,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z343,(R (R Z4756 u8 8) u72 72),Z343,Z343⟩,⟨Z1208,Z6301,Z1208,Z1208⟩,⟨Z2392,Z7641,Z2392,Z2392⟩,Z3269⟩,⟨⟨Z673,(R (R (R Z4869 u8 8) u42 42) u72 72),Z673,Z673⟩,⟨(R u27 Z1400 27),Z6713,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2688 116),Z3475⟩,⟨⟨Z822,Z5605,Z822,Z822⟩,⟨Z1551,Z6918,Z1551,Z1551⟩,Z2861,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,Z6082,Z1113,Z1113⟩,⟨(R u101 Z2000 101),Z7332,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z504 74),(R (R Z4788 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1249,Z6353,Z1249,Z1249⟩,Z2435,Z3290⟩,⟨⟨Z705,(R (R Z4903 u8 8) u72 72),Z705,Z705⟩,⟨Z1447,Z6745,Z1447,Z1447⟩,(R u101 Z2734 101),Z3572⟩,⟨⟨Z904,(R (R Z5758 u36 36) u42 42),Z904,Z904⟩,⟨(R u91 Z1592 91),Z6954,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u104 Z2895 104),Z3824⟩⟩,⟨⟨⟨Z141,(R Z4584 u36 36),Z141,Z141⟩,⟨Z1136,Z6112,Z1136,Z1136⟩,⟨Z2209,Z7409,Z2209,Z2209⟩,Z3180⟩,⟨⟨(R u91 Z557 91),(R (R Z4811 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1330 u10 10),Z6473,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u57 Z2493 57),Z3321⟩,⟨⟨Z753,Z5146,Z753,Z753⟩,⟨Z1510,Z6792,Z1510,Z1510⟩,(R Z2778 u38 38),Z3633⟩,⟨⟨Z934,Z5910,Z934,Z934⟩,⟨Z1642,Z7034,Z1642,Z1642⟩,(R u121 Z2935 121),Z3868⟩⟩,⟨⟨⟨Z247,Z4700,Z247,Z247⟩,⟨Z1181,Z6234,Z1181,Z1181⟩,⟨(R u37 Z2291 37),Z7488,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3233⟩,⟨⟨Z621,(R (R (R Z4849 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u91 Z1383 91),Z6529,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u35 Z2606 35),Z3384⟩,⟨⟨Z777,(R Z5465 u36 36),Z777,Z777⟩,⟨Z1535,Z6875,Z1535,Z1535⟩,Z2819,Z3697⟩,⟨⟨(R u116 Z1019 116),Z5976,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7083,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2973 121),(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6032,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z7293,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u44 Z3064 44)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4761 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1216,Z6305,Z1216,Z1216⟩,⟨Z2406,Z7681,Z2406,Z2406⟩,Z3274⟩,⟨⟨(R u46 Z680 46),(R (R Z4879 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1404 27),Z6719,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2692 116),Z3508⟩,⟨⟨(R Z828 u72 72),Z5662,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z6929,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2880 u40 40) u52 52),Z3787⟩⟩,⟨⟨⟨Z88,(R Z4516 u36 36),Z88,Z88⟩,⟨(R u85 Z1123 85),Z6093,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z7342,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z509 74),(R (R Z4797 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1253 u72 72),Z6358,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u44 Z2441 44),Z3299⟩,⟨⟨(R u74 Z714 74),(R Z5021 u42 42),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1476,Z6767,Z1476,Z1476⟩,(R u101 (R u85 Z2745 85) 101),Z3589⟩,⟨⟨Z910,(R Z5785 u36 36),Z910,Z910⟩,⟨Z1606,Z6971,Z1606,Z1606⟩,(R u104 Z2899 104),Z3835⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4605 u42 42),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1140,Z6121,Z1140,Z1140⟩,⟨(R (R Z2221 u99 99) u108 108),Z7431,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,Z3199⟩,⟨⟨(R u44 Z574 44),(R (R Z4815 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1348,Z6485,Z1348,Z1348⟩,Z2541,Z3351⟩,⟨⟨Z758,Z5337,Z758,Z758⟩,⟨Z1521,Z6803,Z1521,Z1521⟩,Z2790,Z3641⟩,⟨⟨(R u27 Z954 27),Z5955,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z7054,Z1647,Z1647⟩,(R u121 Z2940 121),Z3881⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4720,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1186 85),Z6246,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2320 101),Z7510,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3247⟩,⟨⟨Z644,(R (R Z4855 u8 8) u72 72),Z644,Z644⟩,⟨(R u91 Z1388 91),Z6678,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2627 116),Z3390⟩,⟨⟨(R Z799 u8 8),Z5510,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,Z6882,Z1539,Z1539⟩,Z2830,Z3742⟩,⟨⟨Z1027,Z5984,Z1027,Z1027⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z7093,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R u121 Z2977 121),(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24354 ok24354)
