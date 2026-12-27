import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s37039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 109961767157790) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 9395896371) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 8781532962685419290638) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 81605370723245044522893318) (lf 3195197) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772115107) (lf 1144050654458658936) (lf 15772115107) (lf 15772115107)) (node (lf 8412670170696942895236) (lf 1112511164757819428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 999883785980477466) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3825475609) (lf 3375481) (lf 3825475609) (lf 3825475609)) (node (lf 7084346957107568115856) (lf 900822190524940316) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241820755) (lf 999877191997833230) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 846766895268331556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326811) (lf 1135014320159031342) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416524441) (lf 1117002670428586030) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 1153030365654286406) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 8191237177614407335996) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1116985076229275688) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 140754065391744) (lf 17114325151) (lf 17114325151)) (node (lf 6778806309) (lf 9445723835731228196878) (lf 6778806309) (lf 6778806309))) (node (node (lf 87970662170764) (lf 3211591) (lf 87970662170764) (lf 87970662170764)) (node (lf 12684992653) (lf 900818891721572376) (lf 12684992653) (lf 12684992653)) (node (lf 15570903238) (lf 1112510066051481648) (lf 15570903238) (lf 15570903238)) (node (lf 16040943843) (lf 6936768493214165762080) (lf 16040943843) (lf 16040943843))) (node (node (lf 120409073868947) (lf 107212853870620) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568025198314593337380) (lf 8412490003615593103390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839052823) (lf 792721504743063584) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 1044925280483409956) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104910) (lf 1026927930309902400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 1008916280579457088) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 5903651735997144842254) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345000124) (lf 8781695117560772362300) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3440927) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 864793392700719162) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744817) (lf 891797393312735258) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867796758692) (lf 7231862351899992031258) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14295670931) (lf 3277145) (lf 14295670931) (lf 14295670931)) (node (lf 11879702671) (lf 8265105198911463276568) (lf 11879702671) (lf 11879702671)) (node (lf 1925315) (lf 999902483382517820) (lf 1925315) (lf 1925315)) (node (lf 8523735087) (lf 882793493264105504) (lf 8523735087) (lf 8523735087))) (node (node (lf 121506840682651) (lf 954870333587488792) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564857) (lf 1035937876733116456) (lf 1564857) (lf 1564857)) (node (lf 6510256153) (lf 1044925282899525668) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 8560136023695180660784) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954589) (lf 1144031966183538774) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 1117018065336205412) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 8191075022739054264334) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 990900775847329862) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 145138219417606) (lf 3457327) (lf 145138219417606) (lf 145138219417606)) (node (lf 101716705222821) (lf 136352864796792) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602263833815416992) (lf 882793495881351200) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266164902) (lf 846761397710192666) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5838725143) (lf 3424615) (lf 5838725143) (lf 5838725143)) (node (lf 26941189365801) (lf 8412471988117571960860) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989263) (lf 130853897093200) (lf 6375989263) (lf 6375989263)) (node (lf 7449944145) (lf 8781641058972081029152) (lf 7449944145) (lf 7449944145))) (node (node (lf 121508719730829) (lf 1116999920575774750) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 999902480765272124) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 999895880608383024) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7084274890716363292816) (lf 864774701003046936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472885) (lf 135800021942298) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838175) (lf 8117360104038119899150) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590849) (lf 1071978764487606352) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 548869) (lf 9482770506747171569856) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608610) (lf 1026907586123563038) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 120958292688988) (lf 8523341883) (lf 8523341883)) (node (lf 123709958095008) (lf 8191246159524894654478) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 113810124972175) (lf 3408193) (lf 113810124972175) (lf 113810124972175)) (node (lf 128655344107682) (lf 7084252369413516525592) (lf 128655344107682) (lf 128655344107682)) (node (lf 12027736546106338197510) (lf 1112492473865175088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 8560280126788628873242) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 101165808427158) (lf 3539321) (lf 101165808427158) (lf 101165808427158)) (node (lf 864788446912512144) (lf 9298023790048298139676) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 7852433477) (lf 720660612170121242) (lf 7852433477) (lf 7852433477)) (node (lf 2007251) (lf 7305793448880598712356) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326799) (lf 1026927929504596020) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751533025091634) (lf 8264979113515059462196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510733455517) (lf 130851279847504) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389566557) (lf 891816085681651772) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 864785696119324716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 1112485874513608718) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778560549) (lf 9445804900524521013262) (lf 6778560549) (lf 6778560549))) (node (node (lf 96767761850508) (lf 3162443) (lf 96767761850508) (lf 96767761850508)) (node (lf 103915460010125) (lf 9150395792063801491480) (lf 103915460010125) (lf 103915460010125)) (node (lf 876623) (lf 1112516663121346608) (lf 876623) (lf 876623)) (node (lf 2056427) (lf 8117360113933724549152) (lf 2056427) (lf 2056427))) (node (node (lf 981886983818403986) (lf 107215269789760) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685090997) (lf 1008916278297755678) (lf 12685090997) (lf 12685090997)) (node (lf 1108007568553951430) (lf 87970326118432) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 8560280132286187012132) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793625) (lf 116561655914580) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 9298167925027583557696) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 7305604285601620901902) (lf 53332690034719) (lf 53332690034719)) (node (lf 2089087) (lf 8117459212916736180292) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3244321) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 1116994971833925690) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557105825) (lf 98416626106394) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798886) (lf 8781388854094412939290) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147957893) (lf 3277149) (lf 12147957893) (lf 12147957893)) (node (lf 105015240155279) (lf 9298167903037351002136) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 1112516664463523908) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 8781532972581023940640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914386186381) (lf 878300893853155356) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564851) (lf 9150539916047970631720) (lf 1564851) (lf 1564851)) (node (lf 1549291054145634328) (lf 882802293383659568) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 991351) (lf 882802289357127728) (lf 991351) (lf 991351))) (node (node (lf 106113677910161) (lf 1144037459110920259) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187765) (lf 9150593983432754987092) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 6493992582353198022670) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 1153030364848586822) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95117487743109) (lf 3309873) (lf 95117487743109) (lf 95117487743109)) (node (lf 828759099802173604) (lf 1135023663994601556) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630403) (lf 98417028759584) (lf 1630403) (lf 1630403)) (node (lf 66527500755045) (lf 8781496940485470027802) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429659287) (lf 3195245) (lf 14429659287) (lf 14429659287)) (node (lf 4362477615) (lf 6862963500321660567580) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 999920075568562268) (lf 13893165199) (lf 13893165199)) (node (lf 1056873) (lf 8781695102167609573408) (lf 1056873) (lf 1056873))) (node (node (lf 52229017165851) (lf 1008913530189774888) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 891820487754694724) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 8191345257408394657840) (lf 2056315) (lf 2056315))) (node (node (lf 8265006124671624741008) (lf 774704907478728732) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103915996946589) (lf 96766418903088) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329633) (lf 9445525677347623534606) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658034785) (lf 1153052355081388112) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 774711504548495400) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 127552744914995) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 990869989521752078) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837190414786694) (lf 3547567) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3288703013) (lf 900812294651707416) (lf 3288703013) (lf 3288703013)) (node (lf 8486466157489772093634) (lf 891811144321777712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425576) (lf 7231862355198526914592) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 85232590831888008332066826) (lf 3391869) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 134705007206597) (lf 882790198755754010) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 8560172045895129923620) (lf 2023635) (lf 2023635))) (node (node (lf 105014032031887) (lf 954870335869190202) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107355) (lf 8412724202890844700724) (lf 12685107355) (lf 12685107355)) (node (lf 123709890928797) (lf 1071977666989375580) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768189) (lf 1044938474622943292) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 565253) (lf 3391763) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 1135001673762045996) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 135799216144398) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134705812644037) (lf 7231844337501482516506) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1269907) (lf 3342667) (lf 1269907) (lf 1269907)) (node (lf 34637904994319) (lf 963880281621315608) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695949) (lf 1153018270220443696) (lf 1695949) (lf 1695949)) (node (lf 8389484645) (lf 9445525687243228184608) (lf 8389484645) (lf 8389484645))) (node (node (lf 51129505521691) (lf 123154966773771) (lf 51129505521691) (lf 51129505521691)) (node (lf 134702859460773) (lf 9297933724652820332584) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 1071944681640542240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8781695104366632828964) (lf 7852564533) (lf 7852564533))) (node (node (lf 53330676293657) (lf 126457260564582) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 1008923977697722454) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 9445426598155821203470) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358985967) (lf 1071964470836330564) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 3825541157) (lf 1008911879311720512) (lf 3825541157) (lf 3825541157)) (node (lf 141300197695665) (lf 1071941381091909658) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 792718202181648410) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14295670917) (lf 3211615) (lf 14295670917) (lf 14295670917)) (node (lf 16040452263) (lf 8264852999531353325596) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 135802974240838) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 8781541979780278698016) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12684894365) (lf 963877533110681628) (lf 12684894365) (lf 12684894365)) (node (lf 1564823) (lf 9150593959243499175976) (lf 1564823) (lf 1564823)) (node (lf 1549304248956256280) (lf 999895883695505456) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2089207) (lf 8781532981377116962864) (lf 2089207) (lf 2089207))) (node (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 9298194964217533874272) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 8117306060842591354894) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658083961) (lf 8781650087062056714310) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 918828891648401540) (lf 3359031) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1044936280432255142) (lf 1026943870007279712) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1459221260487139394) (lf 1071944679626792992) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500754985) (lf 8781532969282489057306) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429708439) (lf 3375473) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 9297933718055750565916) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580942) (lf 720654015100354574) (lf 184724396580942) (lf 184724396580942)) (node (lf 1056817) (lf 7305703376888051138596) (lf 1056817) (lf 1056817))) (node (node (lf 34636696870927) (lf 1135014319756378152) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120639513) (lf 8265096202707324796972) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1044942875085570116) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 8560289146082511536176) (lf 17114833147) (lf 17114833147))) (node (node (lf 6644080675) (lf 963856091828633628) (lf 6644080675) (lf 6644080675)) (node (lf 7084401006900703232156) (lf 135802303643708) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 8191201123528620867598) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002361) (lf 9445777921807710224476) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 109962438246440) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 130851279921262) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 1152999578523009038) (lf 15369789603) (lf 15369789603))) (node (node (lf 97316511015053) (lf 3260741) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685025453) (lf 8264916047727113371672) (lf 12685025453) (lf 12685025453)) (node (lf 128106595147973) (lf 98418102501424) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 8191093047033168429088) (lf 1925227) (lf 1925227))) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 9371954881531346681884) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364932) (lf 999883789067599898) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 8117459195324550135844) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592719) (lf 109964250579008) (lf 122608365592719) (lf 122608365592719)) (node (lf 16845856923) (lf 1008916280176803898) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811344076) (lf 1153043559793819742) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 8560280145480326545468) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 1135002773273673774) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228420168508112928) (lf 738675004706947098) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1099005867797004484) (lf 8191075029336124031002) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10537345171) (lf 3260753) (lf 10537345171) (lf 10537345171)) (node (lf 91277957943850287122137102) (lf 1117002668952191000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695939) (lf 103359462211635) (lf 1695939) (lf 1695939)) (node (lf 1639378441198141484) (lf 8191201133424225517600) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 10478164998020239958042) (lf 139651064135806) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 7896071247040891846696) (lf 516153) (lf 516153)) (node (lf 8120967255) (lf 891802895568650276) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 7305757426680649449520) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625756967207516225560) (lf 963886881576763476) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221912093) (lf 1117015866312949856) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 7231844330904412749838) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 9445723865418042146884) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1188972293469028356) (lf 3424553) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 89464347826477860678582308) (lf 116561655496788) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933595545776) (lf 846775146974248992) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 8781442897289941483546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087250788484) (lf 3342687) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 131403384938639) (lf 6420223628153316507676) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 135804584968272) (lf 6375989319) (lf 6375989319)) (node (lf 909417) (lf 1071944679627030560) (lf 909417) (lf 909417))) (node (node (lf 121508719763613) (lf 1135014318951071772) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023575) (lf 9150620980841263448104) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 882808890453426236) (lf 8255152219) (lf 8255152219)) (node (lf 113643749955258445950943288) (lf 8191246178216592326704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 106113677861009) (lf 1135043458626453624) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021037) (lf 135801497608240) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 6936768483318561112078) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658083905) (lf 1044956066809086032) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 9961448981879698046982) (lf 3522871) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15772016813) (lf 1035953268285292644) (lf 15772016813) (lf 15772016813)) (node (lf 125908377215173) (lf 1112485875990003748) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032745) (lf 8560181047596826542106) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214797335) (lf 3539313) (lf 2214797335) (lf 2214797335)) (node (lf 106114751766697) (lf 7084360458003596869660) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698602707) (lf 882783601685987342) (lf 14698602707) (lf 14698602707)) (node (lf 7047094321) (lf 8560081973902582349860) (lf 7047094321) (lf 7047094321))) (node (node (lf 86441664369572614550798358) (lf 1026927928967725100) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622837) (lf 9150593961442522431532) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 990900779068653638) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 9445777897618454413360) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368227) (lf 1134992877669023772) (lf 1368227) (lf 1368227)) (node (lf 9298010295745849426076) (lf 135802840514628) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510223393) (lf 7305793436785970806798) (lf 6510223393) (lf 6510223393)) (lf 141304358969537))))) (node (node (node (node (node (lf 90117) (lf 141303956119745) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 954849992085504030) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 12013633616) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 9445615749340171108366) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 87420906365063) (lf 3309885) (lf 87420906365063) (lf 87420906365063)) (node (lf 102266259734690) (lf 1144052853481914492) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670172895966150788) (lf 846773490995847216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 1044919782925271066) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 466969) (lf 3408249) (lf 466969) (lf 466969)) (node (lf 864788446912544936) (lf 8264979100320919928860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 51132995625029) (lf 1044913188271620110) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 8191201135623248773156) (lf 2023669) (lf 2023669))) (node (node (lf 88521357582479) (lf 878307492533633076) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 9150593962542034059310) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441811996) (lf 120955675050064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 8560172059089269456956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 1134999474738790440) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 806229005224329230) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8560289127390813863950) (lf 7047258181) (lf 7047258181))) (node (node (lf 96766755192972) (lf 3227975) (lf 96766755192972) (lf 96766755192972)) (node (lf 103915728511141) (lf 7822230218754297856024) (lf 103915728511141) (lf 103915728511141)) (node (lf 15570903236) (lf 999897535378866224) (lf 15570903236) (lf 15570903236)) (node (lf 16846282987) (lf 7231916398394055458848) (lf 16846282987) (lf 16846282987))) (node (node (lf 837756402579759250) (lf 107213659177000) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716799950966136882) (lf 900818892124225566) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631495) (lf 846764700271607840) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 1071946878650286116) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843072142) (lf 1116999922857476160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026781) (lf 1026930679088971840) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 6051225688587089690638) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153060609606779068) (lf 9445777904215524180028) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 122887) (lf 3490079) (lf 122887) (lf 122887)) (node (lf 11745419399) (lf 109963646206010) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744801) (lf 891811142845382682) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 738675006653104154) (lf 1892455) (lf 1892455))) (node (node (lf 10537345157) (lf 3178845) (lf 10537345157) (lf 10537345157)) (node (lf 16040468655) (lf 9150548914451132366872) (lf 16040468655) (lf 16040468655)) (node (lf 1925339) (lf 1112511166368432188) (lf 1925339) (lf 1925339)) (node (lf 61030076833839) (lf 8117450185926272122912) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537361549) (lf 963877532842246168) (lf 10537361549) (lf 10537361549)) (node (lf 1515687) (lf 1117002670025932840) (lf 1515687) (lf 1515687)) (node (lf 8120868889) (lf 1071946880663797796) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 8781496952580097933360) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357598865) (lf 1026943873429831776) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570810909) (lf 1117019164847833190) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612375) (lf 8560009904213916385294) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 999907975236288582) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 145138219417604) (lf 3506479) (lf 145138219417604) (lf 145138219417604)) (node (lf 128104984289445) (lf 138551888052348) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 891800691847618592) (lf 565315) (lf 565315)) (node (lf 9076870067985174806694) (lf 8117414153830718210074) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268893331) (lf 3457383) (lf 10268893331) (lf 10268893331)) (node (lf 3288719405) (lf 9150341751067296202780) (lf 3288719405) (lf 3288719405)) (node (lf 7449731087) (lf 135805658841168) (lf 7449731087) (lf 7449731087)) (node (lf 7449944113) (lf 9445723845626832846880) (lf 7449944113) (lf 7449944113))) (node (node (lf 8117414157133615939724) (lf 1144021518340046878) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3825639449) (lf 7084387488397454164012) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 1044938477039059004) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 1044931877553176624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8264866511433774596240) (lf 109961364504600) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557073053) (lf 98417029251104) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338081) (lf 8191147080333092323342) (lf 6510338081) (lf 6510338081)) (node (lf 8658067553) (lf 1153043558988234832) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155655) (lf 1157564759124213952) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1116979578671136798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 135804451127388) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564941984) (lf 8560181040999756775438) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 113811198713999) (lf 3440961) (lf 113811198713999) (lf 113811198713999)) (node (lf 128655344124066) (lf 900805697581842456) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821735768159698950) (lf 882803945067020336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474212521) (lf 8781641055673546145818) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 864788446778294416) (lf 1008916278163537948) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510330785989) (lf 738675010679635994) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007219) (lf 882795692287361060) (lf 2007219) (lf 2007219))) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 140746884644944) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389369917) (lf 9445624781828193304636) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 954857688666898476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 882803942785318926) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108474425541) (lf 6051252716781923729434) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 7084387477402337886232) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 647179) (lf 1071953475719815216) (lf 647179) (lf 647179)) (node (lf 876645) (lf 8191147090228696973344) (lf 876645) (lf 876645))) (node (node (lf 981886983952621714) (lf 13423370384) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622757) (lf 1117002669354844190) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568553951382) (lf 990879888347725856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 8781641061171104284708) (lf 8389566549) (lf 8389566549))) (node (node (lf 53330676293663) (lf 117661167542358) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 9371954901322555981888) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 693632413309550606) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 990899676335702084) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764852231) (lf 3277089) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 1135009370343440442) (lf 1384489) (lf 1384489)) (node (lf 141300197728433) (lf 135800021450778) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777123) (lf 6936768489915630878746) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14295441541) (lf 3293533) (lf 14295441541) (lf 14295441541)) (node (lf 131404458762415) (lf 7084261378811794538524) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 1071964470836232243) (lf 14832738445) (lf 14832738445)) (node (lf 140203773255855) (lf 9445615759235775758368) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506572230797) (lf 878307490923020316) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466535) (lf 8265105207707556298792) (lf 1466535) (lf 1466535)) (node (lf 12691900407449786155032) (lf 891809492638416944) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1040503) (lf 8117450194722365145136) (lf 1040503) (lf 1040503))) (node (node (lf 123705863954577) (lf 1144037463741677664) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187757) (lf 9150593984532266614870) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 7231862345302922264590) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 8560280150977884684358) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 95118293082253) (lf 3375413) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123428) (lf 1144030863249358932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728707) (lf 87968916832288) (lf 1728707) (lf 1728707)) (node (lf 57731273498665) (lf 9445579727140221845530) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 4362477613) (lf 7084324429206577840156) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 1071977664975962163) (lf 16040845519) (lf 16040845519)) (node (lf 860241) (lf 9445804910420125663264) (lf 860241) (lf 860241))) (node (node (lf 18144022421519) (lf 1026927928699289640) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120705081) (lf 9298023798844391161900) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 107761535418436) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 8560280138883256778800) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671490523280) (lf 864776900026302492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905971885) (lf 98418102992944) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321745) (lf 7231970431693979353102) (lf 6510321745) (lf 6510321745)) (node (lf 8658034753) (lf 8781650099156684619868) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 783718703803252776) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575583) (lf 135805256433768) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 999877188910710798) (lf 7181492323) (lf 7181492323))) (node (node (lf 927837191354318991) (lf 3178821) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094042157) (lf 8264898033328603856920) (lf 4094042157) (lf 4094042157)) (node (lf 7896134315035445444742) (lf 891809491229130800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 7305649331493499338784) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 85232590957989897477251082) (lf 3416479) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 9371909845535072895004) (lf 417811) (lf 417811)) (node (lf 14832804037) (lf 891797398010511386) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 8781532974780047196196) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076303) (lf 1008913531397734458) (lf 122606218076303) (lf 122606218076303)) (node (lf 16845873339) (lf 9298167918430513791028) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218653) (lf 1153042460282191964) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 1071960072789819452) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 4630814725) (lf 4630814725)) (node (lf 6912548903) (lf 837765197866680366) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 999897533097164814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705812644005) (lf 7305631313796454940698) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1728659) (lf 3178833) (lf 1728659) (lf 1728659)) (node (lf 61026184060943) (lf 1008916277895102488) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 1153019922709741616) (lf 1679555) (lf 1679555)) (node (lf 1024101) (lf 7231970441589584003104) (lf 1024101) (lf 1024101))) (node (node (lf 51131384569883) (lf 123158389719136) (lf 51131384569883) (lf 51131384569883)) (node (lf 16443220149) (lf 7822257249148155150376) (lf 16443220149) (lf 16443220149)) (node (lf 6510272597) (lf 1153009474933358624) (lf 6510272597) (lf 6510272597)) (node (lf 7852433461) (lf 9445777891021384646692) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625612834976808796184) (lf 136352865214584) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 1117010368754810966) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 6051252710184853962766) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 1153029265336959044) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 13355901063) (lf 13355901063)) (node (lf 7046766629) (lf 1116998270368809024) (lf 7046766629) (lf 7046766629)) (node (lf 141300197695649) (lf 806241101060374560) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608413863) (lf 8117360110635189665818) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 810733705035399300) (lf 3244383) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12819226767) (lf 9297870667660967264284) (lf 12819226767) (lf 12819226767)) (node (lf 6376005711) (lf 120958292295760) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712696787118) (lf 990879885126402080) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14832378013) (lf 1008913529384468508) (lf 14832378013) (lf 14832378013)) (node (lf 2023615) (lf 9298167911833444024360) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 1044931879969292336) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 9445615768031868780592) (lf 2023655) (lf 2023655))) (node (node (lf 106113677893777) (lf 1144039662764933220) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399665309) (lf 9298276029010826690656) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 8191093037137563779086) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808609) (lf 8781695123058330501190) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 918828892453732493) (lf 3408183) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1044936280432255140) (lf 1117015862554853472) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1459212463387459588) (lf 1071944680231256096) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8121032805) (lf 9445615755937240875034) (lf 8121032805) (lf 8121032805))) (node (node (lf 14429642887) (lf 3441009) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 7084333436405832597532) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 738668413609869326) (lf 5839167571) (lf 5839167571)) (node (lf 663601) (lf 792723699739787300) (lf 663601) (lf 663601))) (node (node (lf 52228882915343) (lf 878300894926897196) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 9150539918246993887276) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 1071964472849842244) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 8781650074967428808752) (lf 16980599019) (lf 16980599019))) (node (node (lf 11208532131) (lf 1008892088102420508) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 107761535320115) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555735073) (lf 8560136005003482988558) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002337) (lf 8781695136252470034526) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 1008898685172187176) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 135805659086958) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 8191345238716696985614) (lf 15504007331) (lf 15504007331))) (node (node (lf 97317584773263) (lf 3293509) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686285) (lf 9150359763266782461976) (lf 11879686285) (lf 11879686285)) (node (lf 13490503876) (lf 96765009854512) (lf 13490503876) (lf 13490503876)) (node (lf 909419) (lf 8560027928508030550048) (lf 909419) (lf 909419))) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466515) (lf 7822176178857304195102) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 1044919785341386778) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8560181053094384680996) (lf 1859763) (lf 1859763))) (node (node (lf 7010483411371519295630) (lf 954870336271843392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 8486457139288823463994) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 1071984264059142248) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664395965) (lf 9445723861019995635772) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1351813) (lf 3326235) (lf 1351813) (lf 1351813)) (node (lf 11342766215) (lf 837768496401563700) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 806241100657721370) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099005867797004452) (lf 8560009910810986151962) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12147957907) (lf 3342673) (lf 12147957907) (lf 12147957907)) (node (lf 11142328850567594819598) (lf 7896161310237346398232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794255) (lf 103366106153020) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 8560136014899087638560) (lf 1957999) (lf 1957999))) (node (node (lf 10805813403) (lf 878287699444989976) (lf 10805813403) (lf 10805813403)) (node (lf 466983) (lf 9150449844055423057960) (lf 466983) (lf 466983)) (node (lf 6510272537) (lf 90169349373988) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 846773492338098224) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756967207516209176) (lf 1008922877850550356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 1135030264822464608) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195679) (lf 7305631307199385174030) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824415) (lf 8781650085962545086532) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 145137145528324) (lf 3457321) (lf 145137145528324) (lf 145137145528324)) (node (lf 97318121824421) (lf 117661167124566) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545760) (lf 846764698862321696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 9445525683944693301274) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 954862087519223940) (lf 3514795) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 131404458745999) (lf 7084306414808068325404) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 127555362160720) (lf 7449731143) (lf 7449731143)) (node (lf 1056879) (lf 1153009474127659040) (lf 1056879) (lf 1056879))) (node (node (lf 12684861581) (lf 1144021518205829148) (lf 12684861581) (lf 12684861581)) (node (lf 9076653869361316282518) (lf 6862999537914772619308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 891816089708183612) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283625) (lf 8781541988576371720240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123705863905425) (lf 1144050657881211000) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021021) (lf 98415821291534) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329693) (lf 7231916388498450808846) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023611969) (lf 1071977664975962192) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9961593097067773902854) (lf 3359035) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550774947) (lf 1117018061578109028) (lf 12550774947) (lf 12550774947)) (node (lf 8412670172896167502018) (lf 882803944261713956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835916005) (lf 8781541976481743814682) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 204823) (lf 3391859) (lf 204823) (lf 204823)) (node (lf 97318390276241) (lf 8264952078723155656732) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 891790800940744718) (lf 14430134419) (lf 14430134419)) (node (lf 8657707057) (lf 8781442902787499622436) (lf 8657707057) (lf 8657707057))) (node (node (lf 88521357615255) (lf 1135014320024813612) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526441) (lf 9298167914032467279916) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 999907978323411014) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 9445804919216218685488) (lf 17114816731) (lf 17114816731))) (node (node (lf 1859747) (lf 756691608480841758) (lf 1859747) (lf 1859747)) (node (lf 9298023808193998979228) (lf 108861046964275) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838113) (lf 882783597659455502) (lf 8657838113) (lf 8657838113)) (lf 141304358772929))))) (node (node (node (node (node (lf 155653) (lf 1157564759124410592) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 963857191340261406) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 9396215888) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 891790796914212878) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 96216999387271) (lf 3350935) (lf 96216999387271) (lf 96216999387271)) (node (lf 128654538801314) (lf 5829873772398985314328) (lf 128654538801314) (lf 128654538801314)) (node (lf 1630279) (lf 846775148047990832) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 1071941381092147226) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10805780631) (lf 3424633) (lf 10805780631) (lf 10805780631)) (node (lf 797232803100295312) (lf 9297996768450533867548) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6241820741) (lf 1071934786035892238) (lf 6241820741) (lf 6241820741)) (node (lf 2056437) (lf 8560136017098110894116) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326807) (lf 109964250480692) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622809) (lf 9298167915131978907694) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 122055186694224) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067549) (lf 8781532987974186729532) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 810742500590780460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260897) (lf 806232303759261710) (lf 35738356260897) (lf 35738356260897)) (node (lf 7047258149) (lf 8781695092272004923406) (lf 7047258149) (lf 7047258149))) (node (node (lf 792721505079378060) (lf 3260743) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318390243469) (lf 7896017195049270280216) (lf 97318390243469) (lf 97318390243469)) (node (lf 647235) (lf 1112511165563125808) (lf 647235) (lf 647235)) (node (lf 1958123) (lf 7305703374689027883040) (lf 1958123) (lf 1958123))) (node (node (lf 981871590655615122) (lf 107214061830190) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363716797751741530148) (lf 8412526032412612132894) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631447) (lf 882793497290637344) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 1153011673150914596) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 1117002671636545600) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 6493947546356924235790) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 9445804925813288452156) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 954865385248292922) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 891797396601225242) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 8191093043734633545754) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12147990681) (lf 3195229) (lf 12147990681) (lf 12147990681)) (node (lf 97318524477583) (lf 8412724187497681911832) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398220994) (lf 107764152664132) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826438324271) (lf 8191237162221244547104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12684861595) (lf 1008913529116033048) (lf 12684861595) (lf 12684861595)) (node (lf 1515671) (lf 7896161319033439420456) (lf 1515671) (lf 1515671)) (node (lf 8120967193) (lf 1153011673956614180) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 9445579739234849751088) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 1117015865977405536) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 8265105231896812109908) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 122610245099679) (lf 8781370833098833657870) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 1044943972181082182) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 122891) (lf 3522863) (lf 122891) (lf 122891)) (node (lf 128105521160357) (lf 139651399680126) (lf 128105521160357) (lf 128105521160357)) (node (lf 581699) (lf 891800695136108576) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 8191201130125690634266) (lf 1908841) (lf 1908841))) (node (node (lf 10671562903) (lf 3539303) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 9297915703657241051164) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 140749501890640) (lf 14966972615) (lf 14966972615)) (node (lf 8657952849) (lf 8781650066171335786528) (lf 8657952849) (lf 8657952849))) (node (node (lf 1302559) (lf 878307491728326696) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 8264979109117012951084) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 1071960074803331132) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 1071953475720052784) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8265006124671624773784) (lf 1008889889079164952) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472877) (lf 135800424595488) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 8560081961807954444302) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658067521) (lf 1071984262045827152) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 286727) (lf 1157564758855778496) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 1134993977180651550) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 122057804316766) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668512) (lf 8781541969884674048014) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 783713206245908614) (lf 3473729) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1112496871911751728) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 8781695098869074690074) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17044376608787) (lf 3219847) (lf 17044376608787) (lf 17044376608787)) (node (lf 434227) (lf 1026930676673052700) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 792718206208180250) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 8117450188125295378468) (lf 2056439) (lf 2056439))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819341499) (lf 8265006135112823734324) (lf 12819341499) (lf 12819341499)) (node (lf 123709890928845) (lf 999920072951316572) (lf 123709890928845) (lf 123709890928845)) (node (lf 114852675792889672658288700) (lf 990895278289190972) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 1008900884195442732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 1112497969141694478) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108474425509) (lf 6493974574551758274586) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10109185075051814371347) (lf 3244363) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 1071955129416925232) (lf 876635) (lf 876635)) (node (lf 1024107) (lf 8560081971703559094304) (lf 1024107) (lf 1024107))) (node (node (lf 1286173) (lf 116561319952468) (lf 1286173) (lf 1286173)) (node (lf 134702591025317) (lf 9150539910550412492830) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 999887087602483232) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 8560289139485441769508) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528777241) (lf 123158725681248) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064438813) (lf 9372062987713613070400) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 8559982882616152113166) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 999906875724660804) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10134610055) (lf 3326241) (lf 10134610055) (lf 10134610055)) (node (lf 2751782949) (lf 1144016569598197818) (lf 2751782949) (lf 2751782949)) (node (lf 141300197728417) (lf 990890334647713818) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608643271) (lf 7231916395095520575514) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14295670937) (lf 3342685) (lf 14295670937) (lf 14295670937)) (node (lf 131403519221903) (lf 900806797361922076) (lf 131403519221903) (lf 131403519221903)) (node (lf 120960037978252) (lf 1112519962998456388) (lf 120960037978252) (lf 120960037978252)) (node (lf 1144045712696983758) (lf 891800692518862880) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 121508719730843) (lf 109964250284060) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466519) (lf 9150548923247225389096) (lf 1466519) (lf 1466519)) (node (lf 1549304248285167640) (lf 96766419140656) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 974951) (lf 8191237171017337569328) (lf 974951) (lf 974951))) (node (node (lf 123708011454623) (lf 1035953271707844708) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 9298167937122211463254) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 7305649321597894688782) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8658083965) (lf 8781641079862801956934) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 774704907479523460) (lf 3391797) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1044931881915957412) (lf 1008923973939626070) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1859779) (lf 135800424103968) (lf 1859779) (lf 1859779)) (node (lf 8121032807) (lf 882790194729222170) (lf 8121032807) (lf 8121032807))) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (node (lf 4362477609) (lf 900814493943431196) (lf 4362477609) (lf 4362477609)) (node (lf 14966972559) (lf 1112519965414375528) (lf 14966972559) (lf 14966972559)) (node (lf 860209) (lf 6936768495413189017636) (lf 860209) (lf 860209))) (node (node (lf 34636831121423) (lf 1035935127954047016) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825541145) (lf 1008916279237279788) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 990899679557025860) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 8781641067768174051376) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 109961632940060) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 96766419460144) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838173) (lf 7305757407988951777294) (lf 8657838173) (lf 8657838173)) (node (lf 70926620958785) (lf 9445732885811436437596) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 837761899331797032) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 130851279847475) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 1044913185855504398) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354310790) (lf 3195205) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094009381) (lf 900814493674995736) (lf 4094009381) (lf 4094009381)) (node (lf 8486430125394151096454) (lf 1112497971423395888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 738678305187987488) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 85232590957988797898440714) (lf 3539325) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 8412724189696705167388) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 84671791235098) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 9445615761434799013924) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592731) (lf 1116999922454822970) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001394393243) (lf 8265006138411358617658) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717709) (lf 1044957168736731230) (lf 139103053717709) (lf 139103053717709)) (node (lf 141304224719069) (lf 1153024867290447932) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155205) (lf 3195163) (lf 1155205) (lf 1155205)) (node (lf 6912598055) (lf 864786795630952494) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288176160) (lf 1071934784022142990) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108474179749) (lf 720660608143589402) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 61026049777679) (lf 1026930676404617240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794253) (lf 1153018270221000752) (lf 1794253) (lf 1794253)) (node (lf 827437) (lf 846764696245076000) (lf 827437) (lf 827437))) (node (node (lf 51131384602653) (lf 136352529252472) (lf 51131384602653) (lf 51131384602653)) (node (lf 16443154597) (lf 900825489865179176) (lf 16443154597) (lf 16443154597)) (node (lf 8120885333) (lf 792723703766319140) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 9445804912619148918820) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756950164884652056) (lf 138551888470140) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 1144031966519083094) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 6493974567954688507918) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887647) (lf 8560280149878373056580) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 7046832169) (lf 1135012668878323776) (lf 7046832169) (lf 7046832169)) (node (lf 141300197630113) (lf 1112485875721568288) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 8191147086930162090010) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 954848893111255172) (lf 3277151) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16040583343) (lf 9371657643955939688476) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 135804450734160) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712428351662) (lf 999887084515360800) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 103914654638221) (lf 1026927927893983260) (lf 103914654638221) (lf 103914654638221)) (node (lf 1368215) (lf 8486529186987256873000) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 1071953477733564464) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 891809488611885104) (lf 2023639) (lf 2023639))) (node (node (lf 123705863938193) (lf 1117019164512288870) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021045) (lf 9372063005305799114848) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 8560027918612425900046) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 9445804931310846591046) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 918828892453707908) (lf 3424567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745468579) (lf 1135030261064368224) (lf 11745468579) (lf 11745468579)) (node (lf 1459221259480481796) (lf 1153019921635999776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258153) (lf 891797393983979546) (lf 7047258153) (lf 7047258153))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524493969) (lf 900815593455075356) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 792711609138413582) (lf 14430150867) (lf 14430150867)) (node (lf 8657903697) (lf 8117360116132747804708) (lf 8657903697) (lf 8657903697))) (node (node (lf 52228882882575) (lf 878307491996762156) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622761) (lf 9298113870836938735660) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 1153029266142658628) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 9445732861622180626480) (lf 16980599003) (lf 16980599003))) (node (node (lf 1351843) (lf 1026906486611935260) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401697948) (lf 107764153155652) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 8781496933888400261134) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002305)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 1026913083681701928) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 140746884644915) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 8560280120191559106574) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 97317584773261) (lf 3342661) (lf 97317584773261) (lf 97317584773261)) (node (lf 12684992677) (lf 8264925054926368129048) (lf 12684992677) (lf 12684992677)) (node (lf 127556839325892) (lf 135801497845808) (lf 127556839325892) (lf 127556839325892)) (node (lf 876643) (lf 8781388857392947822624) (lf 876643) (lf 876643))) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 8412471989217083588638) (lf 1482805) (lf 1482805)) (node (lf 6376054867) (lf 1071941383105658906) (lf 6376054867) (lf 6376054867)) (node (lf 1728691) (lf 990882084149657636) (lf 1728691) (lf 1728691))) (node (node (lf 8191075032088930599054) (lf 963877535526600768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 9150539925943575281722) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 1153049057351958632) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609606975708) (lf 8781650081564498575420) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1613957) (lf 3440925) (lf 1613957) (lf 1613957)) (node (lf 15503532199) (lf 864790094165835828) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744829) (lf 846775146571595802) (lf 141300197744829) (lf 141300197744829)) (node (lf 1044961022799544484) (lf 8781370839695903424538) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14295441555) (lf 3211609) (lf 14295441555) (lf 14295441555)) (node (lf 11879702695) (lf 8265096191712208519192) (lf 11879702695) (lf 11879702695)) (node (lf 1925327) (lf 103362079621180) (lf 1925327) (lf 1925327)) (node (lf 8523735143) (lf 8781496943784004911136) (lf 8523735143) (lf 8523735143))) (node (node (lf 88521223397517) (lf 878307490654584856) (lf 88521223397517) (lf 88521223397517)) (node (lf 93696104730989123072213014) (lf 963880282695057448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120885273) (lf 990882087370981412) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 8117414165925346115632) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631633) (lf 1135023667417153620) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311901) (lf 1144037464077221984) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 720654011073822734) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 9445777908613570691140) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 145138219270148) (lf 3359023) (lf 145138219270148) (lf 145138219270148)) (node (lf 128104447402149) (lf 123158725263456) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595480224) (lf 882793492458659872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 7231970438291049119770) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 954862087519273092) (lf 3359079) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8781505959783715618958) (lf 900812294920142876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302181903) (lf 135805256138832) (lf 5302181903) (lf 5302181903)) (node (lf 909393) (lf 8191345248612301635616) (lf 909393) (lf 909393))) (node (node (lf 14832345229) (lf 109964250300446) (lf 14832345229) (lf 14832345229)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 103363488907324) (lf 6376087579) (lf 6376087579)) (node (lf 141303956185273) (lf 9445624775231123537968) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123708011454617) (lf 1144052856904466556) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 135799216635918) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051105) (lf 7305703364793423233038) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658067577) (lf 1153042459476590672) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9961593105863866925062) (lf 3522875) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15772115117) (lf 1117019161089736806) (lf 15772115117) (lf 15772115117)) (node (lf 7822338331541218279556) (lf 98417297195044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608659657) (lf 9445624763136495632410) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3825475609) (lf 3424627) (lf 3825475609) (lf 3825475609)) (node (lf 106114751766673) (lf 9297969746852769595420) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 78074721468430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380159482652917808) (lf 9445525689442251440164) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88521357615247) (lf 109964250431534) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 954873083842953262) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 1044943974597197894) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 882808886426894396) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 774706006990356510) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 108861047365702) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 8117450176030667472910) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751841))))) (node (node (node (node (node (lf 286725) (lf 1157564759124410560) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1008893187614048286) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 16577036368) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668572) (lf 8117459183229922230286) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96217938927759) (lf 3375425) (lf 96217938927759) (lf 96217938927759)) (node (lf 128655344124076) (lf 6346382606463792283672) (lf 128655344124076) (lf 128655344124076)) (node (lf 12027664488512300269574) (lf 846773494955343920) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 1153006175592775706) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12416458905) (lf 3449251) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544912) (lf 8265006121918684200988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7852499029) (lf 1152999579328708622) (lf 7852499029) (lf 7852499029)) (node (lf 2007267) (lf 9445579732637779984420) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282383) (lf 1008913530995081268) (lf 105014166282383) (lf 105014166282383)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 127552744915024) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067517) (lf 9445615774628938547260) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 837764098355052588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 806241099852414990) (lf 35738222010401) (lf 35738222010401)) (node (lf 57731139018789) (lf 9445777878926756741134) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 96767761850510) (lf 3342663) (lf 96767761850510) (lf 96767761850510)) (node (lf 103915728511117) (lf 8264952076524132401176) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 1044933531652653104) (lf 745551) (lf 745551)) (node (lf 1925347) (lf 792721500716531744) (lf 1925347) (lf 1925347))) (node (node (lf 981886983952629915) (lf 107214867136570) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 963880282023968798) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 891800696545394720) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 8191345250811324891172) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 1144021520621748288) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 9150593972437638709312) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 6936669404126758780942) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153060609204125884) (lf 891820483728162884) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1543626759) (lf 3211553) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 1008908580776837178) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171361) (lf 1112497969947000858) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 8560027925209495666714) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14295474329) (lf 3244381) (lf 14295474329) (lf 14295474329)) (node (lf 131403519221927) (lf 9150593950447406153752) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 135802840023108) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 8560172043696106668064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832345243) (lf 756690503801831452) (lf 14832345243) (lf 14832345243)) (node (lf 2023609) (lf 8265096200508301541416) (lf 2023609) (lf 2023609)) (node (lf 1549304248956272724) (lf 846773496364630064) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443416757) (lf 7305793455477668479024) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863954585) (lf 1135030264486920288) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 9150548947436481200212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 9445453619753585475598) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 1071965570347958342) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 221195) (lf 3244337) (lf 221195) (lf 221195)) (node (lf 128105521225897) (lf 1008922874427998292) (lf 128105521225897) (lf 128105521225897)) (node (lf 1614019) (lf 87966299349024) (lf 1614019) (lf 1614019)) (node (lf 7047274597) (lf 8560136011600552755226) (lf 7047274597) (lf 7047274597))) (node (node (lf 10268893319) (lf 3178861) (lf 10268893319) (lf 10268893319)) (node (lf 3288719401) (lf 6641602571436743295004) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 140754065293392) (lf 16040714439) (lf 16040714439)) (node (lf 7449747505) (lf 9445732852826087604256) (lf 7449747505) (lf 7449747505))) (node (node (lf 18144022454287) (lf 109964250382376) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 9297996777246626889772) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 1153024868096147516) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315186360) (lf 1153018270220681264) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8265006124671624773776) (lf 1116976280136253464) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472861) (lf 135800693030948) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332689952801) (lf 8781442890692871716878) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889394241) (lf 1153049056546455632) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548871) (lf 1157563659344150720) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 1144001176435408926) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 135804585345118) (lf 12953575611) (lf 12953575611)) (node (lf 140752589652128) (lf 9445624756539425865742) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 927828394321764486) (lf 3522881) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538393350181) (lf 6346436649659320827928) (lf 33538393350181) (lf 33538393350181)) (node (lf 127007083520135) (lf 891809487940640816) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425608) (lf 6493992592248802672672) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 1135017067730141212) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 846761401736724506) (lf 14295916741) (lf 14295916741)) (node (lf 2023651) (lf 8191237164420267802660) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076311) (lf 109964250529850) (lf 122606218076311) (lf 122606218076311)) (node (lf 105016045559963) (lf 9298023803242437673012) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 1044956069225103452) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 999902477678149692) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 1116987275252531244) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 98415820800014) (lf 70922862469153) (lf 70922862469153)) (node (lf 125909316706469) (lf 6936696432321592819738) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1237139) (lf 3260747) (lf 1237139) (lf 1237139)) (node (lf 26941189316623) (lf 9298023787849274884120) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175328519692063621130) (lf 1112519961656279088) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 876589) (lf 8781442900588476366880) (lf 876589) (lf 876589))) (node (node (lf 33537319477275) (lf 117660831580246) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685058213) (lf 8264916056523206393896) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553853078) (lf 1044923083876270112) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 8781650068370359042084) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293661) (lf 125357748936804) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 1026937276695609428) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 8781343811501069385742) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457101795695841518534718) (lf 1044942872669454404) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 11208351879) (lf 11208351879)) (node (lf 3288670245) (lf 109964048859200) (lf 3288670245) (lf 3288670245)) (node (lf 106115288670369) (lf 999897533902471194) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 7305703371390492999706) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295670941) (lf 3162463) (lf 14295670941) (lf 14295670941)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 108863664291910) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983726) (lf 8117459193125526880288) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805813389) (lf 954870333855924252) (lf 10805813389) (lf 10805813389)) (node (lf 1564839) (lf 8412724196293774934056) (lf 1564839) (lf 1564839)) (node (lf 1549304248956272664) (lf 990888684440748080) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2040055) (lf 8560172052492199690288) (lf 2040055) (lf 2040055))) (node (node (lf 88521223381137) (lf 1117018065000661092) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 9150612004428334268512) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 738668409583337486) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 9445723866517553774662) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 918820095555379332) (lf 3473717) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1044936279962468516) (lf 1144031962760986710) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1613893) (lf 990890335050367008) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 8560172040397571784730) (lf 7047274537) (lf 7047274537))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 8412490002516081475612) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714383) (lf 693632417336082446) (lf 16040714383) (lf 16040714383)) (node (lf 1056849) (lf 7231916400593078714404) (lf 1056849) (lf 1056849))) (node (node (lf 52229017165839) (lf 1116999921246863400) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639529) (lf 1026930677746794540) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 999906878811783236) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 9445723854422925869104) (lf 8523833403) (lf 8523833403))) (node (node (lf 2617548835) (lf 954848892573876252) (lf 2617548835) (lf 2617548835)) (node (lf 139100905906333) (lf 135801498337328) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321697) (lf 846754800640425998) (lf 6510321697) (lf 6510321697)) (node (lf 8657838145) (lf 8781695135152958406748) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 864783497096069160) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 130853897338990) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 1071934784022380558) (lf 15772459235) (lf 15772459235))) (node (node (lf 88520417992845) (lf 3227973) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879686309) (lf 7822194189957278826520) (lf 11879686309) (lf 11879686309)) (node (lf 8486466157489704943750) (lf 96762392371248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020815994978472) (lf 8117306070738196004896) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 85232590957989897410068490) (lf 3359103) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532083) (lf 9298167905236374257692) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 990876589812842522) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 891802891542118436) (lf 2056371) (lf 2056371))) (node (node (lf 122606218043535) (lf 1144021520219095098) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325083) (lf 9298023806540972556346) (lf 12819325083) (lf 12819325083)) (node (lf 139103053717661) (lf 1071978766501003358) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 8191345264005464424508) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3244315) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 109962840899630) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 1071955127135223822) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134705543946405) (lf 8117288053041151606810) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14161207443) (lf 3244369) (lf 14161207443) (lf 14161207443)) (node (lf 11142328850567662002214) (lf 1035937875659374616) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925325) (lf 1153057306105086000) (lf 1925325) (lf 1925325)) (node (lf 1024045) (lf 8117414157129253093408) (lf 1024045) (lf 1024045))) (node (node (lf 1279055281669775386) (lf 138551552508028) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9002857885867424759972) (lf 7822284270745919422504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167513) (lf 882795696313892900) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 7231970450385677025328) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516225564) (lf 139651400097918) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 1026943873765376096) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 6936696425724523053070) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887615) (lf 8781641078763290329156) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 891803995751956615) (lf 3375401) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7046897705) (lf 1144019868133081152) (lf 7046897705) (lf 7046897705)) (node (lf 7121298999747529801888) (lf 846764694902824992) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 8560081968405024210970) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 954862087519273106) (lf 3318163) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16040452239) (lf 6346436651858344083484) (lf 16040452239) (lf 16040452239)) (node (lf 5436465167) (lf 122057803939920) (lf 5436465167) (lf 5436465167)) (node (lf 9372022478413690945710) (lf 1044923081460154400) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506840682637) (lf 1116999920441557020) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023591) (lf 9150611973642008690728) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 1153018271026380848) (lf 6241869907) (lf 6241869907)) (node (lf 2039929) (lf 8117459201921619902512) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454621) (lf 1135033563021803622) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 9150621013826612281444) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338141) (lf 8781388847497343172622) (lf 6510338141) (lf 6510338141)) (node (lf 8658083937) (lf 999920069864292432) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1171471) (lf 3473719) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 1144037460319125600) (lf 12550791341) (lf 12550791341)) (node (lf 11953940565910645915652) (lf 806241101328810020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738601) (lf 8191246166121964421146) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 106114751783057) (lf 6862999529118679597084) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698586323) (lf 846754804666957838) (lf 14698586323) (lf 14698586323)) (node (lf 8657903665) (lf 8191147092427720228900) (lf 8657903665) (lf 8657903665))) (node (node (lf 52231030431759) (lf 109964250415148) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416622745) (lf 8412724198492798189612) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 108861047046214) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 8781695110963702595632) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235063971) (lf 1116978479159509020) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 107761535737924) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838161) (lf 9445579720543152078862) (lf 8657838161) (lf 8657838161)) (lf 141304358969569)))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1035920282936459304) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 140746884644983) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8781641049076476379150) (lf 1876069) (lf 1876069))) (node (node (lf 792721505079378060) (lf 3162439) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11611185293) (lf 7084360455804573614104) (lf 11611185293) (lf 11611185293)) (node (lf 127556839325892) (lf 990890336124108848) (lf 127556839325892) (lf 127556839325892)) (node (lf 1007723) (lf 9445471644047699640352) (lf 1007723) (lf 1007723))) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 6376054855) (lf 738678309214519328) (lf 6376054855) (lf 6376054855)) (node (lf 9224480056518695862450) (lf 999889283538616356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104918) (lf 1008913531800387648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 9298167921729048674362) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 1153052355886841966) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606975676) (lf 9445732868219250393148) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 1008905282241953844) (lf 11745419427) (lf 11745419427)) (node (lf 106115691323553) (lf 882803943590625306) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 6493992588950267789338) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14295474323) (lf 3227993) (lf 14295474323) (lf 14295474323)) (node (lf 12819243183) (lf 9150539907251877609496) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 135802303152188) (lf 1794243) (lf 1794243)) (node (lf 7449927727) (lf 9445579730438756728864) (lf 7449927727) (lf 7449927727))) (node (node (lf 103914654638235) (lf 109964250251288) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515699) (lf 1026930677478359080) (lf 1515699) (lf 1515699)) (node (lf 8120967253) (lf 999889286625738788) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 8191201142220318539824) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910173) (lf 1008923977362178134) (lf 106113677910173) (lf 106113677910173)) (node (lf 33538661785629) (lf 1035953272043389028) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 8117288046444081840142) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 9445804930211334963268) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188972293469028356) (lf 3440943) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 128104984289447) (lf 125357748519012) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933327044768) (lf 882803943993278496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076843046387410583718) (lf 7305757414586021543962) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 8264898035527627112476) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 130849266335795) (lf 7449862223) (lf 7449862223)) (node (lf 909361) (lf 8560280130087163756576) (lf 909361) (lf 909361))) (node (node (lf 14832607389) (lf 1008893184392585246) (lf 14832607389) (lf 14832607389)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 990895281510514748) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 990888681219424304) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454609) (lf 810731505474502680) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557138589) (lf 98416626597914) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338129) (lf 792711605111881742) (lf 6510338129) (lf 6510338129)) (node (lf 70926889590881) (lf 1044957166320730192) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9961593105864873598986) (lf 3178813) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15772115119) (lf 1135043455203901560) (lf 15772115119) (lf 15772115119)) (node (lf 8412634141899923931268) (lf 135800692539428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 990876586591518746) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 270361) (lf 3252619) (lf 270361) (lf 270361)) (node (lf 106114751733905) (lf 7084387479601361141788) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 990869992743075854) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 7231970443788607258660) (lf 1007715) (lf 1007715))) (node (node (lf 105014166282395) (lf 1116999921649516590) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711688377) (lf 963880283097710638) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 1071965572361470022) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 8117450201319434911804) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528088969251) (lf 783713206245113886) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592315) (lf 135802974732358) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 8560172033800502018062) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751809))))))
set_option maxRecDepth 524288 in
private def p37039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46263c58fc0a30f10a40db51858516008c04a5183a1ae0d6c3ae880ea3030e1c145517fa01a0a2a8bec023051545ee115917986560d6a7e8cfd11f8e137c7e14fd189aa134c7e8517782ba44e28bac5690d4613128b9c5ed0af545c62b58126a2df07ec14550e38c06438a8b6c7bd0b9d45ae38387130f4945a63da86d2a2cf202c2e7880d0eea459639a87a4a2c71804833c4c720cd44e601b9138a2c311b438f515f8d4a456a8aec55f2241456e14f8a9aa2b307d41415157828602c406951558bc603fc0dd515383ea08928a7c13d229e01ba440c90d110145461be8456a29f12d4092514d804644228a5c01b025145262679124a28f3b340978e74a28b39d48858fc0a2871894105514189fe160288fc1f5223d44fe2b5812aa27b13fc06a80f700b544ee16b86a50516008c048512d8f6a157c265815d0bfe166c89685c8a2730a7c03a51378f621b4a89ac8ef109544ce352828b21ce0a1a898c90d118944be35286d2a25b1434296512b8d4a0a2c01584c4a25304cc2f5857ea24f025c892c2d70125448e04b91010032023a890c6a50989447e14f8224a23b157c2e7511b8152024a88cc55f0f6a17fc2e7511785ae44563528a9aa227180426581570abe173c2cd859f0f76444639f879ea21f04d42bf510d88ce132401c863508fd442e05887a6a2131a941455107816244162b58124a2072dac0358a54a203132c04b90ff82ae01ba87ec7550ea2174a87dc7550ea2172287cc4b7059e07e414250f78332107c04a50f583ea00b2879c4b7096243c632786d0a1df026c876c2cd012143ae0c490cea1d30e44093483991de20e2873c1f5055543960fa828aa1c71ed42e750e18f221e5c38f50df896e12c486ec64f0d99436e0fa8228a1b323b446550d78886114c1ad50d586360c6401650d38bd617e476e50d18c9e126424a50cf85ae0252866c2d7012121a646b8868a19706242e550c989e2129c2be50c7a18e43242ef85eb1fd943268638fdd0bae3f8a863c5e10bee17b47eb50c5807a131c289847ca187060c0c3835aa18308cc7fa48ed91ae23b285fc4c900e942f601f84808ba30e0408445cd8ba212ec2e650bb897a130c2e550b981da14aa438c751083621c23e1c7510f8542de3b5874b0f9a1b043d650b580b62096412890b103142ce1a28341034942c6300859e916322c425750afa13622d2856c37901a542ae20a8458a08b1d3c82250a980ba207647f881c8ecf1d3c3b348e9921a23a280fc74f203d22264448322a14f0e1480f438b861e0e2a852c3450682066a851c887122f246448b50a18aba05cc088509f86a2117a84ec8272137243444a50458d1a411284cc0f1212f13d42965095914623fc414487b923221ea849c23d0cbd42460d08322a11f192c38f508d8e9e1a243b05017883e1b4247bc33d202e215a191c30d06451efe3a887710f7d216e47b885aa117222c482c907120942263b8879e834321b4481419d833a0d440d05087921a211a447c7410f41205640a888ea10b105422f50838c2a18e2471c8f711c542063a7873b06f21d8283fc6150cbd2226444886d922621b2438c77d0f85205e40b887106792166483885891bb246446e48f591ee23d283ec71706b541ee3b8871ea0f30b1c1ad5077862e1d443be871e866f0c5419b4389861e0e2283ac8dd1232215a839c7710f812a6e0fa8284952f2a6c29f8a96a0e32a6435a8ac4a0df07cc12447a78aca04923d1c7a70e0a1e8a836c75501d213d4295506b8e7a1e945a2c7130c752cee39f87a496730cf480b8886966f1d3c5a246418ea6090430d865c8c7b2cec59c8535166d118631e87070c811176230834108b941a61a0834f04dd419e0a985130b3541960c0906381620492830c15720bf00e4037505d8e8618e282dc38104e141660849057829e414a82ac0c720a700d403750518212062c1ad445186fa0714084444188a211041ad48eb91d6225e47f8896a09f132c01a815d00dd41361bf8766917b225448688bca01300e4804504b85720cf442f890710e912562348494a0931d3c822504780721324038504587061d9a561cac306a21f12821c37b070207a25a6c7050e2a14625a5c2a500e1218647b886096930e045a3c0e902112b0e3a8852b0e2a1efa139c23d0cc109b6136834304e52afe1c18764957b2af455f8ac30a662b1a5a2c3850ec92b065608b4d16a214cc5a44ac195822d2c29a8b46958314e429f8b44957b2aec560853515792aee29c853f1575410612286150cb940fe39b875ea07b0b0c368503b88c6188c0188474a0730dcc22d503791de232281ac4630c5200cc23a5033805e094c02e50318066118c23a820d205f226c42ac8d710a940b62b3871ea0570e3c0bf8122a0530acc03e50278ad61312812c0332047093c810c04500b9407e39a876280fb019403e501d8582024280dc91311f5227e485889ea0332144486881aa02f24644385015809601f2809c90b1049214e4858832818723fc42940b98172030c016501189d61b52807c753047a0d6a806c41b0efa0e6a805c4ef01294026264847ea00f100c0d58436a00b0df40ec8108a0071d443649001848a198a5acc6670cea2d627ffc2fb00d60aaa103c35f061a081c1d983209ffb03a42954ffb84ce097c1ad4ff980a6125a7fbc35f073e10c27fac6110c910846108821b0059) (ReplayFast.packedGroup 6 0x1bcc7e884a50f0616c40b28087150a136476a84290dda1acc7ef9125099612ac74085650296167c2d085d509fe03fc0dc8847121a225423885131f5912ae02284290956129c097908f0baa06dc423884b01fe24344778835103e2b2c088508f82ba132c26c8cd919ae133c8e485a30986158c2b08515211e1b42892c4d91b092a160b287830de60a4c2528fc31d9a10a43598d7709962a142b2814b0b3e16842ea84ff01fe06e4423890d112a144c7d3803108ed2a162658ecd08521e0c25584a7228e39d40ae919b0baa06dc423890d106a2144089811107560044002820d233116c646d86f31fa2133c2d891db09962a14093c56502961e9c093801b004201d413b8094950b3f442678a8523292b2e002805a950b136466b8fd1099e48622d8c7830ae2236c3798fc3208645142658ecd0852451c73a816902ba466c56587fb15aa03fc2d88a85159e03a4802504391b61bcc8ed8fd19fa2136426d8fe091b7133c8928189208648dc26888db0126136c16b91cea087133c46d91250312023c026804f012647648c682d70c06133c91384db19c2338c86b86ed1fca459c30190d703d21ee43d9835b2306410c1c287a50e0e1cf48008690a31b133c0c491192246474c913512591b6465c91b84d12472449409a923b209e4952892d197246e134426d91cf11b6463489284cf2329449626884db239e48e421482df08ba44943d18a54a24b1eec149923908520b7c22e84cf0abe44940b2819307364744265921aa31b465c91b88db231a133c26884db232a473a8c6c4d10f1649542af84db239e0a4c91c842905be117426787bb224a064c2e0839b231a486a8cbc4cf24a6465a8ead18f0d99436686c86b8a32f47648cb922709b649228e5d1d51a51465e8cb84cf24a5465e8cb88db209e472a43cc33d112221e246dc8db012e48d446d8097099e47648cb925323a5459640591651019495e01d91a2a32f133c8cb51d9899e13448cbd253244d236e8cb82df099e476491b84d109b648e48e78429052649543c5813508ba1e8c5b588db00d62c2292ac6f11fb9236e22e88db0326058c57591e9245646528ecc4cf23b2494e3da9194a4a3243441a51c7a38e212a927c29f222d49369268133026a38d2926ced3025e39fa925c37b08ad47668ec84db09a2465c924cfdb1db204d4214878b247d491e42591c700b545be353916ea48b0d6c02782cf012948fe25385ef247d490e2bf92418376421e84388c49193471c464523d8d2e1a5430a8662a3b3465c26784a7244e1ed43798ecd23123f04214813523b248f42e785d5247f15fc46280ff121a211c0dd523d899e021c89751d9899e130c16b86d2a32f465c04b91d9246b48dc268923aa3b3133c2af9197012e462c8e59226a3a7136c6c4475b8eb6203a8cbd197246e134491c91d3025a04bc8ec81932469476637891d8a3a748cc8cb923709a2136c8e784cf247210a416f845d0996157c8e952358de23a1a8e8c2930de2133c8e88e86a39f1bc47f45197899e48d4919922709a2136c6718ce10bfe132c2af84cf232e1e543c7815d239d48ee3788d8aa4731bc476d52358d4a48d291bc6f10de63f2291ac7b52232021c369523385be02a2913c6df0de63f1a6afc56b0326489a691cd231a1e04c46af5231885e1e1452a522f88d61312916c467007e11fa7bfcf7f0f0a3e1a915c317201948a646488ef1131489e09292258042023a68ccd8d02663462911c17d221548863bd87c285a70b4c1ad521f8f6e0b6c36951fd808a47f290ec755009a14ba901c4132406068a90dd1e914510e6e18b8419073545fe16b86a522fd48668069184a42b485409781351a2d485e01082d72015485669581331a11484e0c99062a4231e2c52a520f8e261a8c32f86d6a41b17d42bf520b862e0e6a8e8d1d110fd482616b92078d4a0a12902c5f51751480e1a28456a4031e1c3c58e208a5b1d5429651ff8e3e463c23684c4a3fb206c8fdc0ff00b547e6354871ea3ef0a7c82351f5853e47ce0fa8288a227446488948e1920e23828f8c6a5050d47be1958224a3db13d438f51eb8eba0d6a8f4c2ab05ae479e35290e491f723ec380487f8956129c43f5103a2062c228f2c7b5225d478e01a81430162036a8f0c61f0c861a428efc023045147761c3918585ae1a948c251db85be133c46dc2d72235210e46d8842a3b3442c74351d7a2723c7a8eac12f1a29474e352815d1296131243fc3c50226214c43f51d1870e44aa8c6c4cb0f0646328e7c59b0a1a47368d0871ea2570b5c89551cb89b613446c4517f812a1b4c011917ea393132c8c651c791de207a8e2c5ef0af9470e07f8060a38305a48dfc5e3237b03fc0da51bb8afa46e689888b4a36f064c88351a788ce131c8904063898e469a030c063000201828dac5050af946ce07b81e8a36340141be91af86a2115a8d3c467234e16628d6c5110a16463a8d5c5132353119c8d4445181ca11428d4c03d0905469e288850b232142663aa9098a34b2a7c1d58aaaa34707d411551a188da1a9c262519d8d5246728cfc1fb00594676353871ea337168c289849b0bc62c2a419c833121621128a2c10b029645128ccd1391e2d465e2ff84cb0abe46328cac2d7225d42c62af90b0a32722ec426c885109946468c784c4a12f1d5484b518f8d461a8438f518d82ba167a8c5c18921c5)) (q (ReplayFast.packedGroup 6 0x48fa45fc8bf11bd4a1e11882b6a50b04ec83152838e2a14b2940c50508ed49fe25d82c1012549f62828472a4f707cc01652798ab6044a48fc50f0e3d21f643e891ea4ef07b41055275895a15fa939c13b244549c600e82848c6f18bc31b871ea4df15ac486526d8e6e19ec30a863aa4d71ed440552698c8612228eec03b23b9498e429855b24c60442933c83112354996429855b022a498e0098872a4c31914190525f849601728d5c4c72355497624c908ea1e3139c878525b82ca4966021807aa4ab0b340495253820a041c1ad524989ce124a91fc62d0c96187291dc09b059a13bc04952398086016a91bc4bd050948d62748051219948ce27480510129488e05880d4a43f15842b1862f0e3d483e3288248a32b012c8c5c51f090d45b6159901491ff05cc47f9137801601ea896d10b1cc144663278494a1c7014444850d18096121a860c4e900a2023a850c4ad0d3604547c99051870e3fde27791849feb133c04d8093011e0b340288f9309b63e226afc4eb22592b0e072905095771c349074919852e48ca489c4ef243d24463519136921b13ac871490b89de462a483c4eb22d923fe03390a091fb1d3486048fb8ea22b0a3d7c54515751d663a68ff48c931d34324447388c611ca23bc46308ed11c6231847088eb118c23a47498e921d623d6c74b0f5d122e3a587ac89131194245411780ce045a08ac0670229044e033811286431194244411180ce044203fc06500fd0c361868320864b0c34192407980ca01e2040c065010101ee032807a890f119424348ef87fe3fda46bc13b2445233e2779194918313b46af489189ce4342442c4eb223121f6448887c90cb2244432483f912220fa380c9070e0120c648388309077221441d482f910a20ba43ac90d10e9005e486801690a3243442848bf922623ea056c913015922be489891090bb246442e488391ae220a456c8ef118122ae47f88be914723fc4514873921621ca408c90b102122a648588ce8e0323f438044af915e12ba43bc8ad095d21d645584ae90e722a4257433d90ee0cf2418c8750679204e439833c815b20c405640179026005a408c811002d405626e80652029429e3a790a6a16f103485b50938ea6424a85cc4fb217141ce3a89072a11b0e0c84650bd88ce42f283fc75320fd40fe3a7903ea09b1d3c8264abf8e9e2afa820c753208109ce3a98272892f11a424b449188d212427fcc4691ff11f1e3a887c68f831d443e044fd88d613f23b2c74f0ec91d863a787608ebf1d3c3af447d88ce11f23e2c7510f891d8e3a787628cbf1d4c32f50018ea64002331c7530cc5196e3a9865a840f1cc4103465d8ea61972330c7530cc1124e23484928c3b11b430e447b88ce11ea241c46709051206233848088ff119c23f4ffd8eaa3ff2294c7550a5114c63aa85308a571d54295452f8eaa14ba8e8c46723a10b6627782d8a013119c804523381360b040be8093097a2a6a917c09b244f0144274901c91ab23bc46a521b804e09ec0945219852e2a6a8eec35b020e0cac06951dba136206a8ecc2970451474e1318228a3a300fc26385110c6e120a8e7c4e7098921fe2b1887e8c33186401651c98a3e12bc24388ab121a22828cdc4b10976166a8ccc2c506b5465e2b18561231b18ac318871ea313119c250847ea3070a5c16081f505062a6c25e86a90736024a862c4672189432e276855f0c02432a8bfc4ef059a1b42876c4ef21d9459e01d8228a2af1ddc144514980ca206c413805b00f603dc0b281e2a18b12848625147887e0b2c1845145813a132c0ab829b00e544ee04e90ff899643fa830c4c7013a4182895c33d10ea241c42f82b6a0eb41d412c51258a6e016a847c4672189208e4428822a087131c830501b82821e9a806c7731fa31cf43cf4acb8d4a0b0c14248db894e23163c5857e912b03fc2f781ba909701148fd4127824e1bcc2678f8909b63e4c3788f9509b2494c7c7422f867a1c0480d8872824f236c3798127246e13643788fe2824f236c3798fd1099e049c117889509b2333c462817d1095231646d86f31fa208bc8a44895a29205f444a422f824e1bcc04b88c5045d2a16132835a845f049c46d86f3012e3612113c22f003a089a16cc04f05b20242462c4d91aed225666b84cf1097212c89d45b18e7a1e92252c45706e60f1e1be80d2824f236c3798127078e136476a84291fae129409a923e878f1bcc2528fd10526129c7e18ecd1f82177421481350afe232c46288d7121a220c42383c7063a16c46bb4835831a0d6a2d8cecd085206dc0dd816501ee16c401a91568957050c06944a5a31213643c58fd6824f049c46d86f3094a413c89244a5824e1bcc8278d76824f236c3798fd1099e049c0b28087094a136466b8cd91daa1bb47ef9233099620d426584d919b2335c2678e81109612ac3ca878f22de44ac43fc5610e3d1296093808711b61bcc7e884cf199e33446bb84cb094a20d62b2814b106a16842868515231e44dc8e648358aca1e543c791cd0d4a48ba252cd770996334466780871fa2133c42586a5050e45bc895921f226e0a2c03580690ac2067c013871f01ca145406a4127894a236c3798fd1099e20d426c91db0996049c66b84cf22fd212e8069194906b236c3798fd10526133c7e190430996049c2d8cecd0852133c8a38e7502d2477443f44a591b6) (q (ReplayFast.packedGroup 6 0x1bb49458f951f22072c0e487b50c9e459435186cc997304342678cb91aba4a5c08684e309ba13847c98f891f1e147479d90530de21bb47ca8f9121531ed486f4ff5806a036a65ec037054a01b265ccdef19724a340c48f931f1e0b5c26c809100a23e2265cc10d1fea43040938f3a909f24343da9288837b04342678d5d197632fc2658157037a4a347c992b30396025c6f784dd09c23e247c784690abe42c42cd84c50e7e1a8c8c7879f09ea20b63da85c8837b04342678d5d224637bc27184e11f26444c7c7410d9aba04340de8def02fa025c41686990d363e4c27782d70122008c145883da456233a416c82d1f1a35740de8def012e4a5c82f8f7d08c604340c48f8f02fa39842ae806710ee225c01a806d053e3c040198629250120b66ae81bd1bde1a7604b904e89ef1a6434d8f9309de0b5c262809122fa0c7e3bf839a837b04340b28d5d0d3a02740de81c31e764964413885121360c7c7be803109ee3c043148291049e20f227bc10d02ca357434e809d1e764964413806509ee213c18f8f7d08c621d40de829f105a44e259cc35b128f03ac077802c863f04340b28d5d0d3a027479d92591052207402181bd09920c7a34ec10d09ee05946ae92970d392306809807a8d3b417c7be9299053e3c0492c8629104e426c34e4839907220ac03d484f8ab6155473081811f1d13de08681651aba3e342658157008613dc7be803122723c04314904f013a070c03d8f3b104e4a4c1278851213620f61078477063a13fc95b44f79aba010c0ab84cb021a05948308f3b00f620a440e831fa2724ad4780410d9aba230418f84b1021a449c6f7410d863e12d4086912d1182357494b851d1e76418c73084f7053e3c040198629107a404c021807b02e63e3c48686f11f2920f6449928089ef44b494b831f096a418c730855b1aba230428e8f3b00ca12dc086846309ee21d4416c4b709ee426c355869d80624a0227bc0431036209c03e82ad153613dc780451d813a0a6c2a5801d00d90c7e4608d5d063e357401a851c8a970a6c565451d80860434018912d1aba4a5c0379139013a3c0479d862909ee206c84d928089ef093c018805c86c7193c248410d91823574086831f9bde0ac62779126821b35747be80390992230427b812d20be01d404e828d1e76010c35291391e0200bc127810d002a11947c484e7026e082c427901300fa0ab437686d10c9e3e4209bc61f0c4a402424c8f90821b3574096905f013a3cec264912d007201d4146804322723c04127802f1182119c3528b3900ca069c65d8cb9197a32fc0868e61204e3e3c09b9285016220f42b6856f2152048c02e869d0d3e09ec1cb881b1032207c4289013115a01f403d82b1055e05d4418835d128e187c416820f08fa0d8c1b2831f09fe1c0428e85d70a95251e2418517066e1c7c069861d0cae494a416c61f08f2083c18e91e2821b00bc352804300ca042c02e8819202601f403d82ad02e63e3c27586d3021a48ac96381ed221113de6ae8f7d0072132423388c1197632fc94b905f013a3cec35291391e02093c416894708ca09b47c484e70c9e1264262847f08fa18c431584f70d9a1dec38f482d9aba23048968f7d08ce132494b905f007201d4146809d1e76010c3528b3922723c04127802f00ca20b473090271f1e02c48549291103621448989141041e0c7406d84ff257d4a46780802f00b942a601792c2a04f13ac8134b398aa6155426284eb1f1d20b66ae929720be027479d84c9225a00e403a828d008644e4780824f005e23040d38cb9197a156c962883721520ab403e8827105a20a48c08869103a00440f782ef00b2044408a86f107fe0da421980df167142a60218f01005e156c41b86a500ca42a400892912303214489892baa1534b1c8c08114906f42a441b52c7805e204440c805ca58b156c0218065258721d494852c18e8618ea95fc5d70af94af627f8482a577082c8a0c61f0d62450424152b989862432955d06d09254a4640d805ca30307b48c0512d918235747c684cb02ae444c7c792911bde010c959809d1e764a4c9558f7d22723c04314824f225a00c4413882910a2426c40e820f08ee016418e84ff01ee4ade01a80dca55735747c688c1252237bc02191131f1e055c955912d80f605cc89652ab9aba055c265803900ea4acc04e8f3b11824a446f78043255620a440e92b5805e093c02e52b3a09e3572958d1db08e94abe06a8745043e4a6e1bb8336a52b147c40c889f090d4a462779122a22713ac88948c19aba3e4c94a8def012e1b7c79d929b1f261b7c79d86db1f2a115494a8def1aba025c8608f8925223e3494b905f1182079c0f08f7d0baa180c07b8f8f0a0a147c2be92ad8a9222ac46352ab853e3c02954c037254523062ad85551cc223047c75291a5223e4a94acf931aba1b7c79d809d2536357436f8f3b013a1b6c7ca8455252a019434d929720be079c7be85d50c06118c7c785550a0a21cc953c8c30af94a9604e929ea5470a7c036529b85364a6a950c29b00d9417e264905ea53f0a6c823529d829e01b294dc12d253300d40365297829e357294acf8d25231b7c9485293851a0a4403a80371e014a466ae81571e76027436d8f950c0a11540f3528f808640a2946c4df09c63e3c0c48deea5171bc43768f951f221ed4486864f2513130c366523f83ee) (ReplayFast.packedGroup 6 0x40229bacd5d0992491c2ad855d1f1a4dae7c784ed201902e66ae81431cc2043475a80b91f1e05a40ae8f8d0bba4d662ad80ff036a211c4249251103a04440029358a69f1ddc9055317805e4ca280cd019041502e66ae815d1f1a050c730855b021a3ad405c91811ef94a4e817820aa30300c4850c505238a48a423944af81320a6c2574a8f9046017241bd19909ef065c04744af858201c404884b700460a1209bd36b204902e60868eb501fe35742648467248e13b401a8cbb197e13dc04c806b1e7612bc02885bb106e3c0409b8291049e02e4804847d092a1d0c28786150e3d02e6017846709320184136881b151e214493b80b8906f119c0fa802d016602fc98b45bb8ad24d3a257cd5d0992119c92384ed02ba3e340a18e610ab6019c0868eb51f12049c23284af0d321a6c2628f9305ae0a140119292895f03fc2578877226a207444a82ed00c113de6ae815d1f1a043475a85ef01fe1324233924709da411c27b80512182024413a8279017213142dd89e489ef3574823828d0992119c0ae8f8d028639842ad8067248e00d40868eb51f121194022829f05363c0479d802f024e093c8fd8837103621d427b9181002242829b9c569098911de019862908ed4dc60fa92d8a6db012c26e807aa61f228c43b52479aba491c2648f7d1bde043475a803100864c3c9b6513d806244f4239536f9aba13247be8031096e43cc7c8903b113a208c02e82531e020a9454d536d9bde4db492c84dd1f12138c7c9804300f20ab4923936f21e63e429b7cdef021a3ad49b69259094e357492384c91efa132c7c6903b113240dc8e2536d821a3ad40b38e611aba050c0868eb502ca05bc831856b1f1d4a2e46188c710a6225c088800508e5491e6f78043021a3ad49238f7d00624db47c68505251647ea9b6cdef0086043475a92471efa00c46ae803502ba413c03a80a7054a47ec780936b903618a49b2d09b08e9491e6f7924726ca3e3a9b4c5e302de1384025851f0b6e23649b3c82f25f94d9608692ef1d694abe05891e3255e42fa983c21f066d4bbe07f9306a01b119c28991ab0abe05742cd85a1098a17fc8065247821a37bc9778d5d014e414c82781431f1a39840868eb502ce010c92352ef9aba00d4977934382864d0a977ce61021a3ad40b38d5d006a4d9c9778f890932423c23e80ff1f1a13fc2ad85ef036a421c2be52ef8086043475a816709ba4964414881d26ca46ac9778635005e3c029b3c043021a3ad40b38d5d26ce13949b48f8d248f17bc07f8833036a0014923536988ce00d428991ab0abe057426290bf0b42185c1529338a6cf010c0868eb502ce3e2426e92591052207486293659f1a4c34002884aa6c7139c8c85361a43600b2814c4e320514d7e265814b00dd4d761b28748a6b7167c2cd873f0ee61c7a9acc00b00b54d5e6ae825304aa3c0479d80991695106e3be841b0f814c3e9878828a6ab1064094534da69a01d29a9d1c703694c2e23381930ad6409c8c784f526154cfe01c84c9267d495604c9254a6a31564117534f8d5213129a6c29b014d4d2e2998486a693059c92c533f81324cfa983c043260d4d1e2649138a68b00e49a1c4c926830a6c03a533f853601c28e2c50523894cf628f85b6a67703c429748bd88e622f42a452a78ab64c742ee8853254d4ce639e863aa66f1bb47c8533589be21ca8ccc08f23320242169c2cf05a54cce0cb819906b5466620e919889f713ec296533189fe45f62ee917ca65f228434d8874a65b051c995c0b102514ca64258045252b136494a532781aa4bcc06d45258a4a13f297dc565028e4bea992c0b30a4613f2991c63523550836055801101b60c741065321842e00b298fc341033d4c760b4855d02214c6e026804f06b54c6601f84b50ade15b498bc6370905498626d9260906b064441a5315807643d2989c23320ea23f2419c55b02ce044441981b4a6230e5c1ad530f903a47ea986c55b02ce20e4088530b8ba6172c984c7b50c1d4c1e0b785e325fa4c160da9303a26a20aa980c81920264bf2911c14724454bfe02a835aa5fb13840b7807aa3b307d48ec52fb81624bd483152f98a364bde963871ea043094c81052f5807a144c06a80db01ca4bce1bb8108a5e303fc91c52ef821a212c75a52ed89d61a9436852eb8d4a409a88cc4e722314ba62ed857aa5cf025c82b52e5904a0172971c1fb0c394b2639d92c8a5c30af414252df89c205cc03f52dd81a61d1c06a52db89de4332877c4ef21dd4b6606980d525af1d1c19b52d586420ab432186d0a5a7228c46352d181624b2a967c2d705154b3643a88d0a59715bc1cc8128a56f138495b52c986f21d8a963c0b309f94b16190909520290376945805a81af037400d80d6a58715b438f52bf813648ec16682d9030e060c8618ffb089e0c2295ec17d250949fe0be927f25094aee95e8548a56f05cc03d52b389d61b421b6c04300b90cf61b6833ca533203c40687710f8d4a5e20d877d0f8d238e30a865c867b238c19e5293850e025408d831ea523023c026835aa51f13d4295528d89c64a3a945d1db08e54a062ad8114a2fb15542be51418aaa4afa896c473224f227c44946278c4e11d286fc2290c3e11d265cc0c708f9105e20b920a837b16dc46a88a4821b04346ae8cb9012e37bc2708f8f09ba3e242718f93013a3cec0de84cf0de2)))) (q (q (ReplayFast.packedGroup 6 0x46d68da84d51e62134c79684d71baa12dc25886ef1e661ed436982cd275146d68da8f2d276204b49c688b522623504265815b02863ca47828e470bd61e2c9dbc55b0afd4e368da8f2d27624f3c2788f2902a617e474d51b5a76e4f3c2f58555116a22cc8da909b22624ebc2bc847300064e328dad13123694ed62aa84d310e94ec69da8f29279e22d489893b11d364ef472393d38ab604c48e253bda76a3ca49d88e9b279e22cc80991b71baa4f4c9de53b1a79e22cc80985eb276205940c48dd500f64f4e00093aaa7a3012c19045a38bbe13c22cec59d096a168a9e7c5eb09e14f36261811f05154f2e81b8582a793230c2bf53c78f5616e29e2c78b0b014f0e9148580a783041c22781eaa77f11cc914857ca77b01ec97e8165220e3cb29ddc32901a54ee625b84b5072204a40138288a7634ec49dbcf29276b132c6a053b1a7624ece78884c91a814ec625a93b1250a391a9d8d3b1116a13c479053b18ab6019c23184b5226221d434d8f31121a3ccc3c293af8a0a15ea9d6c045090d4eae2f5850509e242bc23953a98de63be29d3c0b1274b0e4409453a38e0a1d8a55fc68d157d08fe01690d5047e0d6a3bac7730eea13129d0c38502114e7e206848aa73b0064011822ca7370b6c0c38092a733119c26384c4a72f132c0ab859aa72b1a9490c53938ee21fcc3ce5391881e482a9c7c05109d202425dfc76b091510ce1db83228807100c2194669977e2d0c5a08669167d2efe9c786770ce22efa9c7cbc30cd62f029c6c47108c61ac4439538b8ee21f0a65fc06502e6157465f807aa713157c27584c4a3a700fc0fa863523a53cee2328f3aa70f0b0435284ef21de48ec262802302fa460a808c7b52021460e18f9108923324648c15385852e07d426185650ac62a6c14482bf24154e0e15280748f8f10843e34b4b806e2d2a9c0c81d22794dfe42d886ea6ab4d54831537d8abe3ad29bdc5650b354de6261859aa6ef0134220536f8bfe20b29b5c03502ba01d29b1cf9309e14d5e28b891ea68b15ac99bc14320c54cbe01c863504c6120c1528227019e01d2409c81309e14c2e2b28128a1771ed430790ba905b13ac41648c191822062832c13b20c94c1e3a78690a57713b40c4808ea55706240f3527d807e18d42414843908605e293bc53b00b5450e2f98167201b135c7c684f09f2720bc45d4f91813a415a7c6c8b3202649627bec5f309e13cee99792609027208c45d40ad8f6a13ac2af85c8802f005c05688129e03228c45b4eb589da172a730d2c7231d37be2ad88749abb062491d4cbba5ba1c7a5a4c5ff0b3d21562349362821b15ac0d140b98172043475a8d5d1692132c7c681311cc202c401a84c91efa00c425984b119763e44780862908ea226c42a8f931bde12bc0288f3b005a0a4412792769f2735745a484c91efa00c47c88f010c5211d444e88231126404c65d80b9025a043475a84cb1f1a12d40988e6120c60594021807924b2017415684e3049e3e4c9b78f3a9f2302e4096810d1d6a35745a484cb1f1a12d40988e6120c605940588035096e12cc14f92a903ea2a6c01682ad010e01046f78079213a35745a484cb1f1a13247be8f89806249f265dc0b9025a043475a8d5d1692132c7c684b5026239848318165016200d42648f7d096e12cc2588f891f223c043148cbb1bde12bc09b8f3a9f230a7c95481f5153600b4043824301de015a7c7d09b08e52d266ae8f8f017204b482980991e7600d403a828d16924de27c7c0b9025a35740868035269a414a65fc82f116132ee01884dd24b2427423a4b49997604346ae80b9025a417c5a480a709d2403475a80ff00a200e465f8f8d026239848db86091f1e126423e92ab15653e3e0868d5d017204b482f8b49014e00e485f8cbb00a23ad465f8f8d0262398423380b1005a07b407f828d1f224d5c030881b10a244e4780802f228532fe65d8b491e76423c24c9336997704346ae80b9025a417c5a480a700723ad47c4804501fe4c1c7c681310bde398465d91b71f1e1364994851f005e121c78088a50c6a22b495d4089897602248314cbb821a3ad405c93071f1a04c473085ef1f1203fc0228d5d025a417c5a480a7007232ec65f8f9126ee4d5c957806109fe145c40c881f113e22b493085491f26147c277930b1f1d4c1e7c4810d1aba02e4096905f1692029c75a908f2356128431a8f01005e4ca49b552af80724aba967c745260d491e35292ce9693357405c812d26892b8e057835a81732b8c7be8d5d021a3ad405c84cb169246047c640b99aba491c05c803500de026479d8075051a2b8c9bccf7d006244e47808629049e4dd623a889b113a2154411820b2427003402e4b499aba132c7c684b50172491c2ad85551cc2484c7c74137806204da571cd5d248e02e482f80991e764dd4780824f15c613a40868eb501fe01443768f910932124c56e8b4915154dd69238ae31aba02e482f80991e761bb47c88499221940366ae84c9021a3ad42f785e31f1a40347c74ae3a6ea357492380b920be026479d84c922723c04127802f024e3e240228035021a3ad402e881b103244c444f848726f24ca47c784ed201a3e342f7857d09fe14d423e84830d0e1a2c57153799aba491c05c905f01324cdc79d53759aba00d405c90bf20be119c923855326ea398405890632436020c01653778942) (ReplayFast.packedGroup 6 0x47d410880a300820184410881902a621a480981e708460bbc64c8c27189f135c03e4abf862a495c55f4bb989ae010c85a807c957f12d410d831909860c5c144870b04420b0c16b834d067e12fc55f804121aa2ee415593e120b1287633c8a1c97730c5c0ac8bb8957f086c18b870b04420b0c16b82ad0abe159407b8abf069a0d240d286f327d92afe6138ca318764fbc489c05b104a4b7a06ec31506363fd2065c21b01ee15842b2855f098612fc25d874f070a4f5c59e8153020a1d947fe8c4f0b3a13fc28980cb017a0334016804127d6244c02b864f06c61b4455f868705860b549f4822b034a4fb49f893ef01b94fc63798c8aa7df00c40178c7aa7db33146178cd7189231f464c824f02e618a458e491389860b5c4898bc7062e0d6a9f5c4c30976194416886d0989f1d3c26184bb0ffe1fc446786d30d9a0b4416182d527d2193c0d28c4f27ba079a9f4c2d105aa0d6a9f3c15927cb1e642ce53e38c56192c97153d78f2a1ce49c3c1530b39467e14482c30555086e0a9821a91ff214c80984e111fd202691593911011460e22a880ea05f11d4817820ea1cf03b40164b3d863207ec43f422189122f1a10dc21b270e086c110844d0f3207ac0f2859d0106060c28a829905420a7416b84890ac2157c25d8bc7062e21fc2958bc5216609b42508bb30dd635dc6c28d3b0a3e094c59e50b3898612ec5e4c64b0da12f1632a8496976712846ca8d7d0a3e4f5c6c34489898612ec13ac7530ea21b5a110c2d70ac2159426184bb050a0a1c011831903f6024480581c9063e1e641fd859d0e8e21fc83b874f1011086e2b284890436088418f844d0f320fec5d98bc88443086c2af8565091242cc2618289004e00740fa8bc925b1086e110855f0aca12245e2821b04ea1e54873859c8437157c2b2848904422f14859801d0436442416882c304d12f16859831f08320a7414c81a506aa09a2110c4890aca157c25f8221178a460c20c827b128e06928c1cbc50442122413a87952306167213ac5650abe12fc9ef81a506b203bc0758bc704ea00b28c1c48904422f142c390e7a1ce1ce440750e78aca157c25a84bf03921134221845500de069407780eb21ce00b25e2c221091215942af84c309762f2418f8289050e0c640fd82d5034a0d64078887f0f2a16742888739178a3fe424d853c979315942af84bf089a1e641fd83f70b3a0c543a38419034a0d6407780eb233e21fa110c5650912130c00e822105120c7c226879917660fea110c01d0912159411082990586460a110c221089a4f740f54ab38c523502110d3e304422acc244855f0aca007455881a501e20d641a684c309760c7c88486c905563fe4971803f10fe1e542ce873917914f8e1108ab30912157c2b2801d1562069407884bb00d20a8401c81eb063e1fd43fc9109178a3fe45e4c691093a14f2110c4890abe159400e8ab1034a0d641a684c30976088455c887f0c2a1b441618277177200d41554bb9889a1e641fa8bb381a2167255cc7950e861672559c4890abe159400e8ab1034a03c41ac8355069a42cc26184bb0da60b0c55985870f322ae40348ae3055501e60218078957307ac3ff87ae9567130c25d86cd0abe1594859859d100a1ce45e4887e9563107420c91088a7b2ac429e8ab30a722ae229ec53d0a762ee2558cbb1156215145d953e180d2028a9efc353083a2f1a9eec03501452af632a8ff889132af42ce851509114d767d681731bf52416394935c91e72414479490f90f6243a5e1c6790cde2f0a9eac4d71bb94ece26184bb18871d4c3a886cc9733130c25a8075003a0a22585c053092912260f2848916162af42b28563089a4e44221845303c6130c25d88050da21d441688b9927aa0a2462193b30c3a21fc18d831527b700ec06953b383ca2c2c2298443100a1d446218221043e4ecc1ad93d9815e034a9d9c31b01a5310e402875103ca113422a844308a6078c25d82ab00d2310c24b802125b1310e6218c4f897e0d3402b90d498870d6c05792d89797427480a4b99961620143a885650ac611349c884550ac2157c26184bf179614c41a680f301da21fc0fd82890c3a00b41108b9897972c2c40287510b3a15942b1844d272211542b0855f098612fc25d8bcb217214ac1a680f310fe12540fd82890c3a00b423c822108c12f2e2b0855f098612fc85c852b069a03cc43f81fb247e0a240168b9980d20aaa585c4c309761fe43664489957a07942b28563089a4e4422985610abe1d4c5e38bc5091214a43278764891307942298abd0aca158c22693910ea62f1c5e293b3055a190c22a855f179621fc3b2864f18862c2c6678c2f19ae405426e804b0a3e20a4451848896172c2c2ef86f319452c2e5858b29021e2e62621cc4f1892310c28f93d78bbe2ec29d9c6810ec92f2e3a98bc7178a2f263258764978f44248b7831910fd2f163648804957b079426184bb0b0e1e543ff87f50d9a4ecc3d7cabd0f5e2f1429d853717912f165e3854117951ebe2a187af0a7a2f129eac4bf004e008c00e80f5047d2b8e01d80d701aa0c545714bc1a7aa19d433c8bc0a7ab2d0c3398b3ea77b147c6a853b38ea615842af852b069a21fc32a8528a70f158c2b284b5097e12ec16b938727660c7c8999109003a44029d9c1e5272246129d8c69b09aa21ca8dad3b3236a3c829c6c1650b95)) (q (ReplayFast.packedGroup 6 0x51ae394830ca8d30dcca33c741066d51963ff837f203d51860ac9460a093412411550a3922e122a201d0a30805518e30081e4a8c31e642cf43798e760de2a2fc41308b50de61bc8764a8bb0de439d8336a46f137491b545b87d61682a2cc2ad0611515e42c8258a8ab1fd42e7545388d211ac5b54933926600b2a28c7f1203d42ae1bf87f92155513e0be813d229e01bc01084b1011d513626193a6966f1ce459b544b8f72062c2e748d9905e2362a24c3e308b94cf62aa933c8caf0a8432b544782c250b29d2c56527491e6e3cd871ea88b05cc12b52e5a5ca4a32874c565029a43a2a21c32f044d510691585cca74f05149d3543f80a200b2a1ec32704ca0892a1dc14320a550e6156915e911b1384446543788d24572a16c037285950d638f918f08da4e22a19c161099600d41508074a86300dc1548070a85f10a444a542d855201d2a15c38104d150a63c7871ea84f1a9436b54258a36125a930c04b24c1508e1668099271d508607b81baa83f0e1c8fa51b9a37215faa0ec4c10059506e166938e895f0a6c2574047808e05ac03d48c19182016aa0cc16501ee0792a0bc0b1250a15b43d392dd0a320352a0ac165084606da8efc01923bd40860179020a827136c9f554118cb61984389916f23420d3c2b5920aa81f185432d540d8506009c094504b8802412aa05c155054e01b2a04c0b502f60492a03c2a1280b05540365403865e0892a00c29d15354ffe0289118a7fb05148db53fb82a211341fd41c183aa070486053f982de095a9fbc4ef00a2195424a52d587220a1a868c4dd21a149c62fc80ff16c548de0259013113e4b5403e44af81320b0425780710032007491b8090895f0b0425884b724e212ba9b3d19500964d9c45353f5808a147c0de8486a7e7156c0988110918b04d42ee855511894fc60188472917f17dc27846118c22188c34f88bf0eb1434644f90130096434403d851b27194fbe2a08868a7db07d41c88288a7d7011419053e188e648a42bd53df81fe278a0f4c08f03d2013402790d6a77b03c4295537b8262460297fc097253706248605257918e48b644b8470a39f43042df8a5ca33f1264916518580a64bfa8c1c4c908f941660a5937a9867132c89c4c2b8072120a5bcc027003a03625b8cb790a862dc25e3c1f504592f0e8d182aa976700c49784ba5917213c25d1c6a5174311a48e74b818086135c92c882510d12dfe02884e909250d8e273836296fb0df422d4b6b81d214b25b3c351068204224f8c9f713de14d44f84b638086135c5b0c81300b52d7645b84f096b727dc29f89f2968713445a0c5f909e12bae01d80d915d3009c1154a3d874228f2573c4dd21a129662ea891389ae13c2446c17324b1218601b829f00e120260af80d68eb7170421087c48e1f1c3c6e586231ba91c3e31486251bfd195e265816100e9162e37986ef1e89161e29587ae877f18dc1dcc03f09050eb61dc83bf075a2e1a110c22109122b9c1cf8aea891308841d183a916b910de5e18b430cda2d0212bc04311820172110cae916b60ed45b1421ba77a352a108c7950eb5039e0738b6b16c20e7c5b340e781ce2d8c1d58b5c81cf0e941db8b5a8197130c10888090f2a2184065923f233d032e40487950b0e1c3c10880cb0436130c25d80e703b2114c3fa93b30d9a1b4c43f865527d212740748a5914c214d452d40e7843620243cc87950442223421b858b0b0e1c3c10880cb0ac2158c2b2855f0976069c3e486bb03ce028c16b918509122f1c04a920b10fe195c30a865501ce0ff482d8531093a2df412b8bb2844315942af831f27be088416b8b2a90c320243cc8795111a10dc2b1856509860aac43093b3167922362b284c309760b0c85a822090c34164142443790121e543cc858b043612d489c929b096a20242c591390a3a1e543cc85870e1e0844065821b0ac2157c0d38105020e00d48278ffd2202036c0ec81c3004e10dc9d993e8886f158c2b2855f0f921aec2449109178e21fc9058657216618541fe84a304d22df4489825796fe2b04118825704aa10dc15b886111192dfe5d28ba30cee2cd2489cac112262dfc12782e51e423cb42ef8ba096ff379472b81731ee12df65be8b810a6a2dfa595c0e503492ca601892b110d1202610d84b510122ca40ec90569653032c407480981962024593c44d101d202610d80cb230615942b18809101e110c108913305a24ecc929491396522cac29c8b268e1f144c48993e70422086c25a858b0f2a495c61591390072120c31d870f0c2a30cc5e3c565098612ec5e393d7a4561b5a071c4bf01ce038c0164c3385aa0b449294c2b84221e5492b93e70ac2158c2b284c3096a12ec615848318664ecc31b525789864f8c8cfd3b310fd30ae3ca85630aca130c25d801d007e30ac3a99059178e42d691586d2a0b30b0c16a82ab24160a22619c63b03f61854615c6cd0da248ac8cf49138196086c2ce81d1101d084618d83150422054c289803d01b5084638583170422187c11082d705860ab410d80f70aca157c6158cc5185e335c62480310086244a615cc2b09ae010c03e8829103a21a49f84c2b985630cc0188ff589a6177c23a8abfa15e13c2434c03100b5208615080b884232afc125855f069a15941a4870b062e088416b81a50632130c144828d05860ab41a5833f0636086c07b84bf04d2) (q (ReplayFast.packedGroup 6 0x4a9aa76c1bb210e160aa75c7b5119d516e8f18143099615949b5945b1f3d53a646294e7973202e28bbc4cb22ed4a9e098857c8157035c06984ff01564a9a3d3c0210996052c3d3808300dd02d607280b50f4d539616d81992015483e0fc920ea0df20d4043906ea9c30aa466f4a8584ba2a128f7c29f006e07d4a7082d304ca47ba8a5c1690aba16da5ccc2a1072205249dc8b99229601d2a71c0b102860352a61c067298551d62b59474a9c307d414f923322b60a0c0c98199096e1aa489c815b2415536e0288469053e00dc0fa94db0059537e9ad84c4a9bb2ac40cf54dba4660a0c08ec419023a067aa6cc1432729535e09a85dd118a421c8c3549f8996527aa6ac79510fd534e43f87950b394cb62b2932ca64310b40db525f9da6212c7e0422384464c828efc315063208b253dc04124be477a53cca790cda29ea27bc04d09ed53463a887550312174aa67c32f02a2533622483faa333013c8cc41838136014486081832331532e3a9875500a2125a0c3c09b0592061c04654c98bb217c477354c789b64eb2a4ed49d1f29531626994c38aba21caa60c55b0aaa3a02089c55d02d2044aa5fc31b062e04a2a5ec5e70bfa3fb2a5dc4bb257952e60b287a90b7152de3229412a96b0e6473554b38aca4e9aa58c0b1028a00ec19780daa95f15bc96154ad8512105c14254ab8326442aa54c4d327552f1e01d832f178d05fe0bf927b23b9529e2768189012552963a28336a523430c94854a38eaa03c41ad53078ea64c1aa0bc15124a607829fcc37328bd42be23a90af1f354a4e0199292a61b04eca0b4cbf89c232fa932c131261920ce0988832a4c7019c93247c580ce498a3dfc7bf0f894fd626c93f4a6cf13749b3448989c24fe21d6c3ad091152862688f7ca55f4abc61552a782624a9a427c4eb109d51be01891fa83430d940d0544b8c06512aa27c7dd28dd465626e919481971814065491981362462997c4c9265d189e01786268dab104c36a540b812e513a9f6c09d28154f4626e93d0a7cf0a749f64bc589ce2f1255ec4e715794f8e35393e2a73718149f351d3852e474a937c4ef27354956277925491fb0604937466b8cd623f287bc4ed21ed4dae265936aa88f132ca23546987c251a28c1c039230530ae2648c2aa5c71a9c971523f81d2425a85cc6a1247d42363aa90b8986b1cdc8464001800230d2198c71f066208b2541ca8114ae1f84541549f8aca2e82a4ed0af08e9525e0bf90e8a92b104416e548f8bf2244aa44c5550b6d05ee058902b089204ec9d383910532130c9ca828907e20a1c0bd8023003a0ca411f4ccb8076332aa40c7450c7151ee16192d4a807135c9d55017a02e1b329ddd253277542f62af8ceb8c02166a66fc03b2805332e197927b24a64f6a000c0011829314631a90bc80030004a3d8caa8003337ca408ceb0002314485f80311995314626b8c5099d7010c67550bf807242fa675c4d7290201941898311006a314403a90bf00da132c665809d19d6118c638881111663df2628c313025a053c0ae814318e233ac9868c50a90351eca408caaa217051c885548185363052a3dc6f319bd429e3fe90a690d30114434547989a24faa815c13f205551de14c838d057e0a0a980c3850ec545e626b93cea2c313942624d67824a12ec047458b9ace162ca3c5149a24a121a864c04322913e9605d802c9f37134c2ec84f09f2b134ca3b4f8ba4f645e22c5c58b1acd3e1e02192fc9d7f15542bf4e6b88d645822c5c58b1f2937de021930123f52a3e12a8a8f20751be63ba879e8b1717e475f8f9b0df23e1c7c584f1116a22cc84d901327e213fc7cf8e6b2692162c6fb4f9f89964dac0ae8035016215948f180d50b421d041bb829f066d3e2e75f8f9b0996133c26984d109aa3e7c7c594371f49162e2c5904e9d7f17cc75f812d026239ac86484d709a65202864c6f91f0e3d1601893aa9d7f1be47c385051d7d3c1e04c90ec9d7f4fc444c8897206e22dc86446f99ace1be4a4b8e6b1e0e3afc09e947a9e0f1be405c9489292a359ca478f45013237dc02186f9292e39ac07f84c90072016c0178f0702864e0aa4dc6f3017152660a191b68df3525405c8d6709ae134426a8df71f163e9404c80511e8a224437c54979ace525ca3cd4791d7d525ea4b88b32026525405c8d67269237dc2c5c0990b15525ea4a80b91ace13c42c5809d0bf23afaa4acd67208e02e414d858a8ebf1ce43af5439a8724052a49d23710314646233850b0b0a4642a48c6a90735523e3798f94a07b1a9481e548d88ca155426c8872a91717043e15189807a4622832c56b20c9522640e9487916e2d02a42c0452315520e44f918a974b15f42699037174952066fb91b71f3d51fe04d929aa8fb135c7c6cf8d1ef951e60a79478a0b3224c44e9013104601f4173805c863f132c82c411f823e0c7a949d29308e951ee75f94798172162c36e851d1f4951de2f384f0a8eb02c4095546b89ae3df27d1c4e100f51be637c8fa2951f2a3c44e533589ea14a255dc555266921f655d920a8dab07145be440988121dbc1c4887d09151b3e36a84bd0d9d0686a3581a112094e560588122a4f711a402a927aa31713648c547c58f8a21c420a83f6a42b0b0c9ca478d8eda1e32691d2151a4519de392867728e70dbc3a4547181e20692a37c7230cf21d22a36c23104b1) (ReplayFast.packedGroup 6 0x4f6e429855b0262019c018846327b602e4093829308521e2c43983c50d32507a9edc15b2a0650b412584b700ba47d4005838702294f5e0ad832f29c24dee01393daa5271a6c26d8872a4271a6c26d8874a19b00c481a86290522093c44e92931046484a828c1310ab646027c5c16520a12ba6197815b006e035c06d80f7004e018412594e0832f02b46a681972a6d202605c85478496540a0cbc0ad1a5200c40548197101202a416c84ef015a35346948031180e300c81a84731a7613fc86684f70a8e207c89a80ff1f12360c01d937b29de43047c5835b02ca3454574953501714dee01d846f0936049c4f18ae9021143366c284d926f5151e05680a91a5203fc2a34809815a34a401880a9032e02b405488091032227c866937ba46a35da866ca6127d52d0614e93d72211298627786430d4a0b5c3684809815a20247c48d82901302b4018847309fe11d430f90351a7629842778c07180602a4237880900820114048808f1aee0b6caaa80f1033e2bae01d8f8a90130b642778c071806016c02e80f704962024575832b29fa0b5c899911b01221064026819e94c302a40568d29006229840cbc89d104647ec277819694c313bc05484f7015a34a4018846f08e603fc2a38819113e48d469480ff1aee126c9d689e30a6a04241c28a608a8f00c4277805b032f010486640ad815a1bcc0cb8547094e12a426a84d31d5e3dcc5a08efb206a18a444d88ed29323964a41937b1ed9520e265936b02ba0a3435c86ef0f062d247bd4b4189aa3abc2698f73094e45dc7b6949926f639622a3c6f3032e151ca958b41116a426c81a86dd1df5151e37981970a8e54aa83ac6dd1ee5357e36e8f6c8a8f54b45a041978de6065c2a38eab09a6493c7479035112e22dc2d145478de6065c2a38051006213bc237924f1abe134caaa851b01fe17e445e84ff0a0a00d44348f689abf00c423795550a36357c2f3949d1f2a18a445a88b3213622a49f8914b09fe38fca2d95569abf521c77b486982ba2d1a2a3c5471d4a3aac022924f1d1e40d4a4188928a8f547c35d924f16821bac45a909b206a3bc401888b5213611d445b881d1166227c02293eb10d2017407ec66b046603f483a419789de1bcc237924f032e01446af8e8f206a2264456903705ae48cc0c98e2d2aaa146c2df85c72ab23aa428285eb0ab6151c2bd86ef0eae1e0c4028eb09abf014401884ef08de555428d8d5f0bf21bbc07f88bd0a0a53ac7b7555d81fe22f2aabd03527e2141477a4d5f88d213bcaab4c95855a1b3a0cbc4ef032e3a9474784d1206a224c44b889f116e4eb49f5851b0c86134427886ef0baa3ac43da955c832f1bbcab09035112e22dc0cb85f909e2129c268955f1ead065e5a084d1192a3d7444281971abd5586aa98ef0a86b1e3c3ca9434aabf46040968131236e393aaaed28910594f2e9e58898a90f40d444b9486aab705a42ae85b8aab311a4aabc4cb22b9555624984970c9e128aaa9c5f900621344aa8c8131095550e32c8496a9b7134445a88b3116e426c44f881d2a864fc28f7c051006e11a486a94cb03ea436c0168265015e0b4c8f794daaa9f02c40cf554da1363e22aa5c15d0b3552e627782d7119e52e404a4b47a11a036c06a8377168d552625b915aaa8f050c0588045227954c60fb861caa5b00c445a909b08ea187c8f0c8b7103a03fc8f08060aa5303fca94551d806e5472a86c0672a592d262af8b48a89b193c24b4be988ea187c23984ff17d14cae30f90daa3c3092c86dc037053e436a358c4710d6215ea5f6c4cb02ba16825f4c0370552056c197861181b6009c11644f382864caa056d44d01521bcc69084f31a6a53d40188629293a354481a8897116e224c44f80ad246a352a056c4d1275a5284278851b0dde353c2ea80ad1aad13ce37984f309de53d2279c6f329ea1bcc6908bed17d202a435d82d905ae07d488b938f0122446c884829d1a9601048f084f31f2a54c46a844f389a200c445a88b3116e426c44f881d27e211d49f593ad00ba1cbc11984f30c21478626886eb1aa61bbc6ab8b410062118c45a88b32136227ca86847527d609943ae91e0aa8b00c44255543a75a14dc43454c580ce5312193c1f5053a0c9c1165541a1364fc2574c15f065e11cc23a84ff0c3e202406d838115d154fe1509516a89b1bcc5f753e7a89a4f9aa13c4ef0ea21d4c16b9426aa7b1b7c76c553b8dda1b7c7f255398dda361aa9bc6df1b1154d6214812f230e15040d9553380ce1574966914aaa63064c41e552f800a214c9f9552d8ab64ec2a95c6dd1d5d54a628288bcaa4f1ed42ff880caa4b0ddc88f5523876e0682a90c315063208aaa8fc4d109a63d62a8ec2a92a2d546e18d831501b154662f98f68aa2f056c0365515a4a24fcaa89c31506321c2c38d8639045554461a7819eaa1f40d444b88b7168554365f588351a1a530c9998d50aa17051409455098a3e452aa81c1f52a05541e37994f0aa0b00b405782d2823b024425c84bd09da00b4145808d01d60472a81c29d19bd540614e9116a9ff1bac75654fd906a442aa7dc6eb0dba3ddaa7cc6eb0dde3de2a7bc0f1033d53d636e8d54a9e713fc23854f18dd6354a5e3c29d178d20261978808a30f04bc8c354ef83320b6c9194f8b828e442c05880db031a06447c554cb89d2532a912c4ed0326489409552a78ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x235c04482b1222e485c00d91ef1ca1485e88b88d72a6e353288bc2b111ae022488b80970036493c72190351126227c16b94a7271e3a04a428e748037006ca0551178562235c044846f1a2a05f488b84cd1b063e24449889f05ae48cc8058d77004a01048c592eb1b09445e0be921710a50ac688b80350112445c04b806711ae440494590c1290e0ac4a9e855b2aae501c05c81330f161b7c7918505278640d29e2c1332789557e282955ea517022488b9101012e235c0b295612a7a156ca0380b902661e2c282928b0b015586a4380890312445c880809711ae55842ad8505280e02e4099878b2abd55867eb8f1d206a224c44f82d725b64e3c020918b1f81521e0449487222d557e9e18f88a90f025ca4354c391263e22a02c4df2985445e46b8d4d2a6e235c6a6911726e7433469d5117a80a042c7fb9373222d55660598518920f18042af8906a80b235c0858089031236142ae940502ca13bc96d81f5222e0b5c028829d221235dc1cd93f5122217846c554058216021c0fa9404aaaf118c7798f651eaa40d49498892aa7b3f6c36f8f5eaa6b053c069552b89da062404a54058d4a44241429373853a20f287ad18f26e5235e04488d7006a1bcc87a8031012e502c880952b1abe41d436e9407280954ae37990f5012e13b40c492bb09ee013c82b814f096a534437786dd1ef632b430190d703cd43d604b90f5012e118ca0590eb2a56134c2ef95350aaa3e242828893113240dc2bd878b0d5a530ca038e4aaa6b4404a05809705b249bc2778ca11ca6327c2ae9291029e494c98e816527ea48d47ab552ba202502c04b8f691caa3e2428285eb0ab6226481b857b0f16501c79f54e789fe4fc2a43c14f255150162aa85d909a6118c72c8f4300ce1e2c099857f1186231c43988970d5611d26b3c51b02ca522200dc0190036025c0be813d1acd4f6e86b81eaa63b023c01080d306e6078292fc32b01ad47a6780918aa3030aa4a0251558eaa1d442e650f580324b6a875c09705ae529a46bc0890de6235c26a84d109a635546a590eb1aa1235e379808908c643d46a885df11ae353c2828f890aaa1b7444988991aaa40dc2bd86ad0f16530c6a38d0d02fa0e447fb48d78de653d4379808921ea35442ef84f109de43d46a8803108c622d4459909b113e40d481d84751a6a354c30f88d71a1a530c34c911705ae2f1c8f4922b0dae190c32794791a9543d601890f52756353a87ad4f521ea1bbc6ab50f5831222125a0c2d703ea2d0488b50eb8312406e16b92329f3f1e2c099857e950b13b4875489b8fea41ca429c17d203506ee54291a2832f0fec13b83f4815b1e6440740ab88221162044c0ad032e06ec75380ab1de640d4314889b113223b481b80891ebe214c14a88c5026a1e2c7b086b9095a1a6c2bf8f650bea233c3da8f6690a702e4828827997323942044cef3193a326426582791ec2214c728856502962e648278f9f01620224286851525964732429d035113a208c449885300624dac410812f263a2fa600591fa84f313b42af84cb1de640d444e88230c5200c413c829502ba212c7aa8469098a448434c8f650a8e1b6c3c18b491ecd09e6a1980b8815706ec75390f51ec245dc7af8555015639445cc9487017102ae2318067026202ac05c88c51186214c0898387249e47d47b28699157502ae0b485dd006e00c40ad8be9065e02ac44e80f7104609e287ac1bb1d4e45dc7af949920a23942475c4230789151e23a88eb0d7106ee0dd854727b521a644f94848a8f493ca9e41bb837600c486685471e3e03fc9948f1710d23c742aa9181026204d4a73486989d2014478f85e308de21a4aaa86df1e45151e01a803108de151c05c84292a5645dc87a881b103e44c484d9135118a11cc27f932922aa3f04096805109d21b7c5a395551fb543d6a958547017210a401a803124be03fc99491fb24823f0402090f51cfd497e21480ff24bd54b627780512aa921a601a851b10d213fc45e552b8a8e02e421480ff22ee3f5c28285ef026a547e3c594ec8a8f03fc0188be9113a208c2a354e7a9ce390a92fc12f24bd53f60b2910aa90f04d48c050f5816211a487a52418bba231409a92408a8f151c030525f82d2016c0d9800b108e494498e42798262016c0da800b2a2a211a0ddc1bb27b606eca4c8e3509da00c423791771da63e24282855b1132227481b882304f202e492693c484f300d40ad832f055209e4020804515d23b3492f824b00c203dc0698027016608b4a41c7430a314f6e8668e9484f3017402d824b01ee4f5a0ddc4ed006211bc0dd949901fe09e473f8f890a0a17bc44e88bd1046146c42591fb1cea0104aaa91ef8dbe3a1213cd499219a45dc72141bba19a06ec13c90511e3909e607f90cd09da00c4265855f26d647bc44c889d226a208c4258f1708d2131413c82a1246602e40b28429025e06ca8f7c15d0abe132c866803108e613fc2cd85ff0de23c920ddc4ed08de45dc0dd805123de226444e9135104603fc030824b24be02e4214812f112a1b7c9278fdaa4bf0aa41978ae929c2089c3a181f70a3218e429184930cfa125a8f7c03108ea187c81d8f8923de3f620ddc0310376226c449889d1106208c9ed925e837700c42398be90172049c214812f1f12497c7e08819103e03fc022889f226a4d2c0dd532ba65611d2a0fc3930e3d) (ReplayFast.packedGroup 6 0x4b563a2871ea3fb0594ada472f9fba17747f146a78c6a58b22acc05109d2532c22085590eba191e94c880d05921084919414d81720b0414c814c8c830b040fa9219052e5774181432d865a18cc1134559906a0d6c1648094845f12bc11745578db23b5a117c22f0dba34a226dc61f29e509ce139940f0c8208a2117c4af0dba08ba212c03b0546098c1979384845f1a9c2328c07180635ac160940d1a7600bc36c8d87045e0a6496a8d1500ce10946c1855b242647f2212c03d02be423c28991ab098e18ac318868b10fe0c0c2d083e10f260c8605980da845f1a9c6b5940d1a761b646c3802f0d363014600804509b602e414a92f91b0604d43c585ef1096206c40c881f226223a444f91350afe160c35c94c7064222542ab85590e5e18842908647084e109411752f98d4e35aca068d3b005e119c6018c070a2646ac263862b0c6221fc42593291032361444f84ed0b764be4a63540d807a0b046018c07090a48648e984b70d52462431b850f2c614e1606d802719bd4c4613186352885498e84791ab0c6a1282353c4af2aa61a9c237940d296e540c1318d868d4f554c237940d007602e401884db180e300c9c2869b296e0b040fa8297050648646c18d87070e130435486a7026a098c11482250c3e18cc19584750e3e224c0599263005a3454027804d26214e1601d8031180e300ca5b82c103ea0a5c90c93851b0e1aa435382630452187c31984750e3e224c28680b32c3d545e01a9516ac63128423e562f83260252b16c03f098e11fa41bc4ed106d3ad62b581931d6902b622580acac57025417a808eaaa317e4aa8562589b6147ca4287ab114a23542da561f89fa227c28d94c6a81b5034b1255458162542a906c55b02624832a06d61f281a40d444e88232a8958a60228f3b89b63ceab13c4650aaa4c3e9879484a96f40ec89394b6ac4b12bc69d562386de0962b10c78b0b0550362578d28829b15940a6940cac3f12bc6b55267884e499ab0ec4af1afd586e2578d30ac33050c82f56178a22120a4b9c973040a25e2b0ac7150f3d2ef6074852e91f72ef447d8bb0aa2f0a9ca8b56138dba584636c8d8689ef13b427b4be197c22f7c1ad560f8be61764696560d89aa134c6cb560b9ac604bc697560988aa18140f5479b81ca067a3c9c7930f3552f62f994bcac0f17d47eb560585320a1283ec70d20f9580e0a8832f07e1580628680b301a91846197803b0c2105fe0a9817eabff043409455fd87d20362afdc643207957e627188c0abef098412d835aa26f059c89b93f28c2311d4239861f09fe1842afac6a5271157ce2ad8580abe3134427855ef847e090c1ad540d87225032ab4c0431126227444b9013104622dcab455ed916622fa8abd157295957ae3268496abd3009c00e8b79039e036a675c55f02a633aaaf3c151089207aaaf2c1691b55578e0ed80d6abc307e414555df84c64762aeec2830d524e42aedc4e111815766058813b01a532ee0fd80e51975575e41191fa8dcb1b942c555d590ba0adaab4d23909ae244c03d80f70baa55a2388c7110a314f1e271855d02e64f1a64ac6431929574e2998ae6aba30d6c16383090597105436942c7858e0b2aae7c14520c557363a9874f0d2956c680a82ad2b61572e18a8319044956aead58f3085970b2c1ad53a5829a4e92ae4d0150d7e4f42ae3c29925a9548680f87630e7216828bdc03b2a42008c026917aab8b11041845117862a445aae1c81d28dd57061619108ab7f208c91c55bd8f6a44baaddd259035306a4489512f858644ba774c6eb0dba3ba2adccacb0046402aadbc3cd01a54b569d384c325a956d61609232ab5f56bc56555b38546089c181844b259156c62258302ab5f0b3488488cf05321df41cd55ad8c7e1a3aad5c6dd1e41560e09d95828603092c18055a98c52151a185c09b0615569e34c82c124310c2e1858918ab4b026c16094a6ab47193c1b18b0b0d9a405c29587150f8556862708872ab3f0b0c14c8302ab3b0a64565559b8e2a1e72accc62d2b2f19349715595a30a149c24b559384b60af4180559194ea075c52a558fa42a3892ac6c6eb0171230602188c0ab171d4436755898aaa15ea0bdd3a7097e05ea9bdc32f26f5561e013801d01b556161319502ab0702c48ee537ba6f6337aac0c297051155fe30f91d8aafb190cabdc4eb207905fe2b2940902a600ec2b29285016205fa185c449061555e63298690aaef1d3c3a8880ca8870a8ca215147aaee07aa83cd14720f155de07281e6a99f0a8ca6755758dba387aab9c6dd1c494466273864f22322c2cab68ffaaae320a44519194aadf07d414b916686170a8c185556baad61cf434b430785320c1a7c7c4ff1f1d4466273864f22321a5458580550eba0d6cab6c2cb0f6e1b3aab5c6970d2a185431f556982ca0792ab3c4e70c9e40f2aa7c4552a9d55967fd82bd0611558e4348892a8b3092ca2c55618eae1542aa7c2632a9d555e121823eaa9f0a5c185449380a2124a906c785241954f62b2814d0b3d45260229148a3f30a2c8b791f8aa6f1b747a155098d16128a7fbd22b1fed521e3009386a24b531c0229124a817178ca844ebf8bba3afa9f2c189109d4f0e0af93e4a46b02a491a40af815e553a945c46d03ee00b290bc6df1fc147be39e863ea3031aa4142511786e60d6a46bd09b20690ac601b91808113)) (q (ReplayFast.packedGroup 6 0x1c425b91f487e7052408643a986960d2418c831705060a2435282dc8257029c8fb41138de6044c1d483f30256279a552c46700724352551c2a5006e2a8a4f3caab0dba30da095cb2320262c1c57d84d70256010c552925882572bec0958b0715fa050c57d812b160e2bf45548c3f007217cc19f834d28d622d4898815b187a04244f3814c95fb04346268afd155230fa57ecc4d0e2e1c2c18b831520be42fc15382fd0f4a30f43c58135160a2bf41cf8b08964722cc583812b15f62c8c5b2c14302192c8ea358c4c960f2a84095cafb062e2f7c095932d09ae3e346044b03a262135c03285f30262156c43a86ad0afd2bee0b384d724b2404c459948e95430cfc1a68315063600d45504aaf95561b7460b4aab86320c5cae0412b82ca0c5c18d8bdb17be05bc095856b181904361a4834d062e0c6c091810d297d2a9697e816515492aa62f98031184651ac5b18035116a03dc84d94e72a352a9618b831b189a44fc67443f397c6044c1d483f29547098cae543f3867e0d3418a831b006a0fcc6378aa182ba191a1f9cc2507e6317c54fc03128052a3629d84f087e70fcc6378a8985364daa1f9cc2509ae0a6c2f58039067e0d3485f83f3025a042427888b52262160c4f3c4ff2a350fce18b83150f061e2c3c28c5918ea112c1f949e1855a44221d4c113075212bc5f1483789e21a1678094848aa300f401643a98aa2044c05683a88aa312bc08943a986320c5c60b82cd2211044e089846913c2314c08983a9194615442ea804100a2309c97e857da02622cc489411399220ea465185510baa314c18b8113193e4cb461d81690aba4fd22acc15d01b9044e1d48ca30ab2314c18a8f9b116a2fac89892510d0a321409a8ebf22fa0eac27f811323c630ea1d4c5590aa2175462983a9193e279c64884d1106e3df45f588b5117644c442686852932321461d81350ab615f42bf84ff076e508455249e798a60ea464f89e700a2309c18b947d17d605940b394d91875279e23489e1a1aa00d45f5483789a20ea464f8c53184e3df445d8317063620da4efc56b244920ee1af839f111223ba41bc82f107644dc9b68c3b02ca44fa1d4c33f0aa217fc385876319660d2422f855918a60d3408480ff0752321441b89e10fd6279a1d4c317062a10b48d28aab155e0ea42c98a888ab3314c3858349067e0d3418a855908be32cc3b1810901fe2aa43f58a9e8ab315444ef85591946314c1a4834d062a2c0c30480ff15f630ec0cf8169151915662ac80a9014e277c6298aa116062a8a552c0352a352a8e651870b067e1c741a683150a5603fc5528aa30a3e14d46488aa900a213a43b28681092d2c0e19f834d02112a8618a91e315412bee2c885be9543328c6298349069a0c5461d819f02d22c8a4efc5590aa217fc4ef84670aa21754629833f06320d3418a831b014e02a4084803901fe00b4550804100a2324426884f1116e20748fd80612a3600bc1258479045631da4efcc9f18a61c2c19f871d069a0c5464585190a0a042407f8aa28ab3314c19f834d062a042407f89de8aa32fac2a88c530e2e1c2c1a4833f15f6115c642904f193e17cc3d2855895f71544827855118a61c6c3858c9f0be6056ca8e905f18ee18fc645862914e115462a8883781521a1619f834d062a0c6c0ad80350c8f042406945bf8aca52fa2a8cc530bf215422acc317062a15642df8b9f073e2e4a2dfc317062a0e941db8b888ab30c5c18a8b8d172a0eac5d44551990a0d2419f8457062e0c542ac8b8d172a0ea41d38b070aa22da22acc317062a15645c483b507662c0c2a88b648ab30c541cf83a307422d7c57d855180d602a22a6c0d506ee036a2a3c11f246502b636e80ac89bf094c03040ad845e02b46bb44938bde0532056c0ad2c210ef69a9806084b7014427494cb04b6098497c40ad89be02b402884e90932124c24a864d0ca60ef429185271806532c36d8d8b089647ac87085be89bf02e4b0880ad01fe12648478d830bde04d43c583bd270a34542ad857f119a21348fe43bd815a12648478d8309d2124c28d869b0d76361430484df0db60ef46c585591a290ef62ee81692a66452c009951511a10e5605883952a1502b6b088d6b01fe1aec0568d831f1217bc2828899115a40dc2a88757029a02e436d8d8b08960ef49fe93d31a290ef63048646829b04d4b1040ad9ad603fc0188c0300a213a4a65814d077a151c69d9035113222b42a680ac8c831b6c6c540ad8db6362c2ff93c3015a13fcab0454d980617542fd8d8b08961e649e180ad0422202c27f850d0eae1ecc2a6871f0a3657aa2a3c15f00a2532c01d826328860a8c19784250c5a337c28680270f26034c1fd844508a220dc17b9232877b52ac68a8d6b01fe02e409783bd1a76098c32043bd80621a6c3149035052a151c44c889d226a208c160923302ca016c0d9800d076e40c20a6cd6b08c60144274869b1b0a137c2f1814d1a2a5014a9988930a3611d481a8493092e187c69d86852add05366c285e31ad6053488581650162014423483bd262a34ea1dec69b0c5240d414a88990a8e44d40dc83bd03694be6999962aa3d7112c87087b88ab311a4028803d09d2126424a86530926435497c85588b7f16fc2de9233100e0b248f55385832656d23dcc80f10161d743dc835a8d4f126435352f981e256d28fed1fd0369) (q (ReplayFast.packedGroup 6 0x4c962b39324a9a307d4ac049078316241a3d3c0190f4d435635290d4a89f13b4a6844fb86de513a076c0ed09f531a60898c68a32316348c84ccb82a2332a106c00504194d6e261935aa98f1de426251c582ce17bc282855b238a4efca9788c291f7147c47d54bf8a1e4632a5bc12d25dd5246152936aa8f702648274bdf97be2232a2cc17d01364302a1fca9b29220a0aa16c565007a144c8859067038e49caa10c4d12aa1503e2af9396a81b227cae953fd82ca4cda9f9c09d029e4f4e01a92a0a58b02749e952938b5a06a2944c04b0f6a13ac8fbc6d30d9a0ab432192c4a3d31ed441684eb251146ee26b8f009f2f13640228f818bbe47a2781c5e10aba5892007c4e100ca404c439800f25f93ae6277809705b249bc9484e6588ca4a4a1cbd3f3000a4bc20cac195072e51d26f8c4ff2375358645a91f7116533060b38ad08353330405c8d611cca3e040188f3f1be2135c0d493ab24e23c0c7cb8eb92657132c97cc15722713cfe04c8088835339947c080310172358466090cd206a3cfc449889d112e027404c9013104622dc75c81a91be1399605c8d611982399475c809d25f1399605c932b1be2135c6b084c91982069c053948f24e222cc01790131e064d247328c6ea657358466080b901324be288cc24b21364caa80cc4992231330666090191f0213246b05019a03237c405c84d70062358426593ab1f2d4f4e0a78cbca7530ab48ad52f98de63cfa80ccd6109924be47c04e65828639927cec02f24e133066b0949b1e7e02e4377858b0dba3e74660929f1f01330e017901906d9047e277811e998302e40188d6116963c0c81a8893113a225c8098823116e330466184af1be1330e26b804300fa51641b64cc18172330c66084551d724ddc6f884d70353010c03d81a924714dde87682d926ed2d862688b60a70b1b3480b9220a6a74a3496fd54d104d2db61558b6ca07f10bc2c5475fa07e1d7c8d4411fa5b61a9416b8023004a1314049811f221147ce0fa915696172c2c94751b5806213449d550d5853251ea867c29d23e53ef650b80d89e633cc47a786e91ea53cc637886ed1f793cb696480d29e5342545734f218ab6175c78dc17303793c460b292849e0b41743a187190a313be61f18e9b879a0a225d7c46115662eba595c41d1655375620e82dc8e3b0d3438e852a81570bcc1bd80aa9567188c5594d418a26516a5d1d5c3105115f62be8f208d8b15940a3859a8afb35046ea8ef91e5a15f47948f9b0d8a3c445d18e47854242fa6eacef91e5a15f47948f9b116a44c43628f110aaa177c782878b0afe15ec096813309fe35049578e46872b15bc1ca4ba39176213477c8f2d025a050c0a78e4723823a6a362c57d1e523be479685550bbe435423193ab279e141400188b52262426c35893b48afb3be479685df21aa2e8c723855d0afa3c4427888b3113e22a43628dd51e62462c78d805109d2433c2db851b09462dfa867cef91e5a05940b4808f1d36026c0444f318d8a37542be8f1108c63be47968ba31c8e157403390d50bbe13c445a887500821a6c79884ef236a059486751b58d8a37542be8f111df23cb42ef90d509e222d42318ba31c8e157403388750d363cc42778041116622a42db851b0a3e555478d46c58afa3c442318ef91e5a2e8c723855d00ce43542ef84f1116a21d434c88b31152404c0b98f0125be16e478d82ad0d8a1ea479884e70da515f66a0904f0afa010c8da8dd48afb3be47968ba31c8e177c86a93531baa05cc2be807aa3d347a42785383812e410a9a9d35302ba35029a9cd4120be46d604c93a897471b747988565236a2e8c77c8f2d0bbe435441b8f1a9e03177c2788f0123294c5630f8c2aa5f312bc044527580fa23642da48138bf2204c8fd526b806249c2912c517185547f604480a2a2c315ac2349160a2c7157c8b151f7a4a2404c89b513f904e2284ae44ef99df256aa799c15b20a5277e276819313be09dc0494ef99e4244fc77c84eb0dde56f479951eb89d656f28d6c60324d546963c58a30a2fb3e2401880432bae22728b4d1ad194544fe3798f20a237183c22e8a50a1ab43546ea84d71e41435686a80511e4213547988d411e0e4ea286acf1b09a23c8284ccae500d6288a7d1c1492859186e120861b0cbd3e360b3936c97ab49d435c4bad83ea54120dec4e10a3e06f45734aff86fe1cdc57cc8030ec52bde3f095228e231c0c38843ad8e3a1c2c28c422184420eb457f8af707422be257fc3b3074e2bfa5d5cbab175a2e9c3ec8bd4975b1f5c3f78bac97571fac3f487d1175533a601d832f045929563e58a5499bf157c41690991109328e23384c72711327e048841d011d0e263b783889923411c85f814f014d060e274818298eb010c0b39265000a2302637c037270531660218fa2942f1ce43b14a13942e0ba45094c5382263312626c415081e1e0261fc319062e0a5c1414c3d80a213a424a4c3ba4a2044261bc035209e053c612c70b0e3a0c5418d851901b5308e2759168981b0c5418d80352a69302618c831b17c711a4a1f45bf828216fa583c317062a0a9c5834bdfa02622cc9e7413f862e0c6c09f4a1f8cda19e450f4bdb812e2c8e2649056960f11241f8413f827e048a582c319062e491a57ec4ef22352bee28292a69553129c9df4647867e0d3418a831b0c8d0ea614f83a893cf) (ReplayFast.packedGroup 6 0x6a429082351dda4194725855b2a1a21d4309833c8007025c75080b92b523ce4a1084d100050026ac68f4080071b9479e952f005e3bb400480030172025c7508f7d11664ec49278f42aa5f15542ad81a92932392aa2ac6e51e7a11bc0188f890a0a225c45b80b909364f3c2f59403099e13546ec8f43012e0144aaa8ea10a3655729fbc6e51e7a025c54f8dd88dcb1b94a9780b88dcb351ca2a8f370996322464286e51e72139cad591832012144428588550ac621fc8c693f72a9556aea2a8f370dca3ce4ad4c0b9093256063758f40aa97552c0535569805e094ca22554b88ce02e426591210196539a372c0b90dca06a4269954b09de3c046ec554b890a1b940d494551e6e02e46a38c89190a552c8c185110a16147c2ef91910a522ec2aa5c4851a8e515479b803908ce132c6448c85094244849f185630ac221fc8c696168dcb515479b84671a8e132c37295f51e851b96aa580b90bfe1b92aa5cd4728aa3cdc0ae8513233654ee2af8467099605748d585130b362fb42ff87751fa151566a3954b1d42025c6ec815723ee3ce401880b92a76132cac084ff27e2225cab488b703be072427888bf0bbe162c0d48b490abe1394a2a5581a81e516c0d48e4b2adf05ccac0554b9a8e069c79f80a6aa77135c0448dd8a95b0224052543781123cda9c6c065202621cc03d855327194de601880ff0bde3e24282889d117a208c28d923916fe3762998c16f2bb5499626e8ae72512146c261882ca4af144caa551f7a3ee02e4268848524ae351c93284f10baa22fc2ef858b0352503c66f952ea4cb536c05c525781721344018921da7563cf28fbcea12aa602e28f8c04b09ba47da581c01d0a95004e26b816724ca01ec0098b03104d449e26b8893112e404c44f88b726da2b9c2d684f0a1eb0b0c8f850558432238a810c23700591c9639286730e91279e14f89e69553141455493aa9ef708e416e4f798c6e0efc38f874704593dd625b9378841f430490e808e84130dfca904059805e0162003c20f000e08227b7c77f29593d9e31486251f693d768ca912720693d4e82a91829d6311a4233849e968b1c145a24bd597260e7c5d448e9a26223a45ea4e5b8a0a495c2c14de9806656a265bc4d92c4d2d5e3378b5691e723cc3a44b558cf219b43398b54923b1a0c84948f58d7a122c37e88f5123932ce102857c97bf0d3c1a08268951f00c4547417182e23d9a419c1310df320cc0b38005036a471c9784617828644e20b8ce5b1ede185c7bc86f91ea6355c5ef900902e2539a5efce5b1ede185c7bc8d570df23d4c264846717be3dd46598cb729ce1b7431881711ef6460c275850f21ea46320b8cde909ae126405381711eb9396e30b8f790df23d4c5ef8f7522c6029a30bcd570df23d4c2648467006a2f7c7ba8cb3196e13b472d8f6f26d6057428991ab0abe4e642d086170eea1cf43cf871f07d60c8272dcd572a763ac45ef8f752932396c37c8f530262156c2f99021116a44c42bf878b0b16415e0ad8e46a043355ca9d8eb10df23d4c36e8f7d1ef61344a7390e31eb93de66ab86f91ea6132482790572876417c7998f6f1d62396c096858b0ab617cc3c5857f206e22e436e946b20423dea37cd56f1aae2a7c7b7904f17be3dd4265815d26d601dc053803119d642c427f851527e2224c44e88972ad2227c41188b707ca48e4489853b15ce3d7423484e50df13afe9b68f932be132c6272943697bf3de47b78f6709a64cc46f48cb117be396a658c0b119623ac46ab814f006a4cc46f48f791ede3d9c2ec84d30aaa3afc02195ab1ea613c445a88b72703426c9c055ab8b164abc27f93cf116a44c4ac9c78b0af53afe5cc8d569963355c7bc8f6f1ece17649988de90b4a069c3058ebf1cb6564c09a8cb0ab273de47b78f670bb24cc46f485a5034e182c75f8e5b0286029c4f94ebf82de069c2d2810b026223fc0ce88451186281c56881b71d7e0294035815b163e0eec2c553319ece134c7bc8f6f1aae54ec75893cf117621349988e5b2aa304c48e053319ef23dbc7b384d31aae55447a993cf116a44c4a9d8eb11732162c9578135266155467b38f791ede54d62698f449ef354d47ae95931ef249747a98f67011237a4aa89580ab271bac7b355818bbe4032aa8c16502e65542ab7c0891bd11e6e5b3879aaac320a44519484aaa3442c72d554d9e66047aa9dc14f012e022482f8f52aa6b3e5c7b3553388261162810c11f1bd1402e3d18a7496c301145b04efda1a232d62619236957f2afc9f84cb19732162a16dc2db201505c62f5804508ca32d465893cf116a22cc45b94db2026227c40e8f5328f2121ca4285211eea419472d80670ab621d46ab86130992415c0a780971bd201ec62781710d8608d419e91391df90cf6022802f20422d8402e833d0c91189e1b6881b2136189a487c143255123ce47986fc8717243c1c548e386ea519a364c6c9208110e633d88e2886b0c541ba835a867310e419c8434970f0f041d78b86a1231ca4848890497170e841dd83b3171554be3799536aa473e547c992fcaa37411c0ab80a6a04700bc8115515849e09542be550b8c5215f2a82c2d72b7153ee14b9592a9f31bcca9d54f38de653ea907c2d1241d539e37994f8a99317cca644183a996060a957c143255d503e300940e960f0554583535581624d52196c2650659)))) (q (q (ReplayFast.packedGroup 6 0xb1450f85f713d9287e7fd86968bef15f450f803314da2c047f88e1d0bee2d8a580cb010266500c6f94b019b5a17ac5b14a6d81723f640998e82875f077497942f3866a088e1bb833725e6076422a92c914da031465e843f017603241098b0105e20bcc1118c13222d088e0f9824304524a2c1d7822296030ddc19b811d160129b613186970d2a087c53c83048b6729dc53685b3140d2c0614b915895ab174c3064ad3ac16346a53ec7871efd287650e8ebb1cce04c47cc4a1d943a38ec0998ede94430bdc8ac4a1f9cde3ed40998f82943b04d40978e88842719941bc8212875f119c31c426f961e2c041d78aec84270474137821305ee0bf48ac47cb88261f2a169c4fd0f021c7a10ac751082a445a109ca1f04de0b4c1828213043e287410a4a1f842a0b4c53c8a1e842b0b4c10a8a79144219a253cc4110ea6091488b4a21842a0b4c3328377062a29e4510866f14f929e63a982c720811f2e091819a8ceb104c21f93951a45085608e826f042a4562330c1dd02110856169821304de19941bb8315042a087c4e78bc10cd21d4c120877b091e197c33080570d4213bcae842d3a5e609bc10e82ff04260ddc18a843f201e29e2109c26f023a0b4c17982f904260a0a124c61f0ce60922169c26f007655fc137c377066e1c0c169826f222d127e3e5858a84df0ddc332826f082a0ddc19b870728ba529433286690cbe1974273912e85a70ddc05d80c928ba529408e82d30d0a09043344123abfe048a120c24115a50b4e01584c105a60bcc14542d38cd2091426082bd80560a2a124c96f0cea273a08ec377081e0b4ca52833728ba032406287030e0a445c9c881f916222b54332849f057a2c4c25c8025096612fc2609063050a1b540e282fd05f2047412481a318465042589c1f9017603243bd8685048e19a65aa8b5916ae2f5a24fc66506ee0cdc3818b11018a5174a5280cd08ae0714831826d097e12d43bd91a9048e127c3344ad5881e0b4c1bb83370e06445c0fc8ad516230ddc18a8469230a1dea56ac40f06ee0b4c19b87030e0a4e44a2e94a5019a445c0fc80c501760324a3492f303ba07640e29387229e418c25f84b50ef61a148d482470d2212846c78d710a0a2eba569c2470ef504760fc804f02392b462bc857714cd2b3e36e8fee93e31d3c3aa89f085a703142288acf06ee103c169845703ea0a5c15e918116224e42567c377081e0b4c22b8b7d222e41f49c880c52216418c14b84b5098615ac54d8c6f058224bc5678801181e2f946058bf117ba05bc3c58ad2959f1d443a787030f4a2012497cbe5181604d45f842d3881e07d40ee81d9038a074406480bb066a24bc5688ad505a62b3c58991172552303a589c1a9019a07740e28f4103a2076458893910eee4aa46c68b131e0215d2589c78b162d24be2079155162649ec88b42d3819a07740e28f41066a02ec06481d103b20ddc20782d3222e41f49c8914f18162fc47a18eec85a72b4406681dd038a3d0405d80c903a207641bb81f5062a0d5c93d8b1127221ddc9548c8923020b4c121877b163235e44978d8c99134aa413b8d47163233fc6bc8d8d1a2e05cc28f8a04963332240998b19035132267768d0e963304cc67b8f211ab52c461ab8335062a418c25f877f0ada2c443bd871f043e091c9714b13a0ca2c4c941939096274194a204b11897e130c3bd8243153524be28f892e95ab103c18a875124561df464491171cd609dc13e8dd90ef52b460e881c5081e1d546489116959f2b3c5688b110b662c62568c5af0b5a2c4a567cad1159e16ac56a4f438eee1e92162c04f058a02327a0d10b270e1ddc9c84f3d81760324066877b126624b4a298533125d3ce62ba89f31e0315cc4f74eed8f1615d64fc8a690aea29d2750ce4b1ea21b747a44e4b8de61b7c7d84dd98042091c09284bb0ad6375636892969a8f013c0464c91819202ec93d85310e2a13e483193909913103c1b983150ea24a5c88b81f927d2481a643c2232949320e1bb831506b608ec11b877b81923e92342c23b2041170e11c80871ba9000e00185c31d421a143bd8f368d0b320c0d480310d0a3cf4a5480b8990b05cc8064c838172320c79b80310b863a8400191f71e724a6c6ec84d7243a1a1600186849907170c75080030ef72c8c6a346e58a762b9a2e1c5c31a8d1a168278d468b87170c79e8003209d170e05c85c31bb250dc6a39581000603fc3428003208e126479c829f284200bc776468593c613247a945c389ae000c3428f392942351c8a185c31c9612cca1d468589ae11a49e785c3800622d44599251202644dc6a38e4b006a050c058943b00da12d499b816500f601049b04009919a21340da40039a8e02e40048f3723ee3ce400186e51e7a4fdc9bc8ea0867b170c3664009800602e40048f392a6e13443728f3d279e011480491830992119c6448c85116e207434281a909d60cf426285670ad2463431b8f4120663bb219ec74319123214287918e801302e4001900923061d0c2648c89190a0024287918d0dba3d0c2738855231e193c3bd86cc800702e4a2a8f370006376402184c90dca3cf42f580a7122622dc0a7881d067a12647a0903322723bb219ed4551e6e000c6ec80430dca3cf42f589131166404c62784d700f6102c45b881d113e029c64888b500ca321c6418f3908ca3c0424393eb053e) (q (ReplayFast.packedGroup 6 0x3dd414542558b4a2ef42d64241924a0b9c491423f869e0d5c1218933047e24b429f8934827309bc1bb8213042a0d3c22b81d1038a07640ee811d019a167409c945d21564e54120825505a615a418242d383e60d5c12182d2860b0c141d88e63021e27fc17389fa860b28541738a3284ab0ddc1098215069e115c0f981d103ba03342ce81d906ae047400183b105a617dc12386cf0ad2293451986c11ed909061bb8213042a0d3c22b811d038a07440ee80cd0b3a09bc0ec8a4b048215d412a424186ee084c10a834f08ae04e4a2e81f303b20904511425584aa043c5064241817603241bb8213042a0d3c22b81d906ae24dc01682e70bee28e209cc24102720ddc1098215069e115c0ec811d14920ddc1098215069e115c0ec81dd023a14fc523413984820ddc1098215069e115c0ee826f08b21f240e281d9060a15e439583b106f2245441f81a70272043c2d98a06860b0ddc1098215069e115c0ec81dd14ea09041098377042a0d3c22b81d90fbd09569ca8e5284830ddc1098215069e115c0ec80cd14d20ddc1098215069e115c0e881dd019a16740ec8a6704de0ddc1098215069e115c0e881c5023a03342bb8241165a2e7408783b1272a398a120c26f0aee0ddc1098215069e11643e48457038a04740668723060a0e2c3388241076209540014241819a26441208b9a871707643e485770e4651cc48188af148a0de61d8878c860b2c6c5998407021e0ec43b6838b0f1909be1378213042a0ddc1a7845703b207440ee80cd088627ca137c377042608541a7845908ae07440ec8357023a0334a2e90ab0ffe07cc1bc87cb05a617dc137830513f21acc4fa426f8d264b3c13747cb83e60d5c12382d284df2b741378af515da0b84001477392aa00b236ac94d005919a6360939e8cc3200422e4443888627ba182c68706f1085610a8213019a0c1422e81dd03b207444f792c916b5110e29f89f6860b0c54182835321ae4bca111c5dd0bb23a9a10ac3770cc204b4182841304460474066837708864e5410a8d230b3a3dd433445af8bbe434a10ac12d0b5e0474109844308ba088c10a877301921b5403a4773853e1dca169c3350176032418a877b251612fc260945305a51dcea2e88048b5f0ddca33917706ee519c3a0811d0f4a1dcc8fa4569825a2b442ba449f800604cc6864443823a085411183050826076422187cb259204b49ca80cd0b5e1734a2987a1093e24bc2b489f1111e1c543ba84e50a5927c653487df8a7e29fa2b4c5690762291429f8a488ad315dc2c58e630fbe043c524449f8b9a4b245238a7314ee27c42e78569111e29d41d8849e93e30ddc25e84e516d61c2487283368f4312c425a85ce8b5f04b49ca85af03521e8c8638a47076229d22d7c5ad1ffa1c2438a87a10b5e291c5338a0714ea043c2bc83b11cc516be49785af150214fc535492f940616ce29f8a0a8b5b16cc2d68a0f0b562812471cd1903511f2e09680cd1eea0ddc2ce8669a1ca519a2d6c5ad0b5e29ba182c22304260474066837708ae445c0ee81d9038a0744381833701924e540fa89e7051627c47ba8b108447084c08e80cd06ee104422b81dd03b207140e880c90446008c20891170e064e5419b874f14f2279c4f88b110b3a3dd48cd9157259e08643488c430cd246ac6b8808905b9088e1bb82130822115c88b8703023a07140e8939501920cdc0ee81d9019a279c11188e316220c1233ac413033d17de2088243222d085e02a84e72a85084e10980c50bee4b243e58675042d1f2e80280c5042603344f746758a7e0ebc10980c5200a27ca2fbc37714410c164a7945312a214d4299895715f2254a111c1f50ef5085e97981d913ed084e1828213042e04b4111811d019a0ddc18a80bb272a4cb409481c50f9612ec25f84b50ad615b449788351ffa09040278c87092e46a424e430584262b54096811d0cea076404c80bb0f964e52109c21715aa04b410983050cea07642fb8a1c860b085c56a822304262b4c21f81d9019202ec7588c1306ee445c641955706091b5625b82868ceb032403642178cea04b4111811d06ee2c043a294a50d0e085c1a9870d0ea20ebc58687a5100a1b545be939503b232f4588c35706a6302c5f0813317e12c361bb867516021d1410b83af0e1a04b4066859d0f3e288622a810891c712cc25f859a842f19d41bb8b01294a085c31a88e3023a2b5451048e395aa088c18284111622126a33acad5025a04740668377062a0bfc13188e3066e198406487030b3a01b433a8ffa96032b5418a930716021a44a2e9167259207cc2204b0195aa29e4802830495ab04b411180cd06ee0bf417c92f303ba10fc9678b0d15aa16748d584a328ca4c1c5804b0d887e088c1bb8cbd20be0cdca2e870309462c0624d9579222d2b561bb92cf023a084c11192f3087e071422a8ad505f24b245898b010266302c5868d8e96030ddc68d8b0117c12c4e111821317e2358c586d11716031a44120865308ce126a56ac12d27290bce25c84bf28a6105456a4223819a0ddc1118741018a0bcc330859c94db472c05c45f7a09e0bf49b542f384461d1417980c501761cec109811d0bee076417f82fd05ee1a5c2be8a6d143a04a4261828694db2b74586820315d917de1118745019a0bcc0648481018a1cec3818213023a03dc18a92f3087e071422a9117272a) (ReplayFast.packedGroup 6 0x18d45e34b339f164a02596cf671e192c96311950a964348540444b1d8586581243ec6a522125814915887c963714149f04b19a356419c8e8921e962746ac4fa86369623158c3ba85a0961b06240f24b07865e0a749fd4b0194ea29cc3f08a5095f311348d64af5853a4452577c50b15db21fca6f44918eaa1d4c248447b898e15842b1918d08f6144425d84c310fe193430e802309292b76a0c807a95ab1954a984ad190fe142c8c79398955f0d141a081a2955757f406a4aa5881e10448844aa388220a2a550c3d305112a3e39f851895031f744d14a798aaa1e149744a7780624dd2537cbdf249524ce127802f126505260a48a6b854e42fa534c7752221299e26580748b8b17149de4a4d84620b9cb1146c7846a1b1c3ac4a4b8826068a524c23105ca0962046c09b10a605f4010808c948f157ca304a4589ae01ec7c9946a947315544574a338f920682517c02f284128ae2ec85551749288e0d48a2189d6224c65a89fa942b051c2b2910b26aa068a507c2910005282e15285749413053c89c4a058086135c0189058940722d445b80b1028600d49c049ff8ff21f02198c03f0c6e0cc24fdc893112e434445b85d52be127de04480a68d531aa41c990ce93eb02cc01d815f065e143406d49f191fe230a4f7c15b2271278601889e093cf010c54749e1a5620db24c8d48525a6450202ac0550cb21252031c4ef00c525563c58f890a0a4f2a499c04325c9248e4918e2d0de638d22c4ccdf1ee9018e2c885890b2e018a491c9230dd638d2497c511232124b6022949300b9248e71d8e351246342414d84af1b4238bc4968e310dba38f490a86a52ace43d47158e33245640d48f8912709d638e2496c29b26d638dc3c584af1b42135c85f932f025a38ac01785eb279e22d445988b72262227c40e85830dba452471e95671c65249688496052455248e71d95851c560a64684815b006a415c25780751c62368425884b70dba40d471e88932ace48dc7194915a80636d2471c6eb1b8522c6945871e915f0194ad0488f80762eb21e7c40f10020f3c22d483f8fe24e2a3b0c37f0ec120ee1bf8803142d205e20e8b388fbf1ce498047cb87be4fe2079c0f321cd1e361ed934e8f0302645a5476d89fe4c52395c0d501b20cbc0b1471b895a175c9d746718bc2589231ec4d709aa34122e6c0730be218f45fa45698b2214621f9c58f0a310c6634d84e311610a0e396883a80e7173460185cd0ad202e43388c690be20cf438d870b06920c641a68317062a1db4153863f18fa18a40398c4907e612bc1418c2f0336059c5048b2505ea080458e43f3867a0a9c6348aa102b6334c0988aee80e70c5c18d83f302923cfc09484b500e519c619e8b07180515a62f8833d0ce215a4338876d067a12bc395476d8be20cf438d870b006e0a94551863923bd1cae2e68c7d052a18a42f8871b0e1618fc6348671067a0d241a68c2f16ca066c624816705362c82338cc030b9b0cf436e86710b991c560218cbe8ce3044c31ec5f10ad20cf229ec4a10a7917c619e85b38be2300c01c87170e160c6418b8315254a0a6c94f828305ee0bd488f8c7d1542415c3d285b3017117c655792a5022517365558c1687530b0461f433d862e0cf463b8c9902260ea46138089191600fc5f5809713cd0ea603b833d075231da21bc34b067e09c4a89433d86320c5c2e68ca7193217c45f5833d1916022481a8c271126010c21b433d954a13241a58319069a0c5c352910905ae015c24c864f06c6139c5d09183067a4a3a2f8cc990dba32b22e6c6eb193116ce14a80e68b5b1bbc0b84579839a023a2bbc4ed0c02062488e45758132411a2b4c09d186d14fe3128b6e87530ea45f5449f86ca4242243c4c91e65110e0aa905e887b10ac31e4437a026278462744079122006424c8363096e1a8c23e847f09ea46321d8c40b01be205a1d7c04309ae206c45088b524722a34243438b80862ca21bcc5f10bea3b02111ceab04463aa2182c7811cd50b4e2b5954484df104417b845e848f10543e1424388ce11b431f4241882a1fe422f413989da04e211dc7851aad02ee06680ba83e704c4660411d8c52347a064cd6d0c5234f205dc11d07ba0f241bb81f30e9e1cec3b1843d0192445c05d824283e709041699005048e07cc11d811d07ba0f7c1bb8109019211240368d4e848f08ec0ee860e83e7401408e83df07c207ca121c24703f2090c1414241a00a08ec08e83dd07be0f8418281dd01920cbc036824103e609ba182c2d3200a08ec08e83dd07be0f84064832f00da0c14137860f03e50c16307824085a704741bb844d021109be1488d3c84ab55141ca92c2848f07e4a0e8288848328b4517853f145508fe34b900f0d1d08ee1d7811d07be0f84066859c842b346c10a8d8e846f0d5c8cc4215826234ba109cd5304a634d20f9c5691e7104e6027808e823b084c1bb8215069e115c0ee81d9023a08dc11d8f3c823b0ddc1098215069e115c0e881c503b2077422c811d019a0c5413781390e82519c3fa81f3019202ec9ca823f0006090412385ad04aa514c02a802c848f39540998f69209e3542120d3950f42414c675849f1a9d08fe1a78457038a07440f984590ffe1fd40ec81dd06ae08fc120802d230a091c12a82d30b9a1e842968ceb0e2a1e92169d39505a62c8c24d8695086e1bcc7ef42d391c6))) (q (ReplayFast.packedGroup 6 0x1f7c91f808f0b964e2c49c43dd898200ac73e43c787ba0f8c1f283798122007c01480d301b607743ef8e2a85e70f1c04884c108ce00ac17c82cb05e60dfc1bc42f38122119c17c84c1078e00ac58e809108ce0be416584b90982310c62982f3078e25ac234845b068a216c17886d30ee21e7c39e849b143d0f861f0903886f32c7422d42f385e64b241798373078e130401583791b410bce04882f3078e38bc42d42cb898212e420882ca90b7024423382f9078e1ca60158aca86f30bf477642f385e60dfc00f80291f790be637786db1f610bce3ef837f05f212fc25983790b32057c22d945f05e50de617c837f1d120de21fcc6b312f10de6048846708b610541bc860f138e1f344e542f985f22d9425f802908a2049217ccb65078e25ac332809108da119c00f846b0052036c3ef8c5f0a2a0be43ee87cd13b6105483b8b7d07f20a8c31f86b3139d0be6048846d08ce11ac4c589d906ca1f4439489dd082a41dc5be83f9073a0be417882a3064625c44bf863f10de274442d82051499317e1e38aa301222d9400f802901b61f7c7168c5f1c552a8e259801f00de0bf403a43c7803e00a422e8f0128920f741e58aa3078e117a551c4c100562a8a780c4c100563c0422f841105093c0622e837306fa1304015801f005256dc1444e678966007c7334ef98b8221c24b5c09108ce1ba43778fae849309244b54eed84de0a12744c4c100563be2743c37301a515e601284b903be15e273ec3c9051139ce23384690935399e03a81d300e1398e540809092e7043c72e420192e6080410189889c7b26643438a809c771a1c4da4e39803e00a406c4e378706407a1f9c73f07e538d671a8f37085e3aca71ac42b085a3a8a49cc0a3126a1f4449c49cd8b7a14a2339c9d50ce62732719c7510ee239aa4c0c02b003e420461a822492ff25fc3ee89809c6326cc33c89669c5f0bf46b0437986f23eac2fe8ec2989b130425f837f189a116a715ce2b138a1f744e34e2d92b21f744ab4e2b8fc61fa44ec4e29935a1f8c4da4e03930e1f6c4c64dd98b9a314a540cdc3150226926e1c7eb0fca27626d8c7eb138936860488d61926a1f7449b4d57936614e44d54ce5927e15144d949fba12a3e324b7d013113e5722496c66d0cde25ba331c23d0cc50246496809113f6119c2348d751a66554c6c049fb9b16024649684bf0052024476d8ce719ca355c4fd81711ac201ac150858b08ba10a44a5812f026a3a1c7ee812928b61454a5a4d618966007c03a815b13f605c4048892d1db6162c22e8429052625d24fdc09113f6355c79f8e1908d23f24260802b003e00c414d8285055a0bd480a8827213640d423a957f1e49355e259801f00e20a6c259801f00de01c4048892d1db605c4a248929085220825e5c3db051125ae4b58679139d27ee04884671f65024637981710966119c6ab8091179631bc4fd815d028636824fdcdc30b161bcc0b884b3179631bc15280911aae11a46ec89fb1b62050ca3584d71ac2554c73e4db18be604b470792012942050c45a8db122624eda6ecc6f302e212cc5e5815d18dd27ee23484bf0056007c25c8fcf1c42012c01886eb2a463fc47f6826313f6437a6e1c4b313de2f2a6d0ce031f72450c7394bcb8de605c4233802b1796152c6d04bcb88d21bcc0b88dc30122130401582850a960ab46ec86dd206a3f545e58e289bb31b7479a4dc38de60a6c0b84927805e2302048c4b3003e009425c8099012201c403782f104ee0a9c49489270b160e9449b815d0f45355e49686f302e200ac2a586dd1dd524b66a38d5702e224b46e180970de638626e1cd571b8624b40448d06925b24b46ab8dd8925b38ac6ab81711b86130425c84691f923fa40188e2d1e4a093c4964e2d9b86362c01884691f92130471788271052426c40e847506da187c1258e2c9c5f4ea480a4e2da1b6362a715c0771aae05c46e18d47096624cc94680a3104e426c3738f251f124be47ee4d579b86351c00f809d0136362c6838d57006211d430f86231b3a40d4aef8d449bb31bcc0b84dc39b8605c423386f31f65370e2338d47013a35d26d0c6dd1f7d355e2348d81097e12e489389fb1b31351e2338469093624aa691c9ad0a66150468cc9ab28a624fa68bc73d0c71343e27691748c4f094c3134d09862a1864a0f8c8699830d1484f4cb58dba3642656c4eb23c9329e2af84670a22142c5ab4c998e12585243ec2c310f906060c09170819f1664067859e9923035caac80d2991715542ed93e0991315549f04c8389d61b3263bd09b075d1866236861895570364555945c8cbb0d3c3db865c98bf183c2258d22811b0b040464c3fa90a56fc4534c3785aa1a941458285071a0aaa613c49906c5305e3b887350fe21e7a392c36b0e4a422c5d64bf58b9a01cc2f88c5e97e3104417b8beb83b245425f0c42305da284a5b9c2a9217d2a5e54b85410a8a2dca43bcea90bd63a9a186d22d10ed0b863968201061a4dfc1704bdd90da0c923c6c7e505da10c208cc11908321e325ebc3eb20a92ebe1bd82f908ad2eb62008430974b0dcc1ee845694670df48a8845f073a28ca170c2e128d92e762af859e9737461424b4b6fa63602525b2c029003e034a5adc37307ba11625acc1050175091636682450da52d5e2dd91cc8cbf186c32f846d00590f5e1eb828a96ab143428a91fe9673) (q (ReplayFast.packedGroup 6 0x23c04880f515010716150922a81eb03d41c2837d0156023c04881c7038a1e8a0e3c3150e8238cc014812d097e04a4260802b003e071c4d387d3133e163c06a81cd06ee267c09684b3066e44e4233820103b634940978d1083b7076c494420188ce35620e3c3150e8238cc014812d097e04a42598467003e1f5410189970b1e0e8c06a8377038a080419b81c712c50e16055812d011e024400f802908d2036c069923f070a163c3f5899d0a72267a1c2c0ab025a007c01480db05f31cfc233846b0a3108061d1897281eb02ac096808f0122007c01489a305f203d42c780db012202ac04789a305f2163c1be812d003e00a410080d486fb1d043bb83d50f3d08061bb874105f204b425f84b308ce00a409489950746071419b8e5d021e25840e3c1c71c6a31bc6ac41c5898200ac0e640f588ce11ac54787a30156130401580f50eee07140e6c3eb05110716096801f0052036a07ac0ab025a007c014879d0e82036a055c0f501221fac0e680f5038a02ac04882010b260be63f789c484030df40e6c20101ea07140558091039a164c60b87ef0fb2272a0e6c1cd01ea0be4048420181ea024410081cd05f31f9417c41cd838a02ac0e6838502be51721c2c1cd01ea07140558091070a0df42c987412112080a1c2c4c100561cc21bec385012107360478091039a2a040e680f5038a02ac04885930fde36c2101c20313961f544e242038fda1f6c4ed41cd8406073405581c50b2603d40488e370fde25a2100c74f038a11b42358793067e407a0e6c2030e6a02ac0e28593039a187c07a809108ce0df438b8c7b0f3e0fbc100437d8e6a1d3c236846708d61e4c7358c170eee380c1028eff073e264c3ed899684070734101898b136a0df4822897086fb03d41af8091040a0df42be868113ae0bb436d931286fb1ba40484203841203d20e6c0f5038a02ac04881cd08da119c2c9820323de270c3f689ce840707443f789c2839b03d404881cd0fca27420e6c09101ea07446e140f5811e02442368467039a03d431f84610e7a38f207ac08f13420714055808f012203d435989a481eb1304236802b08d6164c4cf87d70fd2269c4d18735182e41dc07a41cd815600ac00f81cd04060df41f683ef0459080e101837d811e07340488a8106fa4b242bc437d8056007c840904884070714055808f0122164c4cf87d70fd2269c60b89a2839b0714055808f0122073410185930e7a1e7c4cf87710fae269a101c08f012211b42338a810e6e38f431c41cd815607341f782a3011e02442338e3d1e610736055808f0982073410183d3219d080e048802b003e089461a8a80839b13041ed90ce838b02ac0e284c1011e080c0e689a48407023c04884670d6a080c23089a10f0a2cb2101c46701221ad41be8a7d011e113c0e889a10ece2594102820307d11d9e346899887d325d41f489828d6b02443c1808f150202442338a7d0f06130401586b50e630fa455046b5811e119c015801f0af23cc41518981045915e6048802b003e38f44cc868d0455071610481c4889f02443c18385811e2a021bec7851e190c962358469139908263f28090838b13040e280ab039b1e8c1f7802b179507160e28dc30121071605581c5039a0be410483e928b9082617c898b06be08244c581d113a21cc40488971040a0df41c28767136a0c94340886b13ae0f7646e86db0cd50df6233846b06fa0f1e39c851886fb007c0148aaa83a311b423381d085f311b423382f90e6e38ec31c42f98056007c964822b041341144da41cd838a25ec0e6820905e71ad44e842098056007c61a92c9044907362368467039a074639b863e839b07144e886b512f5071605584c100561e8c39a879d0eee03d61f782888157023c048894b015603d44ab81c50fce1f6c4ac895b0e6a1dc43ce41c5838a252407a92c912ad07164a9801f00520c7406980f512ae023c4a58091214e1f944ac40f58156023c4a580910fc21fb43ea895912a6256c9c9873f129e150c49d860f12a6076c49040ab811e252c04880ab0fd6255a055c08f1296024405587ef12a502ae047894b0156429c49d858f129e12fc259846b08d254841a2852d0a6e2542055c091097e12cc00f802912b216843f089570fbe3cb2047c08f05e607140eb80290156105400f81dd01ea3a1c22c40f585e607140eb8029097e0734092808f015648ac260802b05160bcc0e281d7005212fc0e68125011e02ac91584c100560bc414440ab85e607140eb84b3003e077c037857903ba07340478091097e119c2358025005211a40e887a30c02082429480f505f2024426084b918861b4c055893905be113c2e6907883a30bcc0e281d70052007c0ee808f0122119c0e88a7d13ba1f4406a883b13b107460eb84b303be12fc2d0883b1ac107160e281d106fa023c04884670f4629f44e387d713b9071617981530389074617981c503a6074404780911c561e8c2cb83c7138a25142a189ba878f1fa449a437d85e6023c60b837f096607140e98091097e119c50b859914fa24da0e2c08f05e60244233801f00520be416581c506e62d6496c921508b10716048846705f20bcc047801f0052034c06d837906fa1cfc3cf8771011e0b2c22c84b9225d023e17983c7098200ac74d83dd05e6399c21d8449012212fc00f8025097200a423480d301b60de40ec81dd038a) (ReplayFast.packedGroup 6 0xbac4bb824307fd0fce4da846d08ce1acc82e89ae87c324fc2a189b2879f351c04887eb13320bfc0ef837b21090c8e12c8383064626d43fe901e86470964137c3f907d509662ea846912ce0c8c4d9826f136a02ac3e488030fee26644db836705da1dac20283cf0cb616fc4d886bd0cde08cc47a8bbf1fa657c448d88b510b2426c81a8258879f0c8c4d9826f136a02ac40189990fee26dc202876b12ce0d9c3e483cf0f1a221c48b848b0d7a0fb44d843cf92ce09bc4da8323136602ac40189990fee26dc20283cf130a0e741dd945d12ee087c1f543cf86ce1cb41db88890f1909be19189b31a8e130401587fd0122199c4db87d91332077c1bf826f079e0a2a191c9671a8e00ac00f87570cf20c8c34b89af07d626d41f980910fd61f444cc89b703be10541f08985045632ca1f9c7c90fe619dc4db865b1202172c4d843238646351c04880ab0fd61f444da8999136e1cf40ef84151c660cfc03982df08bd0c8e4b38323133220043fd89b5136e13ec4808917216e25f46a382f71a8e077c4fb43238f92259c1b7867908da11ac1768073064626d439e87f3136e10141f78909102a10c429c871f0f1e0e7439e83f3130a090c7a189770742263a29cc4c109721d4c62195cd19da1af44d843f3873a1cf41cf8f43131d0fbe3a4872707e626a2191c42306de1d5c236846b0f0613ec20d880712062424436881507de263c3be90770a721d0c4c289a9076e0c8a2b4c46708d61d0c2b445c38a6a150c68c45918cca11b4234870b0e7a16442e146678e6a38cc19f9450887710fc17c843a867302e433383388cd70e7c47780b90ccf221c36e90a287e7119c23583f28cc71cfc71945c388da11ac2e182490ea6196c39e907a8cb711b423485bf0cb5197ea7994f91ec5173ea1880028b97237435e866a8b8b119c23587470a31090e10f82428b8724b44b6867913a917062e082050d66262a2e0c6b312e116fe260801f004a12e40148469048a197c36645a181561f2423684690d66273c4c481a10cca164684985368af300ac00f802500521acc3b9453988da11ac18a92d488371d3c3a88806843307f417982190d66106a29bc6730cce19b44e7453181123a82121c74504850fe634483f889f311b42348662889f0d141aa82708877113c4a1843b1281113e227843b0a7626ea227c9bf0a8226e221fc4bf08d612e423485290a5a03c42e7443b8a6e14cc4a2441b93a226844e78af713110fe623684670e6e18e2179c2f307f225ea179c6b705e50ffe05587c91366263c4c283ab093d0fbe1b383ff074a1e321f6c67b07d71acc4d7438187fe0e9421842e1869a0b8215ec38105790c8e399832287d30d9c52443df8cf229321eec5ff148d0f6e1dd8b8687a71364a0543cd8c6a467a1e4c03529c50f1e17a85c2872f01cc6ec438589f2171202ac4e700a90df620a889a81571e0c055437982ce0e5a1b9d5770f710d86041906e866f1374944432589ce568a182c10726390bc6027917a85c30d14aca42bd806e5492120d1cf16fd080e25b935a8403573491e41dd826247120ebc5ff19bd02b60d380ac82ff16fc0bf41cd88ca484a0e3c46d08d22472055c0910fba0734055893503ae071c07ac4c1005603d20ebc0ab038e073417b8934839b02ac04881d7011e27dc6b040f585fa0a12055c1c706fe1d3c0eb81cd0156313422d8349082a39ac39b80f48157071c1bf81d7039a130401580ab1d621a1c3b1870501ea10541208b1d13fd03d635989d2815707344db81c706fe075c12080ab02b62a8a055c1d7038e0e741bf8241040224ac0eb81c706fe09040ee80f5097e12cc01284b904de028417e80950b8202ac30587050b421d843e5866512ee25f44b3898506c20b82100c2ff125507760488e29011e075c0e3837f01220734182824105be01cc20a874f098212fc23584b908d207748268b6b0ec61a0438282470f82172c36880e5058d07760e3837f142e075c04881cd060a105422d801f0052077410083df01a908063f1898683bb0c7471c41c79cc6071c4cc8eb10d0e1acc4d041db82e6248a0ebc1c703ae02440ed87e3133d076e0eb81c7040203d40e689a7064a26740ed899b0a6e24f20ebc2010406075c07a8029003e077406a42038402073425f846b097211a415e835106921054209840f040610ec4e5899712c6173c39d8531131a27041d59292857b0af4100837f08b2130401582f105120f34260802b1cfa0de2178c2bd04020dfc22c83e316b60de215ec091039a0c1421f820106fe0af49d189fe857b130439482f1057a02440e683050402119c25c8469083640f4714868109390c163f189ca840308043ee8090840302440e389a3060a38aa0e6c091039a0802182c1df126908261b9840f0792116a101c4c1097e0d4c207830484031f443e689d8839b02440e6820101ea0824964833713161ccc8268aff040626d219bc7cd0121080e8228681040508263e689bc840702443e689d1131625c44eb8361040a1af43358bdd11bd08063e687d7138d07360e380910f9a26920e3c42301222a0410481c7136a1a1c75841c7841202444e889b51d624114332868112e24b244eb836705da08cc4c5820504b20f7442b40f5803e00a43ef8a17215a119c2358591078d02ae210948a811f03d404780ab025a007c01480db0fbe034a07ad2c9011f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc04787c9136a024435b856912ee253412189850786127a04fc07308ce0092048c073011e12fc259846d08d626d440280cf20ee0ffa015c01f00e6119c01581a1199200a2015c01f0d1e1d4c014c073011e119c4d786b3136a1cfc3c78e6b004b331462986f30b99007e233846b05f2024428c83ad0b8a1c4439c820705e6007c014809f004a0dec132802a813f0bcc1a7825d038e00ae0d08219136900961038d4705e60bec138868f004a03d2014c20705e6007c0fe89b50b4215e41e18984804b0bcc01282cb038d00966a382f300d6081c17d8073011e11b401284b908d2203c40381d52006027c04a883502c60e7410089b4803f351c17d84c100e6023c236802b003e00a4234826d0d1e08f4134942b06f64b7405d8806840f00ac00f822b17821a5c2be85c1135d08169f486d6840309a40fe85a0838f351c0e9801f05fa0f8c0358baf178506c620a837f0ff2116a0d5c345235d068623684690a6e424c124413f8c5229da039ce7300e5046692680b881eb1a5c27c868e8177400c1eb8ffe81570ba45d6409188ce11aca4140738156266410e89ad1a8e130425c87ef012202ec40589b7101a101403982ed05d20bac4b3897d12ee071c12c827717ae1b344c78985078e1dbc1d0835f12ba122c0d5840280e708744d680ab13321fbc04880bb1016203439a89b7080a55dc236802b003e11ac012802900e6438438f87690eee1e3c4c7866b130a03d419c83a30daa031421d40f58056007c0128029035e06c436a80c5127d02ee07a80ab043a26b44cc87ef012202ec40789b508da119c235811907f21cdc31c81d112ce41dc332867b03fa0d9c4c789b1070208cca2b888a823302ec087c3eb136903d605d80f5015608744d689990fde0244407957708da11ac16f82ed05d2259c4be841f01123dec3d8871f0e72348c4d440f5815608744d689990fde024440789b500e60bb41378966817703d403982df017503d60558999043a26b43f780910fe226cc1b5957708da00ac00f846b004a00a471990e10e7a1d042c889af130a2414481890910da2054103897701ea263c13b897d05d21c9480383b512ba046436a40f5920a242440a839f293623ba05dc21d135a02ac4cc87ef01221fc44d9846d08ce11a418a8317067e0d2c3858073130a263c17682e9073e259c4be83f3200606840fe95ad04d502ae10e89ad1a8e00ac00f8025005202ac05d8201082a1fd404880f5062e0cfc039898f08be116437d81c903a604fc624895d021e1b52100c9b7017602ac10e89ad1a8e1f5c04887ff136608e4100834917d6151449f4201815626dc10e89ad0fae02443ff89b3098212e4100820512fa1b4c36082e705c6259c4bb83f309f22f5c4d88985046a241448088dd122e192437f8668840b02ac05d821d135a1f5c04882390ffe081211ccd470966007c1f383e5089a01d4a564201815626dc10e89ad0176080411c825988da11a435d86bd200226c211cc7d701221ffc260846d08d612e410290e1188632ba102cd4717e23392100c0ab136e08744d687d701221ffc25c874b01761304236846b12fa1b4c3608caf1eca32ac87080891bce53cc100824b09f21a3c30f89e0840326cc6a3846708d2259c100956b04620dbc1a1834f03fa115c5f583df039224fc42b83b112b902ee05d8d4681eb1fd471980910e6a1fa44d940ab9a8e02ac05dc2f701e902ae12c89b501560bd4235846901761ed429440bb936a02ac17a80bb12fa1fe44d9846908da400c4d8866d040a08e434a865e840b0224a4a40bb936a02ac17a87f9082a08744d68d4701762fac67240bb936a02ac17a87f9043a26b42268ce504b226d405582f50ff226cc10e84b3082a26b425f846901ee48fc07483231352166405d89671c6215cc4c282e71eae28cc1028045165103d607a8d4684b326d405582f50ff2087412c43239a8e0bfc0ec89f685eb087425f84b9087e17244d582f5136226dc4d685ab1a8e130425c86cd0d7a3f8429d85f9127e076477242f5887e26d412c83ed0cb509666ab89ac847f10fc6ab421d84b20c8c4d983cf043a0dac1b88365133224fc4c280cd017626a40748535135508764d989b70fa202441f98d47043a266417f81df10020dec4da87230e92240448b90b712fa104422b86b712ee2e941e583fe843b26cc4db87d101220fcc6a384c10846201c1f789011212237443d881507120e741d0898f062e1ddc11f898506ea519c10e82f5243108fe1d0898f0eee0e744db84c10056007c01284b900520ed41d986d512ee164c13b85b10da625f44d784f90d8e26c210ec9b307e611b4235874106ea2f5ca33871f12ee08741ac835305d608fc65443a1873e0e844c28bd712ed0e2620287d108620ba4175897d12ee09dc1c4898e879f096419189b307e60f3c3e487f30ff626d44cc872306d61d24484881507c2351c16f82fb05ea25dc4be83bb17590fce23684690cca19b484989b087c3096419189b3079e1fec4cc84c108da12e423483e107e6424c82d89b1047219b4368897d05d21afc7bb43f384b20c8c4d983cf0fe626d43fd89990e460dac3e486650e92240c43683eb0d6e25dc121843313090f8619189b304b20f3c3f989b507c226a41f983eb064626cc12c83cf0fe626d439187fb13320dac3e486650e92242440a846d08d61d0c83b898f0702) (ReplayFast.packedGroup 6 0x12ce1e491e306ee519a255c16502ce4d14745448b80ce37ba236c4eb07e511ae98485d288d313ac2024467855a190c976401f803e342222fc01f1a1d116e00f8b1088b3007c5ab4457803e2bb2221c01f14d110fe00f89468877007c40b4433803e57ba079c01f01e510c600f8684884b007c3bd4415803e321a208c01f111d101600f91208807007c97543ff803e1dd21fcc01f27110fce00f85ba87df007c81343ed803e1312016c01f00590faea648ee287cf1ef436b43e58dba3b821f1c5110c6230aa1f0d44309b610921efc55d1e350f5e510903487ab45e4459901328710f3e0b886a5066d0e868dc891286733dbc14442e3907249e2141c4ff1455091e16684ef012643b40118ab10d4a0a2c0268ffb225e56bc184877d03264ddc1234063803e474426384ef08fe11f43178063125e2bba137c28304de0ce41d082e30dd6134467886ef1a660f3c695834f237634b21e7c0650d760ed6268831587864f3a171c26f0672011426883cf003e0ce413782e305060e8418a83b51a56131c277915c876b13bc26883b4879f3e0469643b5a79e0e061c088b2862b01142688d25206a18a418a4381913e0e021d0c33907131b74698433985c62a2419c434f808a157c44285ff076a20b219cc2e307420a0c137834f06720e241e3c2a702b642fa1e1c02f008a11941e743898672132435d86eb005e011426884650712019414d90f5078609ac1e383cf916609241b243c789e23e6c869436591660d9444f874d28f109ae00f826b25d648aa1e1c6a50dde3b8c19b91bb1db90ed60b2851b00f642549d64389867200e4264802f008a13446df8db70f160a549e788b5116e220440e805d05360b0c87a934104960e1c09688eb06050ce601784d106720a9c1c48dbf275636e21c4c6bb0dd613441c48ec318c231741b74389a06a0e2451091270dde3b9a19cc6bb0dd60ed414d854b058643d4352802703da00741e183c71d86318462e83650dde3e6c19c43c7852a011481a8629165240c444980f7063a0be4255922a878736fc6dc9035112e1bbc45b8dc71f36308c6e043b58d761bac6db8eb318b63adc62b8365206a3e6c51143ad8ea6562a1d0c28304de0e841a786dd1b8a1bbc77583ad23763b942af85ff0763132c92b43ad9b8a00bc76483a398ee40d21d0c28304de0d3c36e86eb09a23b846388c7306de37121c4d0350c522784449824b202656c21c0d5fb28f10dfe2cd8f7523362f2443f437b82ba4d021bac96f11650dbe9e7836580ca00bc02284d108ca22d445988b72026227c40e901526da51e49d6805d046a102c0708251106221e442088e50c92184c43a93b50ab605e219ccec5066e3b2a141c33905c648541418ee8869f12bc171428385060b8c8e9833985c609bc36e8e9d0dde3a7c7cb91eb1d310be60229013113e313c64a947885eb1bac69742838dba0a0c17a82f905c50c469998b6e85f3485469842f59a3e0a0e14182e32922007c14184cb05c609bc2688e910dba1bbc74e8e9f095e36cca6d91bb09e23a642ea815d0b124e22141c2e304de0a0c17c86dd05e90be636e826f05c60a0c90a803109a24eac77042f5a42a3b22171c6f31a421bcc62a82f504de044c18886eb1d5a0b8c75186dd0dde3abc0b891ab0c6218ac43f84cb0a2605748278bed0b36029c3f988ce85c7022436e90351b6a0be417143118de60bd418b8ea31d1e4c8c75686e106210c8e2af936e862f27dc82743159652224c44b889f116e2a349d64313a1322cc217ac26f09a21bcc36e8eaf0dde05c443b84f11166227ca3c86a50c86521417a43119d5e04ae927812a85f3449c5108eaa85eb3aac179c7b519050b8e01784d11d5e37148128a0510322074239940d16b90a0e74b91b51d2109be693826f05c61aec16f82831d2600bc6328c6305e636ec26b804305ea3b3c17bc5eb22f22d8c45988b7020603ec809881d00f601f402e840b049a44aa17aca8905c50bce25782e285d7007c26493e32242158c2b0887f231a1444615428385060b8e3798ea48597156c4914283a42a09be36e8ed084d713ac8974265803e02c42a8425982764e52124c31106262042121c23d0cfe41fa11fc74323d908e60ae936b0aca0742119c097088508ae3758f70843b476c81a42198542000a103cf4d040302246f141d1803e02c401a812526aa068c90d8946838f4c2c1ea953c83431f3c3ea8a7e821f0a9c05340f58c7e18ec2f884c7231a21fc285859a819f1fc483940bb8cf641fa04fc01f2442531c3e1409188ca15548e4408f85160f441424073866e3e6c7a6402b8de63522014c295141d007e739801f135200a400f89a91a4601cc04784c109721fdc3fe89b7136a00ac04889b10d9a1af407a40918cf6196a015c073011e1ff408740298b8626ca00fc01f0e861ce4015401f803e02ec014801f08da11ac0d09077131e01cc04780bb013e39ac3c789b50f9212fc25980910ff20fe43fb899912ce033c1768283130906860d0865b038e19ec04841c7803e02ec01441a1803e26dc05d84c1097226c436680290d7a01cc047801f0176027c735878f136a024407ac0731a8e119c35b8ea103a225dc17e82a3043e26647c283b7130902ee03984c108ce12e43a98751188626c44db86bd1999024600f809f0122163c331823f135902464d9846708da41743328743003e)) (q (ReplayFast.packedGroup 6 0x3fc178806081fb22dc40e88b3113e22d484d85f30d7607f436080fd19f11b0690a85ab811200aa2a2c38109560f5490a85ba85e3092c0fa82d722124b6c57e841905e10f562a283d50b551af626484028b574854095854504de13447be85ab116e207445a909b226217cc2c4855b249e1b1a2d5c4d11efa22dc40e88b5213644c42f9924f014e54743608afb1bd515161378545242a012ca9186f3079f1bbc1e78f688a8b15142d58685a65e04aa2d5d24f1c39151690a84fb249e37f2255c38104de16ac25585450dba1a141c045458b9e32d436e804b002617cc6b98d1d29423afca9188b502ca365c898856b2b9e15146b245cf8dba3412255c26f0956173a34ac76d0299173eab9804b159e004c36e85f300961a547468ebf2a4605948838ff2898b1bcc6f244ab89a209bc26284c90c6a0ee427f86bd009612ac2f980131efa22d4898814d0daa1b9c8e980a70b9d1b56264932f13de029ca1d8e688957012ca9186dd09551af631a84c9077213fc268826f2aea17cc7be88b52262053495384c9265e27bc053943b1b4d131636e86bd098a012c009804b2aa639c4a3e952302ca4d147dd44c58dba17e426246bdaaea1b7435e43e184c60f82363c5f3014e1b04379814d0a0a376a360c6c12a3a37aa360c0372a3a551c6d346bd9c02528445b881d1166227c45a909b0be607f407ec6f301f91ad605396188d2b38948a181431d191a163428d9a8cef00c4a4e45c18de63db22dfc037028602c40fa92a9227200b425a808320c516ae1c0826f0b5616fc6cd80ad0b8116fe1378677070216ac2df86dd0d0b474c3798d548b7f1a142df80ad00551a162f981fd1ae61a14a504677870216ac65a45c5826a50ba26dc0ff09b516ae2d584c9095e14c22d5c26f0b561e04a7945ab8b5618d426885f923c213c22d5c7811d42022479f8b4a870309bc1c085ab0b8a19dc35a86bd145e1a5235ec26f0bf2134427888b30abe13ac8d386bc86a70d641a9819b21f91af62758cf90cce12dc91b46b584de17e426883810b56171427888b3113e19dc35a8a2f290a34fa35ac4ef0abe469c1378a2f1a6d1a5e27784048d2b33cc9b38d3e8d1313bc263866a8cef1aec2fc8b43116a22cc84d9013206a19dcaf88685916e2074459889f116a426c04482df01f9171613785ab0dba171233bccf31d7e3e340b286768cff442c68e4677a216342a2d5c38104de16ac3348677145e19fa33bc26f145e19a433b826f0afa1a242fc84d109e222cc44f8113290a374c64084ef0d091a3e27782ea8d13134478785f9106d1a161f180390996057428991ab168e116c315918d10fe4b1a33bc26f0cee19a4a87867f8096548c03b85f91d7e059c11c8e448cef09bc334950f04de19dca3d80888cf313ac2af90fb09960fe4351815d16aa3dd233bcdd31f2a22cc11c88a907a6368a339c7a71e0d19be277866d899619ae2af84048cd3132c333c6a507f116ae1c086dd04de554c2d58a2f1e26523c45990131f1a350472445ab84de554c51784d104de375c78985f909e222cc44f94850b563cba331c0390cb7132c1bd463f814e413a2dfc22f011116ae27690572a7513062608171085a000a219c34308650fa62af84ed07d90e0613783e9070216ac2df8a2f0096004c685936722f234fc45984eb0ad6404c44f90d1202a4f4430782ad0c8640422dfc38104de16ac1f485bf0b960b7c36e804b002617cc68e936722f229146cb88b5116605b42b59013113e40549e88235056e217c47087590c264e9c6b24613852a1e2c09a88e88b971bcca7a45c98dba35ca2e1c37522f117063798d52870309bc1f48381145e33ca1c0c26f0b560fa42e186f30b8213bc1c094a08b87170c11785c5945e350a2e1c6f30b8328bc69a45bf8dba350a2d5c3e90b5609ba2ddc6f31a9d16ae5178d3c8a8b14140a644bf8d4a13ac1f984be89573faca4788b3202612ac9b645378de63daa29ac46f164a118424e8a5e87d309bc29a853707d215122d0c78b007213248c1847f09fe187c86c814c87d3012ca50947d2286548c45988b7117605940b6816b2026227c40e884d202a51e43a68235145e16442d086e70b5600e42648e3f18724d0409680ff112a01841b388f707d11686517804b294222cca3e81652a46450c2d085ab8072132403b961902864d322d0c4d1113e4eb428d8e491c8a164e27582f9217648da2c8ce41268a3c3a2a2c26f0a6e14d42a2458fa0ae000a2c4c78b221d151651785448af3050c9a04573a0ae15a646280028a8b15a42b986dd294222dc40e88b3113e51e432188bb109a17cc2bc80ff290a018412585452af6374a2a2c099059a49542a2905e8af312bc6eb4573895e372a2b4c6dd0ac6508400294a11166227ca4288b524a21bcc6e48ef7293238fc098855b166604422b1c6f31df515160969415061114de1378537145e15122b0c4eb276643ea2a8c4050a870fcc2a145458096134423295231e4e1b7479584eb291e22cc44f82f9246e4eb43da86990a36183c9c645378a6e28bc13745438ace14ee8c685399856489448f45379ba212bc28c40fd808a00c45b0947900ba03f423a4535aaa609ba28cc6f31de913ee04484f98de6378225cc89f19e6462c25c44db8c1e2792262ce1f00963afca9184ab1fd51306214903e897f13ac621902d07d912e691b84eb1a7d) (q (ReplayFast.packedGroup 6 0x4aaa02dc6dd06fe08442428381034e170c02d86ef00e6134460e8c1f06de364a02dc4850702069c1bf86dd00260b7c10885c30e6600bc02285cd08aa180cabb87410f6a0cdc396880d098620643ae890d105a016c02e818501da425c07b824b058e0c0c01e8aaa8e8301cc2688c1518320dbc6c8473380e613445fb8bf306de35b2396c4eb1df9170e8b1807309a235cc1a7872c86ff0844009848507021b741bf8469ab4a01cc2688cff1a0a4f3c27588b30747227cafd93ea86ff01cc1bf84c70abe569403984691a090dfe3a18cf884231ccc1088315805e0e8a108c73300ca12141c081a700e6134410891bb1b1a170c18a421180e61b743a08d6f002601cc6cb8c0f05be12141c085cd0dde366422a860504220b0c1bf4741a3761cce0228013090a0e0403987330dba14d43a0474385be17345fc92bf1ae51d0616f85cd181e4afc6cb473b85be17346cf8c21257d1cce02280730a6a3402361c6c309151cc60398cf9237635ba396c6ef1ae91ca60b287c48e4f13b412f826706211c9621f81a28e47509c95f4717abaa23c21bfc4c70a26054c1bf401380261bcc0398d3500e6022481a8cf50b96449c5108d508e2314146f046ffa75634f2335d3ab1b2108ee7fb88ce802701cc00985ca82f31b747a8402b82f21d6447088408027004c039802b090a0e0403986f319ea34d42778045005e08ec6a784c70a6a19ac6a8423b808a01cc26885eb279e14d445a88b3116e3544898889f103a4fac8a490650c8634349f2855b047615ea009c0130de601cc26891bb0dde35441a781708df74ae461146e7909e16b2370c91b0f590ed63bb91f8802712141da81a700250ed603286bb00e61bcc69a83b51a9d189e581934080c713bc031862709411b563c7859e8d8f4a5481146c18b3e142ca1446b1813a04f465e46798f664632313d1d1217218d45688482823f025c08f45c18062189a2d5c4eb080a1a9419c454582aa2dca29bc5f304dd13ee001849d82aa391a190c6a5292508062f58df1279d071e26480970466047a02bc0352202442ca2d80b10aca4dac0ae904f099600d4a0481c30396034c0e3829f24364b5c016834300ad01ce03984cb02ba0c8402286f300e600d489d9101040213ec24e8de30a6b13447c0449d8de6080427d91bb0dd6127227dc5cd006a01cc89d860122c619e4750449d84021bcc2e6803500e644ec7a68ca51ee246ac1f1862b0dde21fc0b8860507610806039815d099644e437985cd006a01cc880913b093a536c36e95f11bce17542ef867904011276039803522761bcc24e91bb09f51276018849c89f700c41d18ef6893b503c27f8c7727e10c8689c84850939087e10f83210c6d13e633284a0898b057482784cb006a4d3224ec6eb07010f5e300867880e71bac26284f907ae01cc01a8485002613ec0a78f9127da0274264849d1bfe3e0c4f6801b026639ba045c29f03ea456c19c808b07d9131637584f907ae01cc24280130a6a2f6c26245358de63d3a27cc6eb09f11466129825689f313e427dc3d700e612140098fb509923e4429b44f98dd61214009814f006a1514242801307ae01cc27c857d0de6053c9a38f4e89f3069c03286dd07690f5e24283d709571bac00943d78dd601cc24283d700e646d429b4467a4a6497c57143d7a58a027429a43cf829e14721e1d40d10324fba141c4ad08cd01ce25584850cca004c0a7851d05060f5c1e786f309561214332801309a23d140d386650d4a0f0c377807302e10f0e03286bb11660f0c80994391ddd0a0e1eb8035090a1994009814f079e309425586f309a23d140a780351bb6323400d80971d7243ac72692db280e041c7a6802100060354099828289635024ac144678bd6141435843d7890a1994009814f079e12ac23386f31e9612c428c903507ae449c7b444b18d4a00c40258035053e456c89c91f505aa12c4377923723e205c440c88930f6244f430880b12415119e37984fb1e950f3e24286650026053c85f84ab034e13e41e786f3053e0cf435d866508ce150c032917923760f0c77b4543a7c613242a1446798f22f6423345518ab615422c9c4ff255d15463c59128879f13e425586f323760f3a2a1c4eb0aa113e62428665002612ac27c84c917b6134423286f3067a30a49e788b51166227ca428de320ca13ac6d2848b0d320fb49f1854289f31214332801317b613e2255c4850cca004c0a780350a8a12ac36e85c10de646d47a84563aa9244e2255c6dd090a19940098b23013a170424286650026053c85f8b23013a2f6c0d3829f0ac6000437984aa8a8b027495044ab9bce119e1b2917887ab11742608a4e85f3554c6b942f189da58ba10dc6f31aa103f62d586f319e9004e1378545070212ac1ea80fd0096004ca50952311663654809889f202a119ca3c4013870209bc25583d50a8a03f4009863500ee0284a5088b32026227c80a9479055a190c10d826305f21a4418495b30361086e268826f0a8a5284459889f275a03f4a3e8165070212ac1ea82f10de6086a178c4d1113e4eb428d85928027012c00984cd0096548caa98d11080635ba07ec38109560f5407e86f3242a354a07ec26f0a8a13447be838109560f5407e86f3242a33d20fecbc719ed03f61c084ab242a09bc1c084ab07aa151407e80a904de0e0425583d5116e207431a86f317de) (ReplayFast.packedGroup 6 0x74c0ef859e8bcb177c7a643eba84a16d21d3cb7115310e7e1f5839f074e581c76a45db83b657946de43eb87d61cbc76d43a78bd2176c769439f8bfa53242f28edc8447088c2f395188443088405c42ed874e0e7a174c2ed05d20b9c56d42ed95b20bb4579479f8f3e2f4c3f58ba88f3f1f943f187dd174d068654181a114aa294a0f1c1e32a6607aa04fc421013d0b6e0c882da825302c4a578128876702c409243a787660e9c51e43b394760ecc52043ab87562f545cf43ab8f3e0edc1d58b948f3f2e241d28b8c8b8f528ca3885c704890f6e1ed80b88f1b108420e86d28b9f1cfc83d43db8b9e360a092d4af02490f063da86031019039e3c680e707b62e3c1d38b9687771e7c1dd8b9307662ea21ddc3c107762e323cfcb5f16f60edc5b4478d88462e2c07343eba97a0faa3c0c04309c20db4412807c8ef7029c3048a1a8eeb05bca3e43af875e3e6a0bac0432a45005e0ba80168b5f029c30485af14b91dce82390bf027a029a3b5c4ff09651da6ab3857c8ecf3e248ed92b4873f2894513839f1451003600692b48ec705449dd476180a243ba3acc24b2b3d1d5e71f888d1b911d3e72b888d1bc91d368f58e208e9316f430547438b8e125a3a0d5671a05140e32a86d083ff04cc47f417582e61764806401788c600bc02180650bb23e6c80688b5116e05d40bb909b103a4fc423a836d0a06094412681ff002d07ce0b381f300d62c7a399c51115a11bd637a8f148e6317cc0988aa88e5b3d5c8a18e4e8e03085c1ad46ff89a6135c70446e580760cbc0a8810527b10ebe45a9131075d1b0e28385010e01194616b88cf25b648ac8a645d38bd24c821cbc5f1072d173e0998d148b87175c0ed8b1e8b77011436341db82de076a28cc04b0a3116a695b88d90b6d169e72192b71e3d03ce28f8a5b01e614ba29ac0b102764b62290c42f0bea06da28cd571256d12f6017851885c705cc17144ab8dca06ca238d1c7112911a6a8a8f6304a63bca1f0c33f069609c4ae543c38dd62b3a185c45b077d01ce05882df0be200fc151832f00e64a2c317939c84c311240fa82c128ee0c2ca7d960504c212f49484365a0ba561a141c6eb1e9d086e7a780891bc901ce1ca9357296100ae809923726da12ec78840138dba086c0098283005601cc2fc8ebf02ca059c33f421b8436170c14142f9816200b210dc01300e6173c009802b00e6172c0d3822f05f103f63778d9c80270a0c2e18365002603f490a80730056012ca91821a86cb004c90a80fd0506084437985ac81fb004c90a80fc869f057c1f042e5946e0b9452742c98a2621fc730939880c7131c01f8062858f144c22d8b128507121401581a7095507f648384552aee0c8c4429527030a1d7416394a30ca2404209cc5a90b4e04e2070c4bb250900ae0158013242a0382015c0730de607f401580e1090a09bc26891bb1aa213ac2af860104224344af6817083fb07f407ec07301f907f62e1802b80e616ec0fe834f2376038435d84d108ca45e445a88b32262426c809889f202a4db457393d10816148411a82c90a0a0a0c238848b0c4600aa164d1791166227c9e8864315ce146c809936d02ca40541568073099a01dc009873109d60b241f987bd0d4a50048f3840324150d3e0fe8073069e33fc0448d6c869f01cc0fe84d1002603840228535099a4f3c8da88b306ca35bc44f93eb0c861a94201834e83fb01cc0fe85bb237601cc070848504de13448bc88b32026227c9b693eb02ca190c37986e71aa107f600983c30c6a01cc2dd84d1279e22cc44f804527d622d4898853501c21214137801300e62984680906503fa33ba1e1c0732a0d07f62f584b903f90ebe2ec9588869f13bc5a040e1890a09bc03986dd069e0384234804b0b8635cca6d80312be20ebc84d83c327e1170e009848524c511a60398d051f2e0dd6ad28d9681c3004c234834f04c601cc36e848504de13442328d910bd613c445a88b32026227c2e191bb202a4db457393d1046a03841ba45c3802601cc1858d048973156c7cf446980e60e0636e837f8dd6366a1bac40b055a0b7c90c82b70d32218c245884286cb01cc1b2436f84c60c2a1b2d4db19f10d3e03985ca862b1bac681422d845a113c21a43058c0a032c83342c989d6174c26186d68423221419181650a3604e6794936c80271bac009405b813604e2009c07309a212140098381034e016c2be8c1104220b246c793cf060a366c1b28d5d1a050c1603983752b4a340a164c21100b612141c0801300e613442af86010dba366c6ae84eb1a0643441a788b3117e3672108c07300b63e5c6ca4139a47643bc93782d909de05f4011887c80b701cc268805b062a00c437f821100e6016c36e8d4309a2004c2428381062a04e4679834f0dde351209cc03117ce0b7c2e6809b0312529c27692bb02720b2400c9291275634f40a98304862b084402d8045090a0e0403984d108ca0c5403b836f1a7a0dfc6a193cf116a22cc25c90650d32122c685437f80e6016c1b78d3d062a0844242838109a211949e788b511664194809889f1a16405436193ea86df01cc02d8d37042212148b18380862b084402d8013090a0e0403995a519e50846039805b1f2e34fa02dc4850702004c108805b0dba0dbc18a846886df1b7418a807309a20dbca6d88bf0e76341a1b7c45523d6180468281530136)))) (q (q (ReplayFast.packedGroup 6 0x230c80981ff18b23a140b283b2891f15548c184ff025a055409e80b90f16160446186df20263a144468e16877312648048631230600e426483b90a160714053935f033a176c50041c5a99613a4604847b03890ee624c91830d1e18242a385d70772029cb0c87dc877312648c1868f06ae1b7c7f443578072302424a40cb86c6044c06581a90c6a498c1ab4121a90a147c45288ad02410d5e26483571f8217f407f89ef017210a4920435789920ee427f94850a3e22844529131115a27bc05c81211da608ae2aa85d72b25048607f85e30a91032e1b18113024208ac9c180cb1e2e373c28c942d1c85032e2dd8fc9199e334436f80cb1f8d08ae1158c7d1e2e31fc78e8045290a15542eb88a727ea20bc0a78bdb02ca373c24e928d0b4e3c8c05892af27c6145c092422b849e00bc0a78bdb0b76333c6688fc1093a38141ab85550bae02e436f878b1f8e4f8c11584ff0a2e4d5c2bd8129118607fc73a422ba55e511473a4129873204a2090c363022604842478f1704563a5426c94850bc6229446a8d412296390a247c12107c600e48d5851302ba18ac5a385bb0ab23f24668887f17da4b1ca1444718cae02e2090c1211e2e3c7474a94850a2a2282090c1210b7617f2090c5b70bae155412782910c1200e409084ff0a1e145c2388479091e03fc030881b22621f8a28ad131118a1452247c66514e22d3c5bb868d00d62f3c58a81350172127c5c88329018210c6218826888e3132480486df091e11c498b8fc9199e33447e3918d09de463c3d883ff0d9a19ec40241219856460c3458b2f143601ac0908ade8b6f3f0498b8ed286c716dc089836324ba360a1b1cc07180612642aa85d70dbe36241b184e727fe224432784070a3633f402090f10d9a138415687a924e91f6e83680d28b6f1f8431a87db0226300c6038d7709b2521428f88a1114a498c89888d51b0615542eb85b702ca2f1c05c878b097215ec68a84ff26324a123f0c1130fc235da3f1c6b30af51f8602286c71a751f6e08980a91a521f6c31a92630c12178c4988a710d56360c65b8d768fbb06742ed8a068fb7044c6948d77262e34ea360c6df1c2d151e36f8fda8a2b415c05c4471a30615c430485d7266a11c45d8448f82de415ca6b80b888e3147c702422b8a3e3c5a0e2d19d07d904860968135104242fa08fc2911a75044e08f811308e208aa016c4e717421b4c36881c5091e048401644bba31e2b5222bc167230d0b3e8049183187a185496041bf84fa09dc2a383ec8227047c23881710226004c7ac84bb037e378c83a81c11e9a135c0098f59194a1734273803127563da401a814f0c0a132c1678ef721721b0421cc5150a1a115a167c043206a18a4449838b202603dc6279601055a43c435082028383004c7ac84990072132423e868f20e906fe03b809709d20144103905f271e43044488c9f0992126401c81c1037e11fc61e9299059e10e23e9c2ad21e11b06a6993968d1f126432784e71616309a089c11f097611c40b88eab02261a3c7a6926b040d1a3e009925d1eb1044e7558f690446044c6f184d7014e010c8a18e552c323d3450184f08227044c03b8207092a004c7ac4495899213a424c91832012014424a864d16fe08fc1ff84f50ca6438c21c86090a56203c82b81aa89773544238c6f3023f1f4c08f8fad08e212ec6c281570996475c8668f60897711c47d683171b0911c67d680891c263d847eb847126a63f82238cf611f5a02247098fd71b0a11c425d864f219a3c7c7d684bb09ce00c466c8cd71f122274411836d2472092c07b93d7029e1a948af913923ea1b3480b82d1096a12c491544bb9f8604dc78f92df287111c67d680891c263b548be8fd6823f1f4c7b08fe3023e3614238921719b2335c065c1570c0a0f8c26393e305d6032c360919a88e336147b092170c7e336466b868e823f1f4c7f18d8508e2047c78f81a98992282208fcf61242e3f5c0178f61049e12740d4878b023e384c02184bb09320db47e1881b103213743529131113e00ac74094c102661f6625c934b0b0112ee7eb849d0352336466b9009230618ac25d812d02664d5c9688e8089773f5c7b0849d03521e2c80486a5230613fc318862b023e384c66c8cd7029e4d5c3d884bb1f86193c27386cc897700bc12791f106da2c3c25d881b1e8613cc89894c10b01047e264811e88e33f5c7b08ed520ae06a43c58429026a1f6c78f84710fb2485a238cfd71daa3d8421481350fb63c7c017824f1c2611c41b647db899218d41dc84ff0bde03fca7647d9a1c63f0c0228135085211c495a47d789921f560538f328fa73d843768fde8fa3139c3e7c0cb08091f3641783188f5b13248b586a523ea07d414f8f430eee1c243d645d382de3e1c98185d28f97004c7a3467f82ca05cc33f408189c605cc9e388d901011ee644688d9278d0e9e54b83a68ea3054cb0080b30a1a2d6406d434794262f841a345cf89764e122d5c4030b55091ea13824686971d442e7405ba45e016a11fc755047d0ce62618338846f0d2c11b42e189ca0b8237fc4d10dfd02de2b380b6803f1d1400f47ad807e3de2395c03b0e551e9e2638ca6806700cc817472fa9962baa23dc49908f50c660328318846f0d5411b45258bd62aa21abc6ff1f861384702434785ce28d205bc0b70a4909c61a3835704e117f61378ecc8bd3) (q (ReplayFast.packedGroup 6 0x353469081ab82ea33d208fc16f201900b6016802b02e2044c038808919ea47f408f956f1a19047e01880131a962fbc26986050282432484d903502fe34d2038c02b1a9900b60158d4d011233d454f8d4e80571bcc016802b023e12c40389433035508ee27780510c9e48cc24b86cf084253da0d5cec10c7e132c05c85451cda04bc0ae91391d4213bc11d88cf05ae1a943c6819f245657841a281ab04d20ba22a2c56509961a5c72540718de600ac258811f005a044c7d9869d099637ec021815722723c2c36f8fb10fa201c2258c6f3096106960ac86050f3211340f39147101610840d244b1823e12c229aca2914de2842247c6050aca4d5488581c903864a643ae8534823f1bcc08f4347802633ea08fc02b091e27dc08f904f0a89047e24789f70056047c8278d8a823f123c4fb802b0226047c1a384cb10c10d1e089848f068e118c68a8d290062010c7c38cbf104e1aac9b24347822600ac247811f221602240fa85650076051c9aa8724823f27dc827808913ee118c08f8347033a176c4fe82ab0f32283435687151a290d1e08f808913ee34a40b7859321d20d1c07593a4868f068c5258bdf068d164e05c82ab085228a490189fc868f10741a3448f8056123c8668f2502a630cc6c5448f811200ac24790cd1b9e4cac2a2454789b24c3a2a2c08919f9123e0158113091e132c0ab9139099615143e886df219a3c8a2a2d0cd1e2e146402b8e42891f044c270802b0c0a123c8fe9373180e300c01886df1b1242e40a9803b2192426c23984ff0b3a466c7ba87950f1e21fc38f8751258e02cc8a381e70a5e49ec3c691dc891f00ac0168089091e1256251826d08c211a45928b3e891f123c9958cfc891f4cac4f38d8687d714148969194856739c425c8f84812315542ec84d30d4a43c432784e7055a1b3462787a900820faa015c6f3005500ce273944c805700ac016803301220acc9278e4a8567024401680330056044c785848f05663b0498b8fa71c960cb635282d721e10c163278305092d0ace7258137812e006c32892db0032501a048c02d00663eac0158113012204dc76080a70a8904de089802d005600cc0488dfb1f56010c2aa848f026e175c7259599053e37ec2708cc5198e457c352864f09ce0ab416a86cd00fa1ea441588d50b7216d40b2935d0a3639b424b8b9b027a00841968124826f37ec7d5804309c215547d38465026e3ec48af82ad2ac201f2048c48f1bf63c2c12786df1f621a94017809121e20ab43c040919e1637ec02180718d8e3e9a019c0330112044c01580711c22024415682b322be3f6a038d0cd1e3900ce044802b022600cc4fb8071092a36f42a2d2a902b6050c05c85db29ad125604490cd1b9d01c601989f7022600ac24a8037053e01c425b915b055a024224ac9f70112118c02184950ece3a5224ac4e100ca15547c383b302de209c05c887505422e640ce86af13f900ce08980890066125470c80310aaa14142eb93e10f061e2c58380b8892b00cc089802b0062155404885050bae0ab49df812d0ac5122623187cd25190246021803109c20242090c78b0a89024603e87812232209a019c113011200ac0488e191b9e093c14886c1092a151c32784e70112373c31480310aaa1a9436684890172055422685050bae00cc9f0831d0f060482244c0890912373a2a3c0891b9e381428ad5632069024601580910172044c5cc85151c864b7c446451580861d9a048c1130a2a138436f809109123c8c02186a521e20ab496f807c81231e2c24480908a8b14142eb93e08123024478b451588d22c944f044898a0a11dc914822a8123012c03284d9232a0244969871a87e32c9452f402b8de600aa09bc7cd22d900ae1f881130962022467e8d831aee00c409b8d3b005634a40b7848929ae2022015cd832986360c021806520261b7ca4692b71b121a640158d14896300b46b543f18de60fc224ac6ed1c29123e3768fae87e354e4016811307e235ac2318d832986360c2aa8cfd0086138403290130dbe21cc03e8d890d321f4a1f8c02d011235aa016c6f300590c969318d38841f101c19241eb96fe359c91941d5a6aa12c20e9d33b041d071e0a790be819718140ac844d032e4e6c59b81ea805b032c01681c70dda53e47f39539091e498c2a284c919ba336c92783f1053e44e40ea915f0f5a411c0e986cb1015123e2738545249e0fc6264829f03ea10143b9833883ab132414f913903aa411a182d08d0fb6036a0e3c02d0196044c23486ed29f23f9ca9c81c71c2a0c14270857d005e3f6424e80b906da095c40d817322623a0c110c5930455065e3028799164d04861fa81971ba900b606581130442048437694f9005a144c76b85e30256182476b80ff19ba336c13684690ef62a4c028906d017a031c2878517178a2b7c38f905725962872016ced701fe048401c84c91856460c30f812b08d215f40308291005e206c24488511c2a082c0f6920905ae1a94016828a87730ffc59d430ba3a230ac317887f007213240ae8b47258e0c2a090c4a1230613fc3768ed702423f121d9c16f29ad0d8e40386c924650886065953883ff0fc411040cb82260d8c26480cb093240248c183b90d1e07fc0ab850b0dbe338c6708fe90c0a11ec36a918c83ff12648c184ff201218c43158bdb0a8e123c36086df19c6338424e80b90456) (ReplayFast.packedGroup 6 0x2e6472740d584de0d5ca7f4071809200b402384c9002a00ac0b881131d4e3d7c2ee860901fe01c47aa835701aa39440b481312aa20ef44238469226227bc2b440d580a2327401c8397028602c485f80d518564abc8f1861907a20ccc12a40d59ec613a47af84c901aa3e8c77982cf04da11a43128479169d0356001878b026a0ee458b40718aaa17749fa948502d22284728913129d1012601680150c7e00540158113009203540388ea881ab00ac00a8049008e00b408980d5024216bc37584991bc9048600a8609022600ac016804700920354090822302de029c5039619033904861118609014e297437584991d5903560098ddd04de323c649800f00062e643964049802a00b401581131936325c7538f5f1bbe17742aa800f017218245cc8e51033a1f7409881f311fe1adc9e44047822600ac0168015009205c406a81210bbe134c02381371e9606ac02884e901fe13c445988bb115221340db8e4d02d2452caad91c10372146c3d4812f08462dfc24b800309461a043cc8806836f13a402884cb0aca0fb401a932d05020be20d5c049005604dc7a58113002a03542ef81e0826f044c015802d002a012406a812101120c5c0384117822e04bc20441218bbe3a8c75480891b6a132c48988b502ba426c81a91391d1d03567538f490112377c048c0311bed01fe097847080e3179c0484047808e1f2c13780131f2a3d5c45a84cb213640d40ae8120808f3d247af8089008e157411c8e5080930054016802b022601240448f4909a63a8c9e788b5117644c442688c52aa2000c5cc8e4c8093044c015802d002a012403895350eea376a038cea31b6a118c0d540499d4e3d246ef8c971936003c05c81dd04f1011e7538f5526d2377a007c4e10bba1554462804711861a6c007404782de155446281351186233480988a9001e213497e804700fe16e434f81b700924e7c2069266802b00b4015839702e2044c00a807101aa2f6c09b8d5f1a82164c26985df09e222cc809888d05d104de09b803909921f4427384d3194237842ef804309e222cc809888d18b201f47298165055a04f4058933729b2130c2b686d10da643c432a86590cba41dc92992dc826f084c9c186dd026d084e26980131eae37742ef84f11166404c4468d411c9d04de09b8f6c81ab044c015802d02e20054038821301aa1264119d18309fe08cc1d740d5802a0354a7942338f1613ea06ac01504262f6c37584e71f3622cc80988b5226200e426983970e9e37946548773027a010c62c807d02ca0ab499b94d90986035436886d3020a041c32a86590cba0d6a10cc4990d1e460a109c015038f17642698013279e22d489881c70466006c00184b91c9d071e26993cf1166404c45a91310026176401c84c91bba223462c8e4f02ca053ca6c877301aa03dc5b1802f024344e477840d581620354aec84ff07a208ac0014071822600ac0b8802d002a048403881c71e96179434e81e189a6376c27888b32026223462c94fd1c99071e00a812100e2005404484d30b4600c445a88b3116e426c809881d206a4fc423a84ff0c3e071c01b829f21b6092c1b68de102ae299a0e3cef50eae181418f407189a61764a9a80f5012e43040b2814f006a01b410c801b1c9a12e409988c300e21f1207acddb1f36010c45988b7202620740a78035111a31646278e4d02ca0ab498680f7247200bc07a41ab80ca14147cd83af116a1ab49da4121802a04843e58089002637747ab85df201a05cc02b8e4e824354d43e540f58ac63bba038c69b026e3d4200ac0711646071c15080710352025c6ef80710006132464e8397002a3d7c302815702423d543e88f6502ee0f8c24c847b2012167c315878f01e905de36c8f62824314646a08e50802b3bcc017829503563d5400a84992012460c30f84ff0d1e048434d8f64802b1554779802f052a010c2708c9719363d8c234862520661e0412b8cc3103620644118177002a07bc0f89131063222bc15b822b0d3e1b0c42f41aba90a146461f88a11ca203dc89883c9032f13fc11541218f16047e86c822a819700bc12b40719e9202246ef80711e9200c4001811f1ebe413c7a480310006047c7af84cb0112377c0a78035019644e47a480891bbe010c0188003023e3d7c7798495206a1f44449848f20264adc728411f8aaa0482065cf5507d614647af80571ca101c6021803100e22064449903508e63bcc27f8ae880e3404c95b8278805b00ac089807109a600b469085e70026352c06585451a91032e04481aa8123047c6f0402d80e2044c016802b02e216dc048808909623522048c5df17de11342698397014633d406584f11a9e22cc45b9013103a3164446815102ca343404881e1016240ac07b8ccb04260182065c19727361ce43cc844d0c0a202c20d81590146069406581e7228e525c1ca932d0eba14343e3928f230a2f1483b45b780e200ac2d3c0131a95164e36e8de685d31b7472c402d805605c4089802d1a9a0ba46a48d210bce004c6a584d30a8b13c445990131f0e33d4258c6eb0b96438c6a942e985d218146a68003072e35245f784b1052a2c6469a44b18026352c30285df0dd6354c353849916d90ba66a682e91a9e35240098d4b0122438c2e540918026352c2698cf5279e22cc80988a90122172a174d4f11a9909a63758f6a805b00ac0898089005a))) (q (ReplayFast.packedGroup 6 0x26416c8243094246248c1907f25821a8436842438132495416683ad04860664393830926ee114426d42b380260bdc68983630ab6004c16684ef005e04440b2809500820acc1988d5a822303fc0da88471092494440e8be902210dd61378537267e004c16684ef1af6064c2b5809520c6573c020812d1ab60cc401783628663204c8fd88c911b50c1e13783970b4a0c1c12184d30026344c9e791932aa1090e16683ad09de026492a8f07009a067c33a84210f1a0c2436786a30d42090c29c430789a609bc0098307279e22d489888c521aa356a183c0992c310bde09681311a26132404c90528567008cace40c7818e48bc15984af06e90ace2578d7f0bb20acc68e82f71aca12e443488c285ef026c22482c1060d0ace04d927e854752ec04940c7872e003e391805a800304842b88397001e031c15984d70086004c1dc8001183635fc17b8d430bd645e445a88b32262404c03d816507d6365c8328d1d0ab612e46b2844905460cbc0a894cf06621e0c3c886030af6079c27f93252bd218dc67443eb9836223468e8073250a35940cb931885ef306402184d7005e0bda107c3eb041d0ee6063800f0772004c02184d7072e4854375840d17fe35f469c8d7b005e17ac8bc8b63116603dc809803d189e01ec44682ad02ca344c94292730ade42cc9ab440d8086135c273820f182636542be85eb22f200f401788b316c6404c07b8c4f00f6223415681651a364a1493984c30ade140c9ab43e78dde3602107c4e70932124410743b98026010c26b80c7001e0e5c37583e707d645e437788b31b02404c1dc43eb89d61264613864f0922149c29184070d9a405c3dd8ffb231a1a4a1f3c04309ae45e445986ef202636741dccc4f075f01ec15681650df50ace159812086630544a6782a3065e580c3bb879d0e121c1c28b95870661083e24c9019041d0e8690a8dcc863f092c9bd40c7801e0284159831f1a62004c6bf91430086135c68e86eb1b36126405880ff102651f4a9189e3005e05946cb8d43220a031c628431f8566003c18f826f002648547ce8d3886c7485469c431f801e0acc1cb831f17ca1bac69790190dde34ca18fc04309ae0e5c37592150dde204c017857d17ce40646a24319a1aa358a185d1eb1c1d0ace0078d05002633ec3758740801f4a94007855b072e0c2c8a18319078e0acc75e4319a28609bc15885eb22f222d489884b90dd60f1c75d430b807213241858dc50026383437583c71c4a37d41e6849901fe375c8c1829505364d040638a9486170e5c185826f0562238a185c3970be604c4009830b185a0f1c6f686eb0972382c466884d2382150c704430b826217cc1cb82b10dd60f1c6f984b9119a21348e086ef1c460be68f58e26801f0e5c140892300260be473d8c471b52310462283c71cbe1bac0078e790a8639da17cc92305f21bac1858e8d265e3e74724430baace0b0c8af8f9d0af90be66d795670dd636b2007c1350ba6003a158c499201218ac8c184c9184e1a3c236823e850300e49a1411b853643d4313811b0809048636e82f905620484140809d061639c418b8f85052a04cc14d814f13d10c5e04e95168617027409e93d2856704cc3c585eb07410a0617c83cf02430be425782b1005e04841408ec882431bac090826f2ace3b1a090c2f9095e0ac47ce80131bf2559c09042b185f212bc18b82b105660c64185810b0b4a4854748947d02ca164218cc30b242a39048a18e9085673b2470082b30ad64ff4a3e431785620c6418f9215062d0c7e90a956723d61bd42be4319a58a3c4a18bc0131e110ac625782b106320c7c18580432a460c5a18fd2151e1d0c667dd8ec90eea380218bd2151d210c2e90a8dca85673b2470091431ce10ac625782b105660b8e09e851c85670a6c90a90f50a3a372c7878e41070e04b426b804305c50ac604e8f131f7638041588cbd0d621764159812d13e239c217cc6dd1ae60ba60098d690dd6559c6b842cf8c9e1d0c36741eb858207aa140d2711c0109e63e4802c84ab103c20994748473004c6bc422389ca0fca10bc513270d084e26893d48093004c02441e38c02078a106c4d51bcd07ce21d81e4838b004c7d441b7a7d20f9a0d5c217211a49ea024cddd09ae01220b4c4d709a6340209bd3e915e904863758dfe822f113400140e38aa2393a06ac6dd1eb501fe3c584650ab6122c43988a111861f62038c6a5216a44ca024c01327563d5a023cddf02e63942016c02d008e00e426480150056044c024807100fe03540908049022600ac0168015008e01c40b8807f01aa0e5c27494cb00a200e4827815d0a2646ac5a3830b092e49b430a863b26721d145f680d72b0e036c5b380e3015e40141b140d581aa177c00984d309e222ec42688b3115222d44289251007235040ae851323564dac9318e4f0c3e0a34778855d02d24704aad86dd041a045a06ac039099209bc37581211d5901fe01c84c91d4e035403f812187c612648c1850b038901fe75380d509d2178c6a08e5102d23a9c07f8c9d00720e5c289830b08d201fc1de40d59eaa4c5c9318ef280e301240168047099200540158171022601c4269822301aa04841ab81371ed603fc27888b71176207442684df1dea27bc00185bf1ca604bc8e0413789a63df445a91310ae5048600984d31eae4f3c45a88bb2262213446295510006) (q (ReplayFast.packedGroup 6 0x2bc0f0420389960fe435084e702ae503c30090b10406110c291832284d300540318d4882f3018c00a817883c33d342f281e0838b131c16340d58026035200ac063002a07143528ca304d5071600980d524ba53ca08dc4c922720a7ca8d4015802a018c000811b04d2004c7ab83970561005603181c5002a169c13e826a84c3131c4488c27093200643aa847d22d21a3a109c1592179071603180011a9d046e03180011abd02be273866c80d7026c130891880c70004031806b015e046c19281c48237132408d8213002612bc703411b8992084c009811b0dd63f2a08dc4c91f2209bc009932f1f3a3c62057c00100c601ac08d80af064b132c109c15d0c4d046e1cb92a50235071e23681110661046e10784c909ce0a6c161854b0d4a046c90a840521ea07ec13a877f078e4d5c29c920b0c762d9c3a28b7880d7018c25780630002071c0358a89038901ae331806a838f018c0008213038d0ba60b393052691071e54481c6848300d404e929c8427198c1e18499221a090436e8212848313247c883e48427387c7ce8f2a82eb131c34b40afaace1bac7da40638002084c1748175048202bc1cb832504de004c5ff80631a7200bc2fc8013098e1a246bd84d31f2a204c459804111521a5c2a994b8864b43bc00c809b05b21c8c26384a108fa11fc288850b20fe45fc8c786eb182502be1cb8689059a1d84277805121c6532c91986eb015d0b2626380f58aca1a5a057c513007a059407a8d951a5e03fc7ca88bb109a06d409692f5168e02bc0588bc505922d9c569833301ad09060098d7921c6061a0bac397048205d4196826f002633ec938802f06490cb612091630dfe0d1c159c0131af6177c48988b32026496444681652216344a0bac39704820acc107827d0dd6340c6ca81751a5d0ace1cb824104fa083ca1686eb0507340c07a8d1b190a365213ec4c71961090611c820f030f1bac6c741838c0a1154028947f0306061c3ae9298842700542e4420193ea533ca21862d0f25071e36e8fb6822b0d54a8840f58bbe3652071c6eb1af9031e87d87a6810f49c47704015802a01ee00986dd1afd01ae00986dd1f9900560008cb50dba1bac92e8d9a80172b7491c4005898e144c36240018002005400286ef02e253ac1354005801600043e58001001600542d380131eb6004c0358e4f0ab613542f593cf116a22ec8989251109a2f6c1378131000a22542bf8115074a163a035c01b04de135400994991eb2155482b8003255e04d41004015801600043e5800100160054109801300d637740219179116a22cc898901300f6059482b8003268a038a035c0131bba3d640219523038e09ba00ac0010b4e002e0358087065a000400a8282800b0014005881280d700540354087802a00046ed804309ae45e445a88b3116e4944809881d00f605946a480c71d460de497e8086818f000400a8ddb22f2010c26b88b3202601ac6a4807b02ca03d47a680c70c9e1b9a063c0010505021e7a693451c9901ae0008ea0802b000400a82410992031c135845f29de0144a6583970222526413e8bc50a724d5c38f874520364b6c043905725b6482c3528287248e01acac3427d818e0904264827d05650cc61df86370a2e12ec9ab42b3a036031a13ec3850d2d09061209235018d09060638051150a09aa0c0c73d2351031ea798499187a19345bf84e90ae20e5c0638181048213248049183047e0ffc1f984992306143c61e90090cf62dfc304852b06ae00b4660879e848353cc0638499015209ac0c08240818f031ca794233889a43841fb40c789322dfc61e86530c9a13a4a65839704d6062429385230b5a180c86b80c706e64d5c1a587a107fd07069ab87b30f4106062b881c0802b00041cb82b3002a060437582b11bc9060615983970466060415886eb1d5a450c72b4181830208ce1598397056209ac02184d729ce45e44599013075e01f200ac0010b26000400a81810dba3abc8a18e58838317cc43b41818d6a0aca00ac0010b260004159818129e6126480491830c5613fc00a84e5092213241cb83f326ad005636e8e591ee62234413913114f200520c0c00105661dcc0c094f3093208cc0e04181827a13248b0827d03010ace05182b30b950c663778165109e05c2159c2b309ce0e5c6a88bef19ea135c02185eb22f222cc809807d055a53c424c8c270c9e101c52e85bd0dad0ace2d2826b8dde00b2106c4d70419090e14d826b21e907ae264811a80031b740004121816200f496593570a9904462879324818f00f424c848108fa4c9433c87a080df019c65b40018242000406382430566586c08885f301fe0dfc2ba84c90072026403782a7218204b40b281b5108e44d489888b90dd63df446d8fa08223586c2f9849916fe12bc28d80ff03d6365c088931118a2359427f92ad0299044617b85f31a8600bcada81650326044468e42f7825a04c48db8d1c83d7134c7cd88b3115207aa159c2430002004cb0e42438242000406382cd0486438c02892331e0e059415982f706321bac2f985711a3608549ac41118ab6044218cc193060f1bac6ca42f785660b34919816500a23c1c871857109a63df445d884d05ee1bac10a91be85ef134c7838f7d116a44c446286eb06310ace0288f0721c60bd2121c12100020b3427780c70ae20e5c1378537060e0dd415984c91416) (ReplayFast.packedGroup 6 0x21c2ca87ce810f13d447e87b509d646b440284530e72463c2e34049801e004c00091fd072e012400f407b89d6148c32791d4809322140c286050ac21ed448384eb19d6054c25b824524a64f6a00fc00f0b95004e024801f001e0004018808900263aa49388de08027004c135405b806a050ca1d806d096a0742009c089002600c4237805b00f617cc05780c91bba379c04386eb0436193c06240af811200c47a284d70e62369203dc0891229016e35d805a8093003c135800f0092007c00080131eae4bfc6f086eb0dba3dac7b6864f0632005a024c07b001e0004018846f00924eaa03dc00f000200c402d8f450112129c26b87110bd64f8437787830f1605c408b91ac80b70224018820d2755012626b84d3040d007e00785ad001e0004018808904f2012400786dd09ca35543da86a50dd643746a9401588de118425183f0801f00542578015001e00041cb801f00b601ec00980ad1af635fc10a867680f70e5c000800f002a007c02d839700f6559c183867716422c9203dc0ad0062118c6cb86771f2a18a445a88b31a86426cad38473298a13fc3978d1c80b701ec1378153013602bc02d8381059a43bc16c926f004201341d691dc80b700c455984751126227c18386dd00b652146bf40af8e460dbc05786dd1afe14546a140af8dba365a03dc07b015e48bc17a40af815e51643978d2d0bbe13fc2698abe815f014436e80af1a62060c377873a80f7489c04d82f5006201eca2c8d2d023a3fd203dc0510dba01ec057c2cd21de08ea03dd22f1a61007e00a80af003e01ec00980ad242a35fa03dc015072e007c12d800f2956038a00fc01f047201ea00fc015001e52ac0578001003e0a64ada8165015a1bac0b481e123d603f200fc0152b6a0664a65800f295602bc000839702f2007c0af82c109da157cace8405004e00740fc8311065211142a6859507f5007e056815f00a2532c6a186290dde367c2ff879908964f0c1fb83fb0a1a17e407f80cd01820ca4068801f158905e600a95b502ca02bc00080ad02d220f487a41699a86359468e9035025e226489a85f92379038e16082972a0607d4a1f95b4815f005400780e304de02bc0f082f481c7157c04d90cb031251fc300944f02a6037c27b92bb01da079c84b80190bee036a06fc09b294d02be03d947f0711021e27584e51c19005600a829b002a4dac00740638996055c858940f0c02157c27590fb0886080c0eb4015802a0c5436e8d050026559c67d40158002003c00a80630dd60a0ca7e801680c700540b4800f0dba0acc00780012ace365c33f801789ae40345c0806324b1005600a83150026005467d86dd2ace341200ac017000200c4375801524e234ba00ac001002e1b7400a9215006249c46984017801e1b741cb8017062a341430081fd0dde341a00bc6dd0dd6005c04392151b35021e00b8001001e1b741cb84d70026180490a8297183635fc2729599015e0ab454d8153096e10e47ba4017800200c426b86eb0dba003c00a8d9b164a11d437788931b3a404c92d8884802b010c26b8065002600c423180150c5240d44f0838b1126093412890130492496462780df08160adc42f883117fa559c60c40159a86559c69c400f801e12bc0438017002a1aec000846f01c605e40c386232b1e1c3a0c3c031215e1bac71141798dde1bac17c40e3802600c407195671c1242bc31483a081c7559c00986ef061503167c491db030e0314a37408780022a7c00bc015001e000400b8086818b0104a1240878026381c2738031006a4fcc6df80871c3619dc7ca85e70dd6187c31488b5116e38746e8909b103a098c32782a508e629ec11384ff092e18245a380c501fe41c2043c6ef0e99005e90a8017010d032626b8031268a05945c0925901ee209c7c783c8810f1bac009808701921da478c40c989ae18a481a838b1126225c80988b72b75021e13795671dbd005e04e8f91258a053c00b803108ea135c0099035164a3c6487982ad015d005e26b8031112e426c45b8a592191005600a800f0002005c0bc80870dd63892043d3f31b8a021c6eb80c9026a56146fa40c980621492043d3f31b8a00d42f98031206a226444b9037116e3df425385891bea0a9c0ad807527721cc46d7401780022a7c00ac001001e4fccaba80310dba021a007c001002a0e5c00b80e3001e09a4163876101910b1e00980311af642bc10ac62906c50326b0784ef0062014432784970a3603240c3c0312a510326a548d2c801f004c166803108de003c6058d2b1af23634a0d805124665274375861f0192363c131864f04760d8487886910d9e0b6c351875d0f85038e163801301c6061c1638d5d059a48cc0c980310a4a1bac10a42c783c208e600991eb07cd078627782cd00a20b3c9194187802613bc1668d7900a248cc1678186802f0054000823903c2005c134c0310dd6365485792151649005e009956719f62ff45fd8d7b002e0d8a11cc015047247ac37786eb1b3908e60f08013002a00040189567280633ea0f0c01504721bacab38d8e82f313547a240af808601f49b1804300622ee403e80638a825504413401580f6000400a80310dba364403184a72c1a51fc69882f72141018e7a28d90802b000431e80310dba19aa000c06304d602bc00a806302f200047a5866f04d102be00a80630f9605e413480011e96))))) (q (q (q (ReplayFast.packedGroup 6 0x142e13684690946029c50c450393f6498227dc295094614fa278c04309e1135e26b83c889e32e8c94644df83ea454ca408228843b0874a3744db8dbe080a26bc14b2c260204271804309ae134c99192591746081a26bc0ff0102089401795f909a705940b3910b0871052e005814b065a4fcc36f83e482970f24005c00b0295072e1278238829710ec54480478dbe0d2a00ad1390499002e00a800b09963e440ab8047001e134c8b1942d24ba071c18a81051e0600b2023c6df00864dac146904f09963e441ee869b09aa0fac23184d706ae32fc17a8057221605fc0e5814b008d135e2658f9126d60a340ab90b10f0644e402344d5a2c650b492e835705ea146413444d386e6433489c81a4808f09141f5869b1bd10006000804683ff00040ff43db80020f6a234c00108d1134600094c08233000408c44bb800229b2258c00111e5125e000935c892b0004926449180023f92247c00119b5122e0008c4a8913000466a40b9800202e223dc001180511e60008c0088e300046c4446b8002301222cc001199d112e0008ed8888b000467044438002319a21fc00118d510ee0008d288873000468a441b8002362a207c00119cd10360008ce287ff000463643f3800230c21f8c0010df90fae0008f4887cf00047b243e580023d7a1eec00119390f260008d828787000466943b980023f621d7c0011fb90e960008fd6874300046c2439b80023f8a1c5c0011da90e260008fa6870b00047d5438180023eb21bfc0011f650de60008fae86eb00047604373800237ea1b7c001198d0d960008fb086c700047f0436180023f6a1adc0011fd10d5e0008f6086970004753434780023a0a198c0011db50cb60008ed2863300047364315800236aa188c0011d090c2e0008e42860f0004624430180023a0217cc0011cfd0bde0008e7485eb000472842db80023d8a167c0011fbd0b1e0008ed6856f000466e42b380023f1a14bc0011f850a2e0008f16850700047e2426f800235da135c0011f8109a60008f5484b70004668425180023f22126c0011e1509260008f1e848b0004779423b80023c9211cc0011d29089e0008f1c844b000469d421b80023c8a10ac00118f908360008c7e840f00046b5420380023532100c0011b0d07f60008c0683ef000470b41d1800236f20e3c0011c2507160008e14834b00046e741a38002384209cc001185d04160008e048103000467e401f80023862007c0011bbd002e0008015180e33f40328043003e028c0078d850d3602040058d3b264635ac2318cbf1a2a05fc8858d7709364cec28f854702722ec2040c0010baa18140e58d8b22161ee468a400b8002054c6018c07001635ac8d5919720cd003e0008c03180e020469d8263040200046038c030076098c832860102a60a5c0fa800f23b20894b0086330c5a0cac8ce871f29a22a6c8f992e10efa2e7421d87a0810300048b18d6b0c02054c005c0010062010c27190350db6224c44e8d8b2026208c22a800a803f000467e8043180e04146c2801f1a9a40a449988291a76228c99194851ad635dc0bf8d150aba122200fc00119fa020499181a3000235ac2318d8509c6301c35d85d50c0a362c3d5801f1a2a05fc8858d7709364cec3ad851f1769068e0008d8509c6300c60386bb163235ac231954f1b161eac2f0801f1a2a05fc6bb849b11f502060008d8519fa34ec0d194b31a2a05cc2ae80810baa18149fa8d8b1aee4f1c92e88d111ae35aa040c00119fa34ec0d194b31a2a11240178d850d76579c0d280f71b16178404041a588921e640d281c51015068e00081a30c0a19020d1c0010c82000469d80b9052a1a6c6c28c070d7611540d18d6b08c640d46f488930f0650144058d15038b4a5c99641a382a6131c28981a32336116a082c001020a1b7c6a6400f80764194300829703ea003c0668224820b000430081532782300c60381c5020a1904300845503ce062cab28ac2838b00040a996090c81020602193c70102234c156881d00be0a641804015800207146c18fd91da600543718f5e802b000404e92c5002a2c8c7d541c58002155c0a99613099644e400084cb1f22071470a86e31bbd071600084cb1f2207142658f910dc605da0e2cf63126615f20dfc4e30bc2007a0d1d42d2356458c289815308aa18140d296091572079c8338f7507362cf4595828a82ef00040bb414b8f06052a0c3d43516aa16620a5c4cb0295000e001878702e1052e2b2814a803f157400f41838c46396a0a5c14b0b3d05e60af81c482d313bc0c9846b1d6904760fa829f0b55045e26481c681fb00f465c40e5893a1f5a071cc0908b1035615494e102b60cbc0fb8365044d0346613871d04c10036006820a819300d40a7854c818b193c20382f30059030627481be815f00848468087a49200cc25140018de60002024c565028e02c401d935524f6153491180b506b5007e032869b259a4f1a00bcab110f9004e01a80b102864d0425a933726aa2abc0d180e526e210fa007c153270e3dd48f94001801e16b4009800f0002022402480a7209e003c3e4802d001e00040448013003e22140b2801719e901263e4800f002601240168157099618141cb940f07ba42c4031879501aa157c26584e521f6143422c40498f92003c0168001001e022400983970092172c191855f0c0a13ac87d8885120e) (ReplayFast.packedGroup 6 0x207414083b9079213246379033044d0a06977812d00ee04d405c8a6b04e704d405c801d01f907ae1d083a50bde03fc0f588330601076e0bd81db25de3e1c096882911465214137826b099200e4138c075026a0a9c05c41db87420a5c1d284dd0bde03fc009c16b00260c020a4c00b06ca11c41b085ef01fe002c0a4883306210526264800b0292185c10d41498292076c05c421d88da15945aa86c482f717c4107416fa1aa02e20a5c0b1032a0b741aa8432824700f49f3829d2a062f1c35483e1089e09c431786370ba24d5c059872a823f415c05c40fd826210e2023c16702dd002e07e800b008e01dc9a9814a8017047c07e800b069503f6023917d01fa01dc08f800b008e13c48be80a7209e0f9207ec07709ad011e005811f008e002c288807701fa15c428a40fd8dbe03fc0058077023e029c27183e5040631d4264943b05e9007614c8391274e0514261810d0512007414c80b1274e571c1ca81450722130c2b682bf02464e541448359197501fe2fd85ef075d002e03f800b023e138c07e80ff02f617bc8be814d82d60c64009c077173202e40098135268a05940a6417b81fa03fc03f800b02f60a949b5838500620244afc83a502ca059c9a282f882f7010c03b8515044e08741c240fd8d3601fc005811f09c6019403b814b06ea118c7c48893202621cc2a9855b1246496c99b407f8016132401c85b309c601fc07f83c7017205ec2f7813502d60534977816503b60a04152932f18de050c245830102220d1c35d82f704e6128432280fd156d0a0618593450491076e3c581350bde00bc978881b2262184c3b6858282f70f1c26485b302f60a949978c6f26d60ee4096814309124bbc17c83a50a0609ac088c1f5067204420bdc0ff099200e403b8515044e00bc9a081430a1a0be203fc69b001613242d98043023e138c032807707fe052c2b883c702f608e41528c6f0286248c03f85fd03ea0ce40888609071606742eb81db12be32fa0bdc3c7017215c408f83ff0d36132402184e300ca01dc14a828100fe17f436c82c70536023c304838b033a170a03fc0b90ae2248c08c807e8017047c03b84d7001605b6103917d0875002e00591d32c2505369829258801701dc005814d044905ae09882e8829b00bc23c846b00ee135c2f780ff0086138c63a92f1266257e421c881b1032207c1d0816502da05ac2b59131202644d483195cf00fa04b405c82b5112a05343098589084e141c280862126a1047e08f82ef00ee069c0a5817b060a118c1704305a6a60d5a08fc2ef0a22047c0bd81218de200aa08fc12109920bbc03b81a7029605ec03283570d3632dc134811f079a05da08fc2ef00ee069c090814b02f60d5c032869b196e09a424e82450d3602e40bb80290f1612648c1900909fe187c08f42efa7e604860908463034e01dc0bd83a102960b862aa8f890d3622bc4494121834e01dc090820682f71b7c03b81a702f6052c170846309c6019434d8f89112621cc2ad82ef006a41949f682f485df01dc0d3817b02960b84271806508c61a6c7c4889310e6156c05c878b20ca053c17a809d197a0904185828d1bd10b8636f817b05c20bbc18b817a85c3138c0bd8077034e052c02182e100ca0c141f5869b09920f7405c85cd20ca0bd4099807f011e09a2182d3f302f50b860bd82e1062e0bbe24e83ea85c305ec17092c503520faa170c0b902ee05ec04e929f0536118412684fb06f1091e07b831e82f7069c03b817a846f139c18241298e1a04a2119c4d9267901ae1d4806a80570b7c01542238986173a0fdcb05048d0546385815083e750b497d41d5868608da0e6c35105c106fe09d81d482f7048426b84e300ca081c7c4889308c6419421c855b0d3621ca063c55f018d054638187090e0a145c1df41218016584c8e984da822304442728223077e46849ab400b801610ea047c499007a11f423f8223297d002e112800b1266080a005c22509ae138c032869b0016081c23185051f1218a4449830d1576156c292400b8d36135c005822502420544021847b03fa138c03286bb02f60a6421c808f0742175c65b826f0db208040e6841b0f7e181c0df87ab1391073624c81730ab60a6401e81f30166143c23e84b509fa146c2d4408f83fa05ec21c855b053211ec04786d904020734137811103e61b6c20d41f382a207ec8c6862b03e507ee0a895970a6e07ce1c98232839b00bc0218065039a399440d88a111862b9c93b91250af507062c0934b0afd023e0fe817b0872156c14c8151089211ec03287830f0a53341fb841b07260e34301808f04de073489f408f86520ccc14c803d02a2112408891850e3e46740fd842525c207cc047412181721a6c3c5829505de00f434d847b03fa01940e0813b0162419496583a1196e09bc36c82010a6e18ac0909357294a036a29bc499007a565c9ab8480838302e414a878b0d36010c271806507b610e42ad807f04de1b6410081c1074205cc2eb87c52791070624c855b007a1a6c23d81fd022207042bf85810baa17b427f841b08fa120430f918d0d721ecc47387290f41070624c803d0d3611ec0fe88cb118623b43e286b90db6059430f841b08fe565c24086030381149621c906507410bbe6f48206801715c4005428f88520a3c17745158296135c0d384c48a231aec750416f82de0c02286c1672bf1)) (q (ReplayFast.packedGroup 6 0x2c412a8143094900ae0058047088a103400482df00ee00ac05c84290526044c1b085ef026a0ecc3c583630202440c08b80b5816a0c4208bc0350ad6050c0a584f30ac60e6459d84b28227040400482df00ee18fa015c0470012002c086802b0de20d6a086c10120ae011c0058361021a0c440ee8364821b2e64080402b8f3200ac08084cb02c22d22080c04700f1029684e903480b30a7c0fa9139080a050c19c4053826248348438520809314a45de9600808f002416f8077008e012405380590172014cb0c904702320a3405285ef01fb171442380efa2621e2c34a88e8814b0f0c07782b100fd014e02c80b90012011c1e481350bde10a416f8077014e1e2c029816313e627ac4fc88010c1d014e02c800905be01dc05380b908520a4c0238049079217bc3c580a50d4a0ecc02983b304de0e842e284eb246e2112029c2df055607d4132803d00a602c416f82ab01721e2c09a85ef052607f423d83a101fe17140ca8011108e461427f88e90656187c06c85d11785016600482df00ee029c02484870012011c1e48101021a03f42f7843902ce089402180ff049e06d48e38058821b0024023804905be2ce40914101a7ce0024112804301fe093c02c881920263e1c35293a7074212d41f740ef88520be413581671f1a20a441588a3226a12ac8c340a5945228b43308a3080ff1bb41dc4049808e002402480ef00fe02e408c8429014a17bc05c89550632171484384b8814b0e1417c816701fe2ecc8e381b280ff00d400482df00ee029ca9f405b870a4334113404980120b7c03b80a7008e029405c842901de00d40a1805b287601b42b584b709e6012403f911a814b02c4052866500120b7c03b80a7008e0e740a28101006a016c9a2943b00da0b4c25b83d907a20f2c02491e301a601fc30787df147e061c24f8a728203011c077c16d0791029600482df00ee029c023850b01de0404a8e80b9023202941c289e7077104061e4843903ba081a077c00905be01dc28584a3014e011c48784cd079217bc52e84030c1102962f7878b014a02d625c908708ad029618c8183068d012613b8c22808f002416f8077014e413c02484c703e6199c00482df00ee029c02385e30741012600482df00ee029c82780b5009203bc24d818f083610bc2fd8a4f1982126c16f8077014e413c05284d3140103be00482df00ee029c82780b5009203bc07cc6f1083503be03b855f09d60d4c16f80a700161f242ff8323110a1ed4293852303360d2420e84130832052408b86d6809302d400482df00ee029c8278049093603bca5983d481df08441374049828e01dc086932d016a13ac00482df014e413c077841b085e17eca5986a5080602e422e82931452294413b82ab0b1a09d402440efa216051c2af84eb0bfe43ec0bc90a9094627b452e81ad035e278c2288a4e816b002416f8077014e02d402385e30bf6044a05ac00905be01dc05381472216285405a80ef01e2021c24d93de805700ac00440a5883610bc2d282df00ee02940058165033606741fe841d082610643de80f9020228d45208a57055e0c3c3b7874b10621b820c7c323110a03c40c7419d883610bc0dc884520264db4137418f85be17fc0eb88852786066c20e84192265061e0d08ef91601045e2468a4314ca045c52741498abe13ac25b86a3030d045e2148408808f01dc0ce80470012281c306802b8f9200aa050c5e30bde0e92048c6ed04010046214951e8013002c00483e7012205240084091802200241ab811701220faa008c2030013002400880a10996002c0c7836500720dea0c7c00b09962ecc40d909b02ba40d4637821a8143004403cc00b08e1004600483250022002403b84d30142010c07f946f0062230440d881909ba426c809826f207640d423a80790402089430f82ad0c9e098c1a78691061206c4367417989d608720b5d5fb27a105362fd879e802300245448010829319a4004401180120e5c10381fd09a603fc00884e703e609f41d092ef266212ec017817904490046137926309ba249c112400980220f948be8008802300248be801100160d82008c04328de206c84d9035242a089a004c01107ca004400483ea822f01dc05394b720bd002610185ef00ee029c82f80ff025a056c0a180b900120bd206ad1eb00e70804009c6e9083500461cb81490022081c00983850bde03fc021836f006a01cc1bc811702b60a9c03a84b5029a0e2426e816b06324d149aa8165031e2304017824d2bee03520a6c385008617bc009807306f2045c0ad84a301fe0dbc03b8055003a0c640b38131159a2a2c8528ac2822f02e40ed9215049901ce1c285ef01fe559c1c484dd0299004e1c285ef01fe0e04270814c80230044009807304de045c01781ea822f13ac190884a8023004c1cb817b002101ce26483c70485004603983b9079213242448043078e045c05c8403044e125417c802f052a094c312903302ce095c661881b094e004461d407380e6132401c8273025a09c2139c4c90bde03fc02183c70172100c139800982ce002425c42738bde122c1a3811703b60c2a039c20100ee09cc2f780ff00e61be421c407383fa15ac14080732b9e08940b2825307790a0602180b903b607ae90a822483b7189481986131035004e0ed828107420e940f585ef01fe133c009428180864bbc7c3812d1052) (q (ReplayFast.packedGroup 6 0x1cc86690c700b6092411d8785024501ce039835680d3053c01882a90c2222744119239048e0db200ac057000a045c021800902ae132c034838107d60c644468829103a4ad400a4069800a132c004815700ae045c13c936b051a44e4034824906ae093c09f406980d24334378823a80d30bd412280a51119015e002811704f2002403e80b900ae181c86387a301c203e41f5837f052610ac53a8b7b175201a40e481d9261903e6002811704f201f405c805701c21e8c8638607001204f40218bbb093600d461280f902460e94124876706ad048e018807300b6141464440f9806a04f489c829f035612d45bd81bf05260f72070c7870f160eba02bc00500121a94a4f805680fb2e64002407387ca05c428287851915015600284a300aa03e40918047006e10dc03986a5053e457c8fa81f505aa0b4420b870d0e0a1c4c31c822d09bd01ce03984e1008600248af82ad05aa01f441388292136228c070948506de0e240578cca8247001408bc3cf001103e602a84a300860014004813d05c6011c01b843700e6138489c915f096a0ab416a82d1281201f4413909b01c20dbcac140e1a0763e241dc40558946001400481570996019402a407387020b3c4f3835680cb45140044055a272011e230826d08d22cfc59283790c4a0932002c065000a080c023826f0d4a0cdc07c4047808e0014039800900ca01dc05180d50792080c23d81fd080e126461388910c9e0154179841b0f0a17b483280e101720f6c3d1842b2b2227e2070c52708f607f427580e1068206da070c01900421d8c8c2406580e6001402382df02f613ac004826f09ba03541e491eb083617b483284390ab603842249311044a00bc03288190eb20db2032c4dd08ca01944398699246d03861e48439017212e41d188c281ab458c004407380e6035400240c58e12566a002c005008e00241d081fd040611ec0218117079215542eb80e127c6031413794851e4206f4453843902ca208c09d80b1250a049495a84b502a20892062c0e1000a080c23d81fd008e1bc4062841a822f002423d83a1008e0384130826f0a32045a070c00500e702441014005800a002416f85cd008e0e8427085550bae01cc107826f0a3e52141ef93f5114a10e40b288d50b6a1ea4070912e80e700141d085d70aaa011c004803d00e609bc250948507be4fd4450843902ca44c494290d5096a02e40cb847c80e70e8410084e100e610e40b99215097a0892039c0470402004c00482df0b9a07f4058813b09ce00f481e912f2596196432a87b726ae494c939400580120b7c2e6804707420f24002841b0bc201cc130826f07be045ea16843880e7001403941138dd20802002c3a100120b7c2e680470c0a044c130826f0a32001421c41138012181427081fd05be17340238201000a2c6421c9569044904063c2917281e700ec37281f5053a50f409b405d8de20dfa023c043001201dc1038031008e080c05189e7219a0804112803b03ea0404125825d00ba206c40c909b113e3e2423983c909fe044c137849b09ba4d2c079860114b9044e00481530406081c86682250076279c100847b03fa045c06b80db24a6008448382368203081c02380770012080c86682250146044c30f8bc7017207d4352803b08f607f48d1822906560404137849b143203cc19b841b02461e8c3c38a628247054c483860116b6451c9f482e481e709bc07983a08203011c101820700ee433411283350146044c30f8bc70172279c10090b908f607f42738117099a0f2408084050f1612b4a5783db2abd045e103820313ce0804327807700124334112804306560cd405181130c3e2f1c0fa86a5217200c4231847b03fa054c0bf8439022e11cc27f812307421aac65f4123839a4c94a4393e9076a1c7a08bc0770146224c44e90131046223491c83a101ee0bcc0f141138d4a43341128031001211d4449889d2136404c44f882306da092ca81811702a6044c13784dd232a432430083a0822f00c423a889d10460db444990130086040425482e700f9044e4f382010c9e433411281fd02fe10e444683a105e603e2023c207242a089481a8893113e1704100956704de13747ae804727d5040605c846300120f242828f890f16224c44c8a39206e0e84832843907b657ca02cc327026d011eabe83a08013002c00480470895012e4f78058808f0404004807718d20cb40238113022e0ac42fe84dd00961a1411c81230696039405380b920be4ad43c5812d10362064898889f03825864165412b8de200b2091c009008e044c08b8685047231a415885fd09920404196829b0c4e04b482b80b904861e2c14a86090716175c28c899116f61dac491411fa42a04aa08bc6a502260024080832d06ea141408b834b023e08e423b8893113e1bc4198827905e6190c32793d10bf9047e004811706961a940238101065a01dc01b829f014e01b4a8e8143017247cc14991a4822f0024080832d0a0a044c90a9567047217f423b8f5d11260e2c44f84eb02d5044e00482c702261bb41a5411380120b1c02392150a9608e40f686250226094c6618295023d044e0049215047217041ba410d8dda0b1a080c00b0012112c03b8047016b413c0ae84cb0c4e029a023c009087500ae466884d0b890026023800905be002c015811306c204342f780b907660d8c23880b5006a) (ReplayFast.packedGroup 6 0x3e440e885ef017204e41f98039034a0a949978c6f038a050c18a80670ab612e4b1488cd020a04444269551038d00e634d84c91f2207442f78039052a16840348579062901a6033855b09721b6446181c51cca1264082406583460dcc05c85051f12226481b878b0456032c0e3831520ca124c0e8406380860202024c043001e1b7c0fb40438086012425783c88093010c25780430092015e21d80ad08e10156238822f04dd0126024846f013649fcad284710d3648bc02b404981360b7c1cb8049089201540be8259071e0b140fe941680ab0b0491780df08e21a6c02a404981360b0406f804902fa0a8a024c0b907b61344103878b2abd010e024804300c602241f5806920ae080a031c04300d2018c82b806480c701a4031808901fe081c01a815b06de00941508b9900ea01b418c90f9026201bc5e395030ac654240428411057a2a2a037c24d0522093c543942b15ad01a60348203069617bc1f3806f01120fac264815100720f7419e80b903ea16fc14f82f5208e019c2ad84b90116230c8ce8e6501662f8c134406f81120fac1f3869b017204d42f78245001200bc07785a1103601bc425826880df02241f583e7093205da034c06300ca022405c81350bde392c14980fc80cb1b7c23840638dbe112a02bc05517b60c641c4806f0701015621c826f00de0e82024c3e50dbe0d82023c6352345010e2988bdb09b611c2006c24f005e2074061800c806f13241e387d4805348442c540158f4611740b884c12409002e01a953e801302e401482930489001605c87a308ba03848814001800a00dc00a84c9000200240058043008e0d8402482b309ba053c7c89065217e0f9c188855b093a0a7c05c821b0f1604cc95a881b103244c444f81c0809300040058445081a001401b80150992023c000800b001200dc00a84c91f220f9c3768490808f011c002c001001600dc00a84c900123e44002404781aa00de000800b06ca011c01b801500020024005836107ce14147c48899219a40dc10d806901721e2c11580cb06c64194188404780124fcc00a4037802a00dc000800b26d60f9c866829f043500de0328015800201e2002c12b07cd00060028009000213ac00a84c9007211b401b80470172012416f86bd22c6053c35284050ace01543c580570266018c12786ed00e64f8c03b831b067e1c2c21887a515c901de264846d0a761d4c17986f1081d01ce15b848f00b5018e1068215014a016e16f951504da2b948b5906b0a71015e183848b0dda02941a3405580fe0f0c24480a48093011c05c8037000a000400a84c908da13ac00485cd00c641940a78f9107ba0f9417a8133080a159c05280b907ca1e2c122826d08d20b6c03b8ae4808f001402b8014806f00140008073002b00040028009002a419402a8049017200dc16f804700b601ec12683190d4a04cc2ad878b00864ad440d88192262227c25c85810bda14cc1bf8ae705e6193c1c4407b8f16032c866830a806f012405c8009000a000400a8055029e419401b80af0f16032c28e82f480930024002814f006a000400a93ed009201ec02382a100ea1a9402e90a9066e0e2203dc01500920024002800100aa016c0a78035184a419427580310a0a43347c4807d041a0c2c4498899113a156c81b8823020248e411d80f70c061ed422691ad0782079477e87970eba06140c5828b00f61c0202ac14f099642c402a936b07ae1e0c34c828d004a37a410a4049800a00d400493ed0002419400a85cd0cd20fac1ee82f5009200c4282807d08e6156c4498899113e40dc08081710c061ed422691ad24ca1e5c134807b0c9e47a2057c51d07d501f618b80478946011a024c155006f14741f24015800200140048037002a41940a780af01720a4c064807d0f160344024831881a302e43c582930a0a1a9414f915f23ea47cc20b8b4d16e9032e2ad81332abd01f6004814f006e309483284890d4a457c8fa82d505a201f420b40c9a1fe018c88981c3181902be0028009029e00dca2382a9065e1b9461280af06de2f1c09b8447020e0fec39e8c90815f01a400440158002001400485cd002a419496282f507d60f942ad8f890a0a01a444c80b9206e4f12052d3e30a7501de312906b15c101ce02b84c90239015626583f8809304cc352829f23e62bc200ad44700c5000602a800102560d5a000c055025601cc00a80050012012402a83e50bae127405c878b000209e410c86070f4609a428f8519179a0bd499a92ae800302e4122802f09c2010c03b846905b640cc12b881b000244c41104073801200540d4800480af1274004404980aa001400a80390992010c004807702ae410c533828d211e46ac289861f0236015c1248357049e4ad440d849d10a201cc00380d10d0e1a2c18e80492bc62b0202bc077000a005402a811b1a8204ac02b407381721a9428991ab211e09b423484a1168a1f445d08fd10ebe088c10b802d091a077c21e405789c2002403b84d50002091423480ca80ab001400a92a500110056002800900ee015408b827900ae0054863807306de00941c08319092e0e141bf84e10aba22349fa882710560e2489888d509ce02bc32786a514f252242dc84ff0a361ea40648ff9040901ce00a8057000a045c13c80090d4a00d40a78c2500e6457c8fa806905aa0b4420b870d00fb2d3423340738062)))) (q (q (ReplayFast.packedGroup 6 0x56c799810f00e9004601b800f80de003c05180c900224a940474011807204b408d80b9001e01c405180c90022022c2ee80ef108e47040a180c2802302bc007c0a3019202e402e801f023601f406f800f052602c404282790016012c05384290022020412785350a860aaa008c06f0162021405180c90c6a017400f82790096003c01c812d017230ac27f85ef01fe0042058c6ed001d028e051808f0072053c03740af80ba007c8f5811a8147045c05c40398172028c0478039022e032201cc06f023600e42648626807302e4051808f026a046c00780a7052610a44f4905f13d60aac0fa8aa50dda2e945d780390109028e00580a3014b04ac00740a382361474037405d804a01bc02e808f079e046a02ec05d00de2e640d3806f00ba00dc064809da0a2030a02ec7c90ae21e8c02e87c90ae21e8c0d3800f014e11749184071852a4854040405d80de02e421681350bea069c3c287c90ae200d402e80c30162050c58b8b090c1615ac12a84f316fa0824069405d826a046c25c88cb1106485414d86a505860a1c0408387052a0f1202dc7350ec90166057811d00dd012e005808e80430b5c96d81370126008c02693a729b9002e010807d01be01c42b8801d0016027400780a3009612740648f89113a4334411808127ba03cc57486e51e0a0162025c02100e201742f6801f017e002c04e80a3001e41940618571003a1a94275807d01be02e406581330192132423683ed0096053c052805a80bb002c010809d0146003c03890650186156c2b8801d00ba007c30180bd017e557c064814f01ca132458b846d027502fe0388571003a1e0c3c58af9017102f62ad8133017212740648031163643343c18b070101017601087c9013a0172052c56701490276010800b013a01ba005c071004202f4301801f0f0a4194061806f001602e40658b23019102f60108071017a01bc00580b9003e17b42b88785073a402a05ec071004215c400e88fd018602f405c878b01960324591806e817b002c037407180420124037405d804a007a024c015023a19a405740258de2003a010c025004201c42768049027e157c30090cb2732131c3bc87c106a243dc028852d212e16641098c9880930084024947f01f901260388049003a0094865805d01120faa02ec02100e213b404d84f72506048a024c2df0042022402e402580e215dc00e4021804201c40d38bf50dbe1112010c1890c06455403884ed028a00742af944b017e008401281531619009607483772489008605f802509da0624038801d2246569402480090556022405c855f2896180c88e80bd2456214c010952b04fe4e6410340bd803a02f417640bf89da0624038801d2b4a02242af944b0c0644748aa845306fa491427b85e9098e3a8205ec1ff01ce073c0678597074d01260c48071003a05140ac8799089a4e6ca3180cd247e0fec1fa8277246500fe01f8ba706e22ab201fc36906d62b1a012c1a7007e01245fa8105004901260718145009248fc01f81890c06455427681e9012e026c8fe8206809300ec301818909da0514038947f009244743d9855f2896149c01f80e309ea455460480bd0e3e08fc3a3808906ca0fac37181bb06f102f660484ed028a01c4a3f80490abe512c0c4852700a2038c3019155251602fc05e946308a6491201fc14501c60624301915509da00fc09f911d23a21ecc0768c09018d03b627a80ed212e0d3402688b081c705140c4860300e2051c01f915509da00742af91d1098e04f429180e2828f0624301915500e213b400e9123040e01ac04441458c0606249be813f803a01c68758070827b49f4b184071950a01340278023003200846ae818909da04f425a944f160a48240388c3705561d8c9224071950a008c90482d720ca3574276829d00e104f627684050986117c09f8a85009e0144011801903fa11ec09e918920fe0b5c959413d8ace130c8c6848308fe4d5c09e861c827f357409f84b501124b9c103413f9216357407ec08901fa0dfa09ec6550c96128209dcb3b03021e9209cc7350f3904de16b92db0126008c0268ab1279a067a091c7c10332048a092c1cb0695048e20f8092823b1b7c00786bb006a196c00e411b8ae2007208bc1350bde2552088d2a7210e5542029c43900a6106a083c26d08d22a42082c2df01110406a65825a802f13bc16081d5244e40740fd80930046005a07cc6ed06f10196080806501f1040610380c902020412032c0650191041625783ea82030b7c75086f106fe53ac06440fd8de20faa07cc12b07d501a6352892480c701a406440018002018a070c0012095037e00083f281ab000415c40d180020aea064c00106e5030e0008314815f00040fb408f80020742045c001038d021600081c4810300040d2407d800204e203dc0010209007e000801e801f00040074079828e10e203bc43b0bba0e82039c7b504f101be000808080db11c41d091eb083501a61f58065895e081a00ec0010039010616b86a509b2147c2eb84ef0aaa227c45482330b6a05943d480950dae010493440498002012200ac0010345000e001801480530b7c0d385710f46117426092310051011e127828e807300fc023401d8092018c01c83c70072018c024804303460dcc28282a7048207442f78f89113240dc953801d062900e6031804303ee012403281a30992) (q (ReplayFast.packedGroup 6 0x1a401793170046212c1d0806d29ca025440f85fb0e4e059489a81b9036a108cacf84ba802f003c009826f008a000421c81fd05be0e5c005809b07421574a4288a710460b0400b806b08e200741128671005e1b6420d820108aa1814184824b04ce097c02f90c32365005600782cd000240f4897861b00d1004e00780150136015c166923309d2004c20d801b0dd2080432790f3013e1b3a00dc00f002a026c009841b00ae07840894013801e005404d843b015a1f24036800f002a026c02b82cd00fa13a40fe82df072e16940098609003616342c28b548037003c00080150136015c16692330b4a00c400986090036009cad74031868a4c7a00dc00f00ae0b3491980010f36045421d80ff00a20b7c1cb801b040e021c078852b29461c24ab6864f2106123410086231569006e0078051235600f497a815f082a0362009c00f002a026c02b82cd246600042d2879b0876178c07f816500a210e40fe82df072e006c07580f1002600cc1e48201026204441de84ff0e56022a00dc00f059a48cc000819f0cea0d04210956d10162034327805a8027003c02884e9068a03c455e808700661ccc3d7805b0eca2b2439b86b3158900060128001040200c4009401180aa003a000c00f05be0e5c008872300360004007808d0023004402e80368023003c00882cd09de00dc0188039096e1b4c438932c8073003c07a80378022003c021800f006e233c018887100720bf487a403983f6003a01bc00f00620e7c305866505be0e5c00e86bb09de0b341d68049006e4b240258039274200fa01cc00f0062007416680370096182c1cf82df072e0eb42778049259200e435d80ff01f6110c21f832d06621e145c28ba901c208c411a8b530d062f4201fca9d155a2a9c01f8ac88097003c27781390ee201e201fc401076e1f94038403986ba040c0848aad06be2a9a01bc00f05be0e5c00e82cd075a13bc0248031073e182c3328039006e0d74084803e80731e7c5d580c527161dc42958b670f3a1cfc3d74037801e007416686bb00620e7c30582df075e0cc41cd83f10aaa03fc478885d006e12c43c485070af6230c44f948504a2508c20d403785be2b1c5d38b830ba210049438b508063003c16f83970f9200440268031003a182435d84ef059a0eb4024805900de01f401c8665009611048b287b71ff600dc1ae875d00ee203c2978b3b0f4a2b0439084b1174e2e0c20082310e2e0fc2025c00f04be013c9074039801e00c400e82cd00fa01ec03780b90022013402c82df072e0eb427780490c1200e42e8906900960bec17f8061047a40f2030c049006e10d41c183bb16761e9438485868097003c0268031003a012c03d801100c100e60078031003a01ec025806f009a0b7c1cb82cd075a13bc0248011010a1a9481e808100fa182404180392bc245bc2208201101e4ce459d8bc1091a2b04045c2530449021600782cd075a0b7c1cb8303088207e45654081801e00c400e82cd00de0134042830303620202042c00f00de01eca2e804d0062007405c801100b213bc304912f0f6e06c441f83ab0107003c025806f006209ec01c805101820994266403980f6012c018801d009a004401c4081801e233c00e407d801e13bc488407b8062485400e40798d461b4a03bc00f09de2444327875d0d2216c4407407187e223c447c885d102a035419d80aa80df00c486a801c80c3506c01c405981420cb42eb838a8097003c16f83970062007416683ad09de012402680110c120264783942324aa0b64025933b0322016401b4031809a00c402ec00f28f6015a018c00f0aca05d40078673009a0044032803108760e8402e932904dd0176007801100ba19cc16f8397059a0eb42778049009a019421d80ff00de00c435d85d50f920144919808702ca146c45e85090e5e089481a8899113a44d445688230372153c030836704a612c2037c00f074200c42ea84ff251e22f428f952d04dd017602680250876003c03780650062009402e82df072e0b341d684ef0092004408583a10bc64ca41378051010e14ac947871900f21674397903d2ace345c559848d176d01be00782c900bb003c012804d00ad01667fd85d1070614f2026c00f013605f422a923b0086050430281e68097003c02780832b890126007834506a206345b74039879210ec137820100ee089402281db02dd00de007883516dd0096257800e80334af40074015a44e003a008c00f0ad6064c276800b004a005400c8051009a010c166925502d2024c2969097006e128400880490b7a1ed40629505207a0bf4340803880931b4c36784b70cfa120a01bc00f004a00540268051001615ac02181690a5a13b40c982cd0126425c92a804f0046006401b847d090212dc369917f18461d2405d80c5050a0bf401cc43b029a106a01bc00f004a010c2b5819324aa133434b4025a956003a00fc697001d005600782f1059a0072008c00f00a2126a007c06f0022003c024401180b2003c00a806f098a01bc008801f004a003c8a28014802301bc0088085001e005405a800f002a132c7c880b08023022c007801504f201bc008949101010046008956700f500460078015290a2284452909b11aa40d406490611a82023c1e980c2801f01bc007811b0022055428e801100160292008c00f006e12d49d38011019202740474037806a) (ReplayFast.packedGroup 5 0x86010803d0c8e14e49ab853b23062d1c059867d044613f2010c03d0c8e132423693570a7602dc0599326801f001c00e80070792002c020805700aa003c04380210051003e00383c90016010402b8061007e1a94011828500da32b4046816500a5001e00c800b2356131c003847b001e18ac31886df024212fc238400f80ae131c10086d908e20154202855f001d001e36f8006801b200401c4007800e057400c851301ba4dac14f820d0436015417586ed0af9001e012815d0032144c0058041049e46ac30f936b051a423c02292b510362144003831d01ae03dc017820b03e207bc40c889f001a212443380dd1a82121482b80b900b610a402393eb09f21924472886501a2102c0d981b9025e175424583470622466c1754025a6d60a3400c91ab0c3e002c0208045256a206444f800d10ce504c82b80b90d7e011a00cc06900c9002e0128077011e007403480730016024c0fe847b074252142eb88a12262020405c822b097213fc21c9319003100960348073040e00ec012814f2545024e1e480770709023e02c8073090a498c034820680e701cc034808f040e016601a8058811f01cc0058485003a126c02a80870c0e431c03482070702147c012808f176101ce03b82250036002c2dd83a08083010421d405d80e60172020c049021a0114034806520ae02e4049832d0f161214024805b09920074342801f0d4a08e42a992b510362064898889f008207041c583ef0929024e024806900ca415c05c8293099200f41ff8c6923560574289861f227208e404a8045256a206c40c8851113e001c376831d058e036c31880b3233a462c049838a813317bc14981350f1617144748846801f04dc00740218042003a04bc101001d00060008106812b0004092409387d2003a047c1d3001d0106020800e80e70004039408d93be003a001c001000500260008008811700048d8400580020012044c0c1001d021e0008278810b491c007402d800200b2041c00108d10206a80800e80fb5534007407b8002197a03cd0e3001d01de5ed800e80e300040b8406f9812003a036c00f00022bf2035cb05001d01a600780010111018696d800e80bf5264007405d919e003a02dc127001d0166880800e80af0004054405589de003a028c00107cd013e00083e4809b00041ee404b80020d5a024c0010695010e00082f4807f0b5c00740398002117201bc00105b500ce000826880630004136402780020912012c097001d006e0008202802f13a4007401580a2003a009c59d29aa166a008d427001d0006012800f0026005c00882cd09de10ec07f826f045e07f416f8397000248548978015044a))) (q (ReplayFast.packedGroup 4 0x54ec22d8b4710fe4bda002c6ed0db20142001c00500d2000c07c8062800700d405c800300de000404b8077099200740038c2b244a13fc28788550aa60024086807f0f1604d401585808013000404b850f003a21542a984ff002a02e4024804f0f1604d42c080ff0bde231c45585490a362f149ab94af08da010c088804a800f02e400e8077000e0124027878b026a0022003c61f017201dc086809900fd000e00082830dda00ca000c485001601040228001003601a403284c9000e02e40019189001e013c09a80110086017c957804b09fe2642008c04f01721e2c01b80670ab63cec028800980d2019408f906b001200c40418312801f01a40328485218a000e00380010036002c0348065099201341cb8041001e01c400191ab07c618ac43f801f0db60142001c04f0c1e000a007c00f00ba0072007c7c90002006c0348065099201341cb91ab0a26057431580130bfe00b2003c00100360016034905700c9000600080070039000600580410032003c2648485000a047c82b807d017210a4041803109422cd404580ff00010016003801d007e00146568086800b0064007800b0082001c00e811f20ae002405c8429002204b4002401180160104007801920ae02e42148007003a00449f1806b099200f403a8021051a1c1409481190009) (q (ReplayFast.packedGroup 3 0x194001807924ba0072001c0070006006a003c0030121001603483888007000c02c8005021a0122002c00300d20194289855923564dac265815d006a000404b800500aa116c10f80090afa1bb400340098006000404b803502ba4dac03480652356144c2ac84cb000a015422d821f0106187c146802f00160024019400b8016000c01a800500aa1bdc32b806900ca54ec016400b800600bc0008097006a05749b5806900ca46ac28985590996001402a845b043e020c30f828d050600268e1881b10a2082c0f6905701120212002c00500f5001e28985592356132c0ae8059006a000404b8033004e005c8e894470c5e) (ReplayFast.packedGroup 2 0x7000209bc0038001000601dc0024003800e00042fe806900ca03fc264803320ae02e42148003003a09ac02a84050bde04d43c585532485000e00380010bfa00cc05c842900d2019422c8003012e0f8c99191ab211e144c0ae8d41051618ac34582f7049e21fc0978adb076200345f6400780d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37039 : (runProg 6 (evenMask 217) (s37039,get4 s37039 0) p37039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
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
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h36 h38 h44 h54 h56 h68 h74 h85 h104 h108 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s37039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,(R (R Z4774 u8 8) u36 36),Z894,Z894⟩,⟨(R u27 Z1558 27),(R (R Z6069 u6 6) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,Z7135,Z2465,Z2465⟩⟩,⟨⟨Z326,Z3599,Z326,Z326⟩,⟨(R u85 Z1086 85),(R Z4902 u8 8),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1762,Z6384,Z1762,Z1762⟩,⟨Z2681,(R Z7372 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u44 Z584 44),Z3858,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1248,(R Z5128 u36 36),Z1248,Z1248⟩,⟨(R u44 Z2118 44),(R Z6896 u6 6),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2929 57),(R Z7514 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z754,Z4416,Z754,Z754⟩,⟨(R u91 Z1428 91),(R Z5548 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),(R Z7008 u6 6),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,Z7692,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z4796 u8 8),Z928,Z928⟩,⟨(R u91 Z1598 91),(R Z6100 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2548 54),Z7162,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3644,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u85 Z1129 85),(R Z4981 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6472,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u101 Z2738 101),Z7423,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z663,(R Z3980 u8 8),Z663,Z663⟩,⟨Z1329,Z5216,Z1329,Z1329⟩,⟨(R u44 Z2179 44),(R Z6934 u6 6),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2946,(R Z7542 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z774,Z4532,Z774,Z774⟩,⟨Z1502,(R Z5710 u36 36),Z1502,Z1502⟩,⟨Z2380,Z7053,Z2380,Z2380⟩,⟨Z3207,Z7728,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z88,Z88⟩,⟨(R u91 Z977 91),(R Z4838 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1641,Z6257,Z1641,Z1641⟩,⟨(R Z2593 u118 118),Z7310,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u74 Z495 74),Z3729,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1177 85),Z5029,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1899 101),Z6514,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2815 56),(R Z7445 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z701,Z4088,Z701,Z701⟩,⟨(R u91 Z1379 91),(R Z5377 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2236 44),(R Z6955 u6 6),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),Z7639,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z807,Z4648,Z807,Z807⟩,⟨Z1518,(R Z5776 u36 36),Z1518,Z1518⟩,⟨Z2418,Z7077,Z2418,Z2418⟩,⟨Z3259,(R Z7770 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3540,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨Z1026,(R (R Z4865 u8 8) u36 36),Z1026,Z1026⟩,⟨Z1658,Z6311,Z1658,Z1658⟩,⟨Z2645,(R Z7345 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u27 Z531 27),Z3787,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1202,Z5082,Z1202,Z1202⟩,⟨(R u37 Z1973 37),(R Z6622 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2865 56),Z7477,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z717,Z4244,Z717,Z717⟩,⟨(R u27 Z1396 27),Z5441,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R Z6987 u6 6),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,(R Z7662 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z824,(R Z4740 u8 8),Z824,Z824⟩,⟨Z1539,(R Z6040 u6 6),Z1539,Z1539⟩,⟨(R u44 Z2441 44),Z7112,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3277,(R Z7810 u104 104),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3313,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,(R Z4778 u8 8),Z905,Z905⟩,⟨(R u27 Z1566 27),(R Z6078 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7140,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z335,Z3615,Z335,Z335⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4910,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1788 u36 36),Z6452,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,Z7384,Z2688,Z2688⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3864,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1252 u120 120),Z5146,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2131 44),(R Z6917 u6 6),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2933 121),Z7522,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z759,Z4448,Z759,Z759⟩,⟨(R Z1469 u21 21),Z5591,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2362,(R (R Z7014 u6 6) u104 104),Z2362,Z2362⟩,⟨(R u54 Z3175 54),(R Z7697 u104 104),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z4802 u8 8),Z932,Z932⟩,⟨Z1620,Z6124,Z1620,Z1620⟩,⟨(R u54 Z2560 54),Z7172,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3661,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1138,Z4988,Z1138,Z1138⟩,⟨(R u37 Z1880 37),Z6480,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7428,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4008 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u74 Z1345 74),(R Z5270 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2217 u108 108),(R (R Z6938 u6 6) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),Z7553,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z784,(R Z4556 u36 36),Z784,Z784⟩,⟨Z1506,Z5736,Z1506,Z1506⟩,⟨Z2386,Z7059,Z2386,Z2386⟩,⟨Z3211,Z7735,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3471,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,(R Z4846 u8 8),Z985,Z985⟩,⟨Z1646,(R Z6262 u104 104),Z1646,Z1646⟩,⟨Z2616,Z7318,Z2616,Z2616⟩⟩,⟨⟨(R u74 Z499 74),Z3746,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨(R u101 Z1938 101),Z6556,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,Z7451,Z2850,Z2850⟩⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,⟨(R u91 Z1383 91),Z5387,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6972 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z811,Z4671,Z811,Z811⟩,⟨Z1527,Z5799,Z1527,Z1527⟩,⟨Z2429,Z7083,Z2429,Z2429⟩,⟨Z3264,(R Z7775 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z285,Z3550,Z285,Z285⟩,⟨(R Z1036 u68 68),(R Z4874 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6318 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2649,Z7351,Z2649,Z2649⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1210 56),Z5090,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1997 101),Z6654,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u54 Z2870 54) 56),Z7484,(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z728,Z4288,Z728,Z728⟩,⟨(R u27 Z1400 27),Z5457,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R Z6992 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,Z7673,Z3105,Z3105⟩⟩,⟨⟨Z828,(R Z4753 u8 8),Z828,Z828⟩,⟨Z1543,(R Z6053 u6 6),Z1543,Z1543⟩,⟨Z2445,Z7117,Z2445,Z2445⟩,⟨(R u56 Z3281 56),(R Z7817 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R Z4784 u8 8),Z910,Z910⟩,⟨(R u91 Z1584 91),(R Z6085 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),(R Z7146 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z349 u69 69),Z3620,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u54 Z1108 54),(R Z4942 u36 36),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1812,Z6458,Z1812,Z1812⟩,⟨(R Z2695 u120 120),Z7401,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z640,Z3874,Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5165,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2160,(R Z6922 u6 6),Z2160,Z2160⟩,⟨(R u121 Z2937 121),Z7527,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z764,Z4480,Z764,Z764⟩,⟨(R u85 Z1481 85),Z5632,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2368,(R Z7025 u6 6),Z2368,Z2368⟩,⟨Z3188,(R Z7708 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3403,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z941 27),(R Z4811 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,(R Z6140 u104 104),Z1628,Z1628⟩,⟨Z2581,Z7297,Z2581,Z2581⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3670,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1156,(R Z5013 u36 36),Z1156,Z1156⟩,⟨(R u101 Z1889 101),Z6489,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u54 Z2758 54),Z7433,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z675,(R Z4021 u8 8),Z675,Z675⟩,⟨Z1351,Z5325,Z1351,Z1351⟩,⟨Z2222,(R Z6944 u6 6),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7562,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z796,(R Z4572 u36 36),Z796,Z796⟩,⟨Z1510,(R Z5761 u36 36),Z1510,Z1510⟩,⟨Z2399,Z7067,Z2399,Z2399⟩,⟨Z3239,(R Z7746 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u4 Z1003 4),(R Z4852 u8 8),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1650,Z6285,Z1650,Z1650⟩,⟨Z2627,(R Z7335 u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u74 Z505 74),Z3752,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1187 85),Z5066,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1959 37),(R Z6572 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2855 u120 120),Z7459,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z709 74),Z4160,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1388 91),Z5400,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6977 u6 6),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7650,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z815,Z4688,Z815,Z815⟩,⟨Z1531,Z5845,Z1531,Z1531⟩,⟨Z2433,Z7089,Z2433,Z2433⟩,⟨(R u56 Z3269 56),Z7789,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3572,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1040 u68 68),(R Z4883 u8 8),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6341,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2656,Z7360,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z557 91),Z3826,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1229,Z5100,Z1229,Z1229⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6886 u6 6),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7503,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z738,Z4308,Z738,Z738⟩,⟨(R u27 Z1404 27),Z5474,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,(R Z6997 u6 6),Z2329,Z2329⟩,⟨(R u121 Z3132 121),Z7678,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4760 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1547,(R Z6060 u6 6),Z1547,Z1547⟩,⟨Z2449,Z7123,Z2449,Z2449⟩,⟨Z3291,Z7839,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R (R Z4789 u8 8) u36 36),Z920,Z920⟩,⟨(R u91 Z1591 91),(R Z6095 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),(R Z7151 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z382,Z3637,Z382,Z382⟩,⟨(R u85 Z1123 85),Z4959,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1847,(R Z6462 u104 104),Z1847,Z1847⟩,⟨Z2700,Z7406,Z2700,Z2700⟩⟩,⟨⟨Z647,Z3881,Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5177,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2164 u108 108),(R Z6927 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2942 121),Z7533,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z770,(R Z4516 u36 36),Z770,Z770⟩,⟨(R u85 Z1493 85),(R Z5665 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2376,(R Z7030 u6 6),Z2376,Z2376⟩,⟨Z3200,Z7719,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R Z4824 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1632,Z6237,Z1632,Z1632⟩,⟨(R Z2588 u118 118),Z7302,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨(R u74 Z486 74),Z3692,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1173,(R Z5018 u36 36),Z1173,Z1173⟩,⟨(R u101 Z1894 101),(R Z6501 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7439,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4048 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1363 27),Z5365,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2229 44),(R Z6950 u6 6),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),Z7634,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4592,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1514,(R Z5771 u36 36),Z1514,Z1514⟩,⟨Z2406,Z7072,Z2406,Z2406⟩,⟨Z3247,Z7758,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3510,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1011,(R (R Z4859 u8 8) u36 36),Z1011,Z1011⟩,⟨Z1654,Z6306,Z1654,Z1654⟩,⟨Z2639,Z7341,Z2639,Z2639⟩⟩,⟨⟨(R u74 Z509 74),Z3757,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1193,Z5074,Z1193,Z1193⟩,⟨(R u37 Z1969 37),(R Z6612 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R u54 Z2860 54) 56),(R Z7466 u104 104),(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨Z713,Z4184,Z713,Z713⟩,⟨(R u91 Z1392 91),Z5409,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R Z6982 u6 6),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3074,Z7655,Z3074,Z3074⟩⟩,⟨⟨Z820,Z4724,Z820,Z820⟩,⟨Z1535,Z5906,Z1535,Z1535⟩,⟨Z2437,Z7107,Z2437,Z2437⟩,⟨(R u56 Z3273 56),(R Z7804 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3579,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1072 85),(R Z4889 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1752,Z6356,Z1752,Z1752⟩,⟨(R u56 Z2665 56),Z7366,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u44 Z572 44),Z3832,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1238,Z5116,Z1238,Z1238⟩,⟨(R u121 Z2102 121),(R Z6891 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2878 56),Z7508,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z747,Z4348,Z747,Z747⟩,⟨(R u91 Z1424 91),Z5491,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,(R Z7003 u6 6),Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z7684,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4766 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1551,(R Z6064 u6 6),Z1551,Z1551⟩,⟨(R u44 Z2453 44),Z7128,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3309,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z896,(R Z4775 u8 8),Z896,Z896⟩,⟨(R u27 Z1559 27),(R (R Z6070 u6 6) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,Z7136,Z2471,Z2471⟩⟩,⟨⟨Z331,Z3603,Z331,Z331⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4903 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1763,Z6449,Z1763,Z1763⟩,⟨Z2682,(R Z7373 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),Z3859,(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨(R Z1249 u120 120),Z5131,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2122,(R Z6897 u6 6),Z2122,Z2122⟩,⟨(R u121 Z2930 121),Z7517,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z755,Z4428,Z755,Z755⟩,⟨(R u91 Z1429 91),Z5569,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2355 u38 38),(R (R Z7010 u6 6) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,Z7693,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z4797 u8 8),Z929,Z929⟩,⟨Z1606,Z6106,Z1606,Z1606⟩,⟨(R u54 Z2553 54),Z7163,(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3645,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1132,Z4982,Z1132,Z1132⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6474,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u101 Z2740 101),Z7424,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z665 u69 69),(R Z3988 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1330 u10 10),(R Z5237 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2207,(R Z6935 u6 6),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7544 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z775,Z4544,Z775,Z775⟩,⟨Z1503,(R Z5711 u36 36),Z1503,Z1503⟩,⟨Z2381,Z7054,Z2381,Z2381⟩,⟨(R Z3208 u118 118),Z7729,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3465,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z979 91),(R (R Z4839 u8 8) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1642,Z6258,Z1642,Z1642⟩,⟨Z2594,(R Z7312 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u74 Z496 74),Z3742,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1178 85),Z5033,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1901 101),Z6516,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2819,Z7447,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z702 74),Z4092,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1380 91),(R Z5379 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2239 44),(R Z6957 u6 6),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),Z7641,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z808,Z4652,Z808,Z808⟩,⟨Z1519,(R Z5780 u36 36),Z1519,Z1519⟩,⟨Z2420,Z7078,Z2420,Z2420⟩,⟨Z3260,(R Z7771 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3542,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨Z1028,(R (R Z4866 u8 8) u36 36),Z1028,Z1028⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6313,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2646,Z7347,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z541 91),Z3789,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1205 56),Z5085,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1974 37),(R Z6624 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2866 56),Z7478,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z721,Z4252,Z721,Z721⟩,⟨(R u27 Z1397 27),Z5443,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),(R Z6988 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),(R Z7663 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z825,(R (R Z4741 u8 8) u36 36),Z825,Z825⟩,⟨Z1540,(R Z6042 u6 6),Z1540,Z1540⟩,⟨(R u44 Z2442 44),Z7113,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3278 56),(R Z7811 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3314 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,(R Z4781 u8 8),Z906,Z906⟩,⟨(R u27 Z1570 27),(R Z6080 u6 6),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2485 u104 104),Z7141,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z336,Z3616,Z336,Z336⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4911 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1791,Z6454,Z1791,Z1791⟩,⟨Z2689,Z7386,Z2689,Z2689⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨(R Z1253 u120 120),(R Z5150 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2148,(R Z6918 u6 6),Z2148,Z2148⟩,⟨(R u121 Z2934 121),(R Z7523 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨Z1470,Z5596,Z1470,Z1470⟩,⟨Z2365,(R (R Z7015 u6 6) u104 104),Z2365,Z2365⟩,⟨(R u54 Z3178 54),Z7704,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,(R Z4804 u8 8),Z933,Z933⟩,⟨Z1621,Z6130,Z1621,Z1621⟩,⟨Z2570,Z7293,Z2570,Z2570⟩⟩,⟨⟨Z406,Z3663,Z406,Z406⟩,⟨(R Z1147 u118 118),Z4991,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1881 37),Z6485,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 (R u54 Z2754 54) 56),Z7429,(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4012 u8 8) u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u74 Z1347 74),(R Z5274 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2219 u108 108),(R Z6940 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),Z7555,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z787,(R Z4560 u36 36),Z787,Z787⟩,⟨Z1507,Z5737,Z1507,Z1507⟩,⟨Z2388,(R Z7060 u104 104),Z2388,Z2388⟩,⟨Z3219,(R Z7742 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3472,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R Z4847 u8 8),Z989,Z989⟩,⟨Z1647,(R Z6264 u104 104),Z1647,Z1647⟩,⟨Z2621,Z7332,Z2621,Z2621⟩⟩,⟨⟨(R u74 Z500 74),Z3747,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1183,Z5062,Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z6561,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2852,Z7452,Z2852,Z2852⟩⟩,⟨⟨Z706,Z4148,Z706,Z706⟩,⟨(R u91 Z1384 91),Z5390,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2246 44),(R Z6973 u6 6),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7646,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z812,Z4672,Z812,Z812⟩,⟨Z1528,Z5820,Z1528,Z1528⟩,⟨Z2430,Z7085,Z2430,Z2430⟩,⟨Z3265,Z7783,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z287,Z3563,Z287,Z287⟩,⟨Z1037,(R Z4875 u8 8),Z1037,Z1037⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6319 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2651,Z7352,Z2651,Z2651⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1216 56),Z5091,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1998 101),Z6665,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u54 Z2871 54) 56),Z7488,(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z729,Z4292,Z729,Z729⟩,⟨(R u27 Z1401 27),Z5462,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),(R (R Z6993 u6 6) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),Z7674,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z829,(R Z4757 u8 8),Z829,Z829⟩,⟨Z1544,(R Z6054 u6 6),Z1544,Z1544⟩,⟨(R u44 Z2446 44),Z7118,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u56 Z3282 56),Z7835,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,(R Z4785 u8 8),Z911,Z911⟩,⟨(R u91 Z1585 91),(R Z6088 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2499 57),(R Z7147 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3632,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u54 Z1110 54),Z4945,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1813,Z6459,Z1813,Z1813⟩,⟨(R Z2696 u120 120),Z7402,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z642,Z3875,Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5171,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2161 74),(R Z6923 u6 6),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2939 121),Z7529,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z765,Z4488,Z765,Z765⟩,⟨(R u85 Z1482 85),Z5636,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2371,(R Z7026 u6 6),Z2371,Z2371⟩,⟨Z3194,(R Z7710 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),(R Z4814 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,Z6150,Z1629,Z1629⟩,⟨Z2582,Z7298,Z2582,Z2582⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3689,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1158,(R Z5014 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z6490,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7434,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z681,(R Z4024 u8 8),Z681,Z681⟩,⟨(R u74 Z1352 74),Z5354,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2224 44),(R Z6945 u6 6),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2956 57),Z7563,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4580 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,(R Z5765 u36 36),Z1511,Z1511⟩,⟨Z2401,Z7068,Z2401,Z2401⟩,⟨Z3240,(R Z7747 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u4 Z1005 4),(R Z4856 u8 8),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1651,Z6302,Z1651,Z1651⟩,⟨Z2630,Z7337,Z2630,Z2630⟩⟩,⟨⟨(R u74 Z506 74),Z3753,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1188 85),Z5071,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1960 37),(R Z6606 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2856 u120 120),(R Z7462 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z710 74),Z4164,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1389 91),Z5401,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R Z6978 u6 6),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7651,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z817,Z4692,Z817,Z817⟩,⟨Z1532,Z5850,Z1532,Z1532⟩,⟨Z2434,Z7090,Z2434,Z2434⟩,⟨Z3270,Z7792,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3574,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1041 u68 68),(R Z4886 u8 8),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6343,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2658 56),Z7361,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3828,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5104,Z1232,Z1232⟩,⟨(R u57 Z2067 57),(R Z6887 u6 6),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R Z7504 u104 104),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z739,Z4320,Z739,Z739⟩,⟨(R u91 Z1421 91),Z5478,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,(R Z6999 u6 6),Z2341,Z2341⟩,⟨(R u121 Z3136 121),Z7680,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4761 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,(R Z6061 u6 6),Z1548,Z1548⟩,⟨Z2450,Z7124,Z2450,Z2450⟩,⟨Z3293,Z7844,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4792 u8 8),Z921,Z921⟩,⟨(R u91 Z1592 91),(R Z6096 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z7158,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z387,Z3639,Z387,Z387⟩,⟨(R u85 Z1124 85),Z4963,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6463 u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7407,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z654,Z3883,Z654,Z654⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5199,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,(R Z6928 u6 6),Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z7535,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z771,Z4520,Z771,Z771⟩,⟨Z1496,Z5675,Z1496,Z1496⟩,⟨Z2377,(R Z7032 u6 6),Z2377,Z2377⟩,⟨Z3203,Z7722,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3449,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z970 91),(R Z4826 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,Z6246,Z1635,Z1635⟩,⟨(R Z2589 u118 118),Z7303,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R u74 Z488 74),Z3696,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1174 u21 21),Z5021,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1895 101),(R Z6502 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,Z7440,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z698 74),Z4052,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1364 27),Z5370,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2230 44),(R (R Z6951 u6 6) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),(R Z7635 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4596,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1515,(R Z5772 u36 36),Z1515,Z1515⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,⟨Z3251,Z7761,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3512,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨Z1016,(R (R Z4860 u8 8) u36 36),Z1016,Z1016⟩,⟨Z1655,Z6307,Z1655,Z1655⟩,⟨Z2641,Z7342,Z2641,Z2641⟩⟩,⟨⟨(R u74 Z510 74),Z3763,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1194,Z5077,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R Z6614 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R Z7467 u104 104),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨(R u74 Z714 74),Z4188,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1393 91),Z5431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z6983 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3089,Z7658,Z3089,Z3089⟩⟩,⟨⟨Z821,Z4728,Z821,Z821⟩,⟨Z1536,(R Z6030 u6 6),Z1536,Z1536⟩,⟨Z2438,Z7108,Z2438,Z2438⟩,⟨Z3274,(R Z7806 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3589,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1073 85),(R Z4891 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1759,Z6362,Z1759,Z1759⟩,⟨Z2675,Z7368,Z2675,Z2675⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z3835,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1239,Z5120,Z1239,Z1239⟩,⟨(R u121 Z2106 121),(R Z6892 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2879 56),Z7510,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z751,Z4364,Z751,Z751⟩,⟨(R u91 Z1425 91),Z5492,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),(R Z7004 u6 6),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z7687,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4768 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1552,(R Z6065 u6 6),Z1552,Z1552⟩,⟨(R u44 Z2454 44),(R Z7129 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3311 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R Z4776 u8 8),Z898,Z898⟩,⟨(R u27 Z1560 27),(R (R Z6071 u6 6) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R Z7137 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z332,Z3613,Z332,Z332⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4904,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨Z2683,(R Z7375 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u74 Z592 74),Z3860,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1250 u120 120),Z5136,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u44 Z2128 44),(R Z6899 u6 6),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2931 121),Z7518,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z757,(R Z4432 u36 36),Z757,Z757⟩,⟨(R u91 Z1430 91),Z5570,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,(R (R Z7011 u6 6) u104 104),Z2356,Z2356⟩,⟨(R u54 Z3172 54),Z7695,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R Z4800 u8 8),Z930,Z930⟩,⟨Z1609,Z6110,Z1609,Z1609⟩,⟨(R u54 Z2554 54),Z7168,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨(R Z403 u104 104),Z3647,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1133,Z4983,Z1133,Z1133⟩,⟨(R u37 Z1878 37),Z6476,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7425,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z666 u69 69),(R Z3996 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1331 u10 10),Z5241,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2209,(R Z6936 u6 6),Z2209,Z2209⟩,⟨(R u57 Z2948 57),(R Z7545 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨Z1504,(R Z5714 u36 36),Z1504,Z1504⟩,⟨Z2382,Z7056,Z2382,Z2382⟩,⟨(R Z3209 u118 118),Z7732,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3469,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z980 91),(R Z4840 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,Z6259,Z1643,Z1643⟩,⟨Z2600,Z7315,Z2600,Z2600⟩⟩,⟨⟨(R u74 Z497 74),Z3743,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1180,Z5036,Z1180,Z1180⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6538 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2821,Z7448,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z703 74),Z4096,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1381 91),Z5382,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2242 44),(R Z6958 u6 6),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),Z7642,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,Z4664,Z809,Z809⟩,⟨Z1524,Z5789,Z1524,Z1524⟩,⟨Z2421,Z7080,Z2421,Z2421⟩,⟨Z3262,(R Z7772 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3543,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1030,(R (R Z4867 u8 8) u36 36),Z1030,Z1030⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6315,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2647,Z7348,Z2647,Z2647⟩⟩,⟨⟨(R u91 Z544 91),Z3792,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,Z5086,Z1206,Z1206⟩,⟨(R u101 Z1995 101),(R Z6626 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2867 56),Z7481,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z724,Z4272,Z724,Z724⟩,⟨(R u27 Z1398 27),Z5447,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),(R Z6990 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3102 u108 108),(R Z7665 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z826,(R Z4744 u8 8),Z826,Z826⟩,⟨Z1541,(R Z6044 u6 6),Z1541,Z1541⟩,⟨Z2443,Z7114,Z2443,Z2443⟩,⟨(R u56 Z3279 56),(R Z7813 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3315 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,(R Z4782 u8 8),Z908,Z908⟩,⟨(R u27 Z1571 27),(R Z6082 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7143,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z347 u69 69),Z3617,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1095,Z4924,Z1095,Z1095⟩,⟨Z1799,Z6456,Z1799,Z1799⟩,⟨Z2693,Z7393,Z2693,Z2693⟩⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5151 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2150 74),(R Z6920 u6 6),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2935 121),Z7525,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨(R u85 Z1475 85),Z5601,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2366,(R Z7022 u6 6),Z2366,Z2366⟩,⟨Z3181,(R Z7706 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z934,(R Z4806 u8 8),Z934,Z934⟩,⟨Z1622,Z6136,Z1622,Z1622⟩,⟨Z2571,Z7295,Z2571,Z2571⟩⟩,⟨⟨(R Z429 u10 10),Z3665,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1148,Z5005,Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z6486,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 (R u54 Z2755 54) 56),Z7430,(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z671,(R Z4016 u8 8),Z671,Z671⟩,⟨Z1348,Z5282,Z1348,Z1348⟩,⟨(R Z2220 u108 108),(R Z6941 u6 6),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z7557,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z790,(R Z4564 u36 36),Z790,Z790⟩,⟨Z1508,Z5751,Z1508,Z1508⟩,⟨Z2389,Z7064,Z2389,Z2389⟩,⟨Z3233,(R Z7743 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3475,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u4 Z992 4),(R Z4848 u8 8),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1648,Z6270,Z1648,Z1648⟩,⟨Z2623,Z7333,Z2623,Z2623⟩⟩,⟨⟨(R u74 Z501 74),Z3749,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1184,(R Z5063 u36 36),Z1184,Z1184⟩,⟨(R (R Z1957 u104 104) u118 118),Z6564,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R Z2853 u120 120),(R Z7453 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z707,(R Z4152 u36 36),Z707,Z707⟩,⟨(R u91 Z1385 91),Z5394,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6974 u6 6) u104 104),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7647,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z813,Z4676,Z813,Z813⟩,⟨Z1529,Z5821,Z1529,Z1529⟩,⟨Z2431,Z7086,Z2431,Z2431⟩,⟨(R u56 Z3266 56),Z7785,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3564,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1038 u68 68),(R Z4876 u8 8),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6320 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2652 56),(R Z7354 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1219 56),(R Z5092 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1999 101),Z6696,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u54 Z2872 54) 56),Z7501,(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z732,Z4296,Z732,Z732⟩,⟨(R u27 Z1402 27),(R Z5466 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R Z6995 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),Z7676,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z830,(R (R Z4758 u8 8) u36 36),Z830,Z830⟩,⟨Z1545,(R Z6055 u6 6),Z1545,Z1545⟩,⟨(R u44 Z2447 44),Z7119,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3283,Z7836,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,(R Z4787 u8 8),Z914,Z914⟩,⟨(R u91 Z1586 91),(R Z6093 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R Z7148 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z352 u69 69),Z3633,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u54 Z1113 54),(R Z4956 u36 36),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1814,Z6460,Z1814,Z1814⟩,⟨(R Z2698 u120 120),(R Z7403 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z643,Z3879,Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5172,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2162 74),(R (R Z6924 u6 6) u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2940 121),Z7530,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z766,Z4504,Z766,Z766⟩,⟨Z1483,Z5656,Z1483,Z1483⟩,⟨Z2372,(R Z7027 u6 6),Z2372,Z2372⟩,⟨Z3196,(R Z7711 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3443,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z954 27),(R Z4815 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1630,Z6161,Z1630,Z1630⟩,⟨Z2583,(R Z7299 u104 104),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z443 65),Z3690,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1167,(R Z5015 u36 36),Z1167,Z1167⟩,⟨(R u101 Z1891 101),Z6491,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u54 Z2766 54) 56),(R Z7436 u104 104),(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z687,(R Z4040 u8 8),Z687,Z687⟩,⟨(R u74 Z1353 74),(R Z5363 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2226 44),(R Z6947 u6 6),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),Z7566,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4584 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,(R Z5767 u36 36),Z1512,Z1512⟩,⟨Z2403,Z7070,Z2403,Z2403⟩,⟨Z3245,Z7755,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u4 Z1008 4),(R Z4857 u8 8),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1652,Z6304,Z1652,Z1652⟩,⟨Z2632,Z7338,Z2632,Z2632⟩⟩,⟨⟨(R u74 Z507 74),Z3754,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1189 85),Z5072,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1961 37),(R Z6608 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2857 u120 120),(R Z7463 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z711,Z4168,Z711,Z711⟩,⟨(R u91 Z1390 91),Z5403,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R Z6980 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7652 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z818,Z4700,Z818,Z818⟩,⟨Z1533,Z5851,Z1533,Z1533⟩,⟨Z2435,Z7091,Z2435,Z2435⟩,⟨Z3271,Z7796,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3575,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1069 85),(R Z4887 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6346,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2660 56),(R Z7362 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z560,Z3829,Z560,Z560⟩,⟨Z1233,(R Z5105 u36 36),Z1233,Z1233⟩,⟨(R u121 Z2093 121),(R Z6889 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2876 56),Z7506,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z742,Z4328,Z742,Z742⟩,⟨(R u91 Z1422 91),Z5479,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z7000 u6 6),Z2342,Z2342⟩,⟨(R u121 Z3137 121),Z7681,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4762 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1549,(R Z6062 u6 6),Z1549,Z1549⟩,⟨Z2451,Z7126,Z2451,Z2451⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R Z4793 u8 8),Z924,Z924⟩,⟨(R u91 Z1596 91),(R Z6097 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z7159,Z2537,Z2537⟩⟩,⟨⟨Z393,Z3641,Z393,Z393⟩,⟨(R u85 Z1126 85),Z4972,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6464 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7409,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z656,Z3884,Z656,Z656⟩,⟨Z1307,Z5202,Z1307,Z1307⟩,⟨(R u44 Z2171 44),(R Z6930 u6 6),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2944 121),(R Z7540 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z772,Z4524,Z772,Z772⟩,⟨Z1500,Z5677,Z1500,Z1500⟩,⟨Z2378,(R Z7033 u6 6),Z2378,Z2378⟩,⟨(R Z3205 u118 118),Z7725,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3454,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z971 91),(R Z4827 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1636,Z6250,Z1636,Z1636⟩,⟨(R Z2590 u118 118),Z7305,(R Z2590 u118 118),(R Z2590 u118 118)⟩⟩,⟨⟨(R u74 Z489 74),Z3726,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u85 Z1175 85),Z5022,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1896 101),(R Z6503 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2811 56),Z7442,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z699,Z4080,Z699,Z699⟩,⟨(R u27 Z1377 27),(R Z5374 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2233 44),(R Z6953 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),Z7637,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z805,Z4616,Z805,Z805⟩,⟨Z1516,(R Z5773 u36 36),Z1516,Z1516⟩,⟨Z2414,(R Z7074 u104 104),Z2414,Z2414⟩,⟨Z3257,Z7765,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3536,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨Z1019,(R (R Z4861 u8 8) u36 36),Z1019,Z1019⟩,⟨Z1656,Z6309,Z1656,Z1656⟩,⟨Z2642,Z7343,Z2642,Z2642⟩⟩,⟨⟨(R u74 Z511 74),Z3784,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1199,(R Z5078 u36 36),Z1199,Z1199⟩,⟨(R u37 Z1971 37),(R Z6616 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7474,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4216 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨(R u37 Z2291 37),(R (R Z6984 u6 6) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3096,Z7659,Z3096,Z3096⟩⟩,⟨⟨Z822,Z4732,Z822,Z822⟩,⟨Z1537,(R Z6032 u6 6),Z1537,Z1537⟩,⟨Z2439,Z7109,Z2439,Z2439⟩,⟨(R u56 Z3275 56),(R Z7807 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3596,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1077 85),(R Z4895 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1760,(R Z6370 u104 104),Z1760,Z1760⟩,⟨Z2676,Z7369,Z2676,Z2676⟩⟩,⟨⟨(R u4 Z582 4),Z3837,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1241,Z5125,Z1241,Z1241⟩,⟨Z2112,(R (R Z6893 u6 6) u104 104),Z2112,Z2112⟩,⟨(R u56 Z2884 56),Z7511,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z752,(R Z4384 u36 36),Z752,Z752⟩,⟨(R u91 Z1426 91),(R Z5542 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),(R Z7005 u6 6),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),(R Z7689 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z883,(R Z4769 u8 8),Z883,Z883⟩,⟨Z1553,(R Z6067 u6 6),Z1553,Z1553⟩,⟨Z2455,Z7131,Z2455,Z2455⟩,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3312 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,(R Z4777 u8 8),Z901,Z901⟩,⟨(R u27 Z1565 27),(R (R Z6072 u6 6) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7139,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z334,Z3614,Z334,Z334⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4906,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1787 u36 36),Z6451,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R Z7376 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u74 Z603 74),Z3861,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1251 u120 120),Z5141,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2129 44),(R Z6900 u6 6),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2932 121),Z7521,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,Z4444,Z758,Z758⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2361,(R (R Z7012 u6 6) u104 104),Z2361,Z2361⟩,⟨(R u54 Z3173 54),Z7696,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z4801 u8 8),Z931,Z931⟩,⟨Z1618,Z6122,Z1618,Z1618⟩,⟨Z2557,Z7169,Z2557,Z2557⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3651,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1135,Z4984,Z1135,Z1135⟩,⟨(R u37 Z1879 37),Z6478,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7426 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4004 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,(R Z5269 u36 36),Z1344,Z1344⟩,⟨Z2214,(R Z6937 u6 6),Z2214,Z2214⟩,⟨(R u57 Z2949 57),Z7552,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z777,Z4552,Z777,Z777⟩,⟨Z1505,Z5735,Z1505,Z1505⟩,⟨Z2383,Z7057,Z2383,Z2383⟩,⟨(R Z3210 u118 118),(R Z7733 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3470,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),(R Z4842 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1644,Z6260,Z1644,Z1644⟩,⟨Z2613,Z7316,Z2613,Z2613⟩⟩,⟨⟨(R u74 Z498 74),Z3745,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1181,Z5039,Z1181,Z1181⟩,⟨(R u101 Z1936 101),(R Z6540 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2824,Z7449,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z704 74),Z4127,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1382 91),Z5383,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6971 u6 6),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7643,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z810,Z4668,Z810,Z810⟩,⟨Z1526,Z5793,Z1526,Z1526⟩,⟨Z2427,Z7081,Z2427,Z2427⟩,⟨Z3263,(R Z7774 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3547,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1033,(R Z4869 u8 8),Z1033,Z1033⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6317 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2648 56),Z7349,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3810,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1208 56),Z5089,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1996 101),(R Z6628 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2869 56),Z7482,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z726,(R Z4276 u36 36),Z726,Z726⟩,⟨(R u27 Z1399 27),Z5452,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),(R Z6991 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3103 u108 108),(R Z7666 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z827,(R Z4748 u8 8),Z827,Z827⟩,⟨Z1542,(R Z6048 u6 6),Z1542,Z1542⟩,⟨Z2444,Z7116,Z2444,Z2444⟩,⟨Z3280,(R Z7814 u104 104),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3316 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R Z4783 u8 8),Z909,Z909⟩,⟨(R u91 Z1580 91),(R Z6084 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7144,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z348 u69 69),Z3619,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1106,Z4937,Z1106,Z1106⟩,⟨Z1801,Z6457,Z1801,Z1801⟩,⟨(R Z2694 u120 120),Z7399,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z621,Z3873,Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5155 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2152 74),(R Z6921 u6 6),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2936 121),Z7526,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z763,(R Z4476 u36 36),Z763,Z763⟩,⟨Z1476,Z5606,Z1476,Z1476⟩,⟨Z2367,(R Z7023 u6 6),Z2367,Z2367⟩,⟨Z3187,(R Z7707 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3390,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,(R Z4810 u8 8),Z935,Z935⟩,⟨Z1626,(R Z6138 u104 104),Z1626,Z1626⟩,⟨Z2577,Z7296,Z2577,Z2577⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3666,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1154,Z5010,Z1154,Z1154⟩,⟨(R (R u37 Z1888 37) u38 38),Z6488,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R u54 Z2757 54) 56),Z7432,(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z674,(R Z4020 u8 8),Z674,Z674⟩,⟨(R u74 Z1350 74),Z5320,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2221 u108 108),(R Z6942 u6 6),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),Z7559,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z793,(R Z4568 u36 36),Z793,Z793⟩,⟨Z1509,(R Z5755 u36 36),Z1509,Z1509⟩,⟨Z2392,Z7066,Z2392,Z2392⟩,⟨Z3237,(R Z7744 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u4 Z1001 4),(R (R Z4849 u8 8) u36 36),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1649,Z6274,Z1649,Z1649⟩,⟨Z2626,Z7334,Z2626,Z2626⟩⟩,⟨⟨(R u74 Z504 74),Z3750,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1186 85),Z5065,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1958,(R Z6570 u104 104),Z1958,Z1958⟩,⟨(R Z2854 u120 120),Z7455,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z708 74),Z4156,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1387 91),Z5397,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6976 u6 6),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7648,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z814,Z4684,Z814,Z814⟩,⟨Z1530,Z5840,Z1530,Z1530⟩,⟨Z2432,(R Z7087 u104 104),Z2432,Z2432⟩,⟨Z3268,Z7786,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3568,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1039 u68 68),(R Z4882 u8 8),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨(R u56 Z2654 56),Z7358,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1222 u8 8),Z5096,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2000 101),(R Z6885 u6 6),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7502,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z733,Z4304,Z733,Z733⟩,⟨(R u27 Z1403 27),(R Z5467 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R Z6996 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z7677,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4759 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1546,(R Z6056 u6 6),Z1546,Z1546⟩,⟨(R u44 Z2448 44),(R Z7120 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u56 Z3284 56),Z7838,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,(R Z4788 u8 8),Z918,Z918⟩,⟨(R u91 Z1590 91),(R Z6094 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),(R Z7150 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z381,Z3635,Z381,Z381⟩,⟨(R u85 Z1122 85),Z4957,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1817,(R Z6461 u104 104),Z1817,Z1817⟩,⟨(R Z2699 u120 120),Z7405,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z644,Z3880,Z644,Z644⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5176,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2163 74),(R Z6926 u6 6),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2941 121),(R Z7531 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z768,Z4512,Z768,Z768⟩,⟨(R u85 Z1487 85),Z5661,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2374,(R Z7029 u6 6),Z2374,Z2374⟩,⟨Z3197,Z7718,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),(R (R Z4816 u8 8) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,Z6162,Z1631,Z1631⟩,⟨Z2587,Z7301,Z2587,Z2587⟩⟩,⟨⟨(R u65 Z447 65),Z3691,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1170 u21 21),(R Z5016 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1892 101),Z6492,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7438,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R Z4044 u8 8),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1355,Z5364,Z1355,Z1355⟩,⟨(R u44 Z2227 44),(R Z6949 u6 6),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),Z7633,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4588 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,(R Z5768 u36 36),Z1513,Z1513⟩,⟨Z2404,Z7071,Z2404,Z2404⟩,⟨Z3246,Z7757,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3508,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u4 Z1009 4),(R Z4858 u8 8),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1653,Z6305,Z1653,Z1653⟩,⟨Z2633,Z7339,Z2633,Z2633⟩⟩,⟨⟨(R u74 Z508 74),Z3756,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1190 85),Z5073,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1962 37),(R Z6610 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2858,(R Z7464 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z712,Z4180,Z712,Z712⟩,⟨(R u91 Z1391 91),Z5405,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),(R Z6981 u6 6),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3052,Z7654,Z3052,Z3052⟩⟩,⟨⟨Z819,Z4704,Z819,Z819⟩,⟨Z1534,Z5854,Z1534,Z1534⟩,⟨(R u44 Z2436 44),Z7093,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u56 Z3272 56),(R Z7803 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z300,Z3577,Z300,Z300⟩,⟨(R u85 Z1070 85),(R Z4888 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1737 u38 38),Z6354,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2662,Z7365,Z2662,Z2662⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨Z1235,Z5115,Z1235,Z1235⟩,⟨(R u121 Z2096 121),(R Z6890 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2877 56),Z7507,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z744,(R Z4332 u36 36),Z744,Z744⟩,⟨(R u91 Z1423 91),Z5488,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R (R Z7001 u6 6) u104 104),Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z7683,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4765 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,(R Z6063 u6 6),Z1550,Z1550⟩,⟨(R u44 Z2452 44),Z7127,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R Z4794 u8 8),Z927,Z927⟩,⟨(R u91 Z1597 91),(R Z6099 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z7161,Z2541,Z2541⟩⟩,⟨⟨(R Z400 u68 68),Z3642,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u85 Z1127 85),Z4980,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6470,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7410,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z660,Z3886,Z660,Z660⟩,⟨Z1322,Z5215,Z1322,Z1322⟩,⟨(R u44 Z2175 44),(R Z6932 u6 6),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2945 121),(R Z7541 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z773,Z4528,Z773,Z773⟩,⟨Z1501,Z5691,Z1501,Z1501⟩,⟨Z2379,(R Z7036 u6 6),Z2379,Z2379⟩,⟨(R Z3206 u118 118),Z7726,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z973 91),(R Z4831 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1640,Z6254,Z1640,Z1640⟩,⟨(R Z2592 u118 118),Z7308,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u74 Z492 74),Z3727,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1176 85),Z5026,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),(R Z6504 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2813 56),Z7443,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z700,(R Z4084 u36 36),Z700,Z700⟩,⟨(R u91 Z1378 91),(R Z5376 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2235 44),(R Z6954 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),Z7638,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z806,Z4624,Z806,Z806⟩,⟨Z1517,(R Z5774 u36 36),Z1517,Z1517⟩,⟨Z2415,Z7076,Z2415,Z2415⟩,⟨Z3258,Z7768,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),Z3539,(R (R u4 Z165 4) u36 36),(R (R u4 Z165 4) u36 36)⟩,⟨Z1022,(R (R Z4862 u8 8) u36 36),Z1022,Z1022⟩,⟨Z1657,Z6310,Z1657,Z1657⟩,⟨Z2644,Z7344,Z2644,Z2644⟩⟩,⟨⟨(R u27 Z518 27),Z3786,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5081,Z1201,Z1201⟩,⟨(R u37 Z1972 37),(R Z6621 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7475,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨(R u74 Z716 74),Z4227,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1395 27),Z5436,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R Z6986 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),(R Z7661 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z823,(R Z4738 u8 8),Z823,Z823⟩,⟨Z1538,(R Z6038 u6 6),Z1538,Z1538⟩,⟨(R u44 Z2440 44),(R Z7110 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3276,(R Z7808 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3598,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1083 85),(R Z4901 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1761,(R Z6372 u104 104),Z1761,Z1761⟩,⟨Z2677,(R Z7371 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z3854,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1244,Z5127,Z1244,Z1244⟩,⟨Z2117,(R Z6895 u6 6),Z2117,Z2117⟩,⟨(R u57 Z2923 57),Z7512,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z753,Z4412,Z753,Z753⟩,⟨(R u91 Z1427 91),(R Z5543 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),(R Z7007 u6 6),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),Z7691,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z887,(R Z4770 u8 8),Z887,Z887⟩,⟨(R u27 Z1554 27),(R Z6068 u6 6),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,Z7133,Z2464,Z2464⟩,Z3303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37039 ok37039)
