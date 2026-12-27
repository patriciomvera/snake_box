import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s27927 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7896161310237346398232) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 936857586157355078) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 140752387571806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1026927927893983260) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 1008916278297755678) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 7305757404690416893960) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9372081034554964132026) (lf 8191345250811324891172) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8117414157133615939724) (lf 1026916381881040942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138589) (lf 9150593972437638709312) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 846753699786473484) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590897) (lf 8707863122861712195676) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 99517413531813) (lf 963886881576763476) (lf 99517413531813) (lf 99517413531813)) (node (lf 179227241070663) (lf 806234502648332300) (lf 179227241070663) (lf 179227241070663)) (node (lf 1117020815994978472) (lf 936826793187901454) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375413))) (node (node (node (lf 565285) (lf 3416479) (lf 565285) (lf 565285)) (node (lf 12953428137) (lf 756690506821730332) (lf 12953428137) (lf 12953428137)) (node (lf 16376307922) (lf 8117197971152999383048) (lf 16376307922) (lf 16376307922)) (node (lf 8121131109) (lf 846761396904886298) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 6936615359831718608908) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768189) (lf 1071986461069115434) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365609119) (lf 107214464221236) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 1026943873765376096) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 1044912086343778316) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969569)) (node (node (lf 11745419399) (lf 1144031966183538774) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 135799216046094) (lf 876635) (lf 876635)) (node (lf 13429788193594314408036) (lf 140747824168986) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408193))) (node (node (node (lf 900812294652502150) (lf 878300893584719896) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103916265447589) (lf 8264979100320919928860) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967255) (lf 84671522357256) (lf 8120967255) (lf 8120967255)) (node (lf 16443547861) (lf 87965493968928) (lf 16443547861) (lf 16443547861))) (node (node (lf 1270064576834273307) (lf 109964250382376) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 35738222026805) (lf 9298023798844391161900) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 120955675049996) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345000124) (lf 999913472794427460) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528793625) (lf 1144021520219095098) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 1144050658216755320) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 8560280119092047478796) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 101716168319113) (lf 1117018061242564708) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478226382986) (lf 15973376110) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129856929839) (lf 15972810794) (lf 62129856929839) (lf 62129856929839)) (lf 3178833))) (node (node (node (lf 9597722761) (lf 878288799225069596) (lf 9597722761) (lf 9597722761)) (node (lf 2023609) (lf 9298167905236374257692) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 7305604282303086018568) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284712) (lf 9445723845626832846880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477261) (lf 109962706640940) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 1144024268595511348) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 6936696424625011425292) (lf 70925010214945) (lf 70925010214945)) (node (lf 140203773386943) (lf 8117504250012521594950) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813469) (lf 1144019867797536832) (lf 15100813469) (lf 15100813469)) (node (lf 106115557171361) (lf 9150621013826612281444) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738601) (lf 120955809267726) (lf 66527500738601) (lf 66527500738601)) (lf 3490077)) (node (node (lf 33538124849165) (lf 1144050654123114616) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448519) (lf 990895284127760444) (lf 14027448519) (lf 14027448519)) (node (lf 62129856946257) (lf 15838576708) (lf 62129856946257) (lf 62129856946257)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 9150548914451132366872) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 1062970470351863900) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 6051252716781923729434) (lf 2007251) (lf 2007251))) (node (node (lf 5838675991) (lf 1116978478823964700) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 900814494748737576) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 1044909887320522760) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 103358656905258) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18144022454287) (lf 1116999921649516590) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 1135012667536048192) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 990868890009813004) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 8781713156148537688168) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 810742502202319010) (lf 1035944475614822484) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486430125394151096454) (lf 846775145632071692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 1152999578522910734) (lf 7449960491) (lf 7449960491)) (lf 3506485))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 105564794618024) (lf 7084324429206577840156) (lf 105564794618024) (lf 105564794618024)) (node (lf 6376054855) (lf 8781280757807751200776) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 1044919782925172762) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 1026927928028200990) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665770) (lf 1035920280788975656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162911) (lf 8117206980551277395980) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 1044938474622844988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592731) (lf 878307492936286266) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 1135030264822464608) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611234) (lf 7674737324360576057356) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751809)) (node (node (lf 1384489) (lf 123154631360608) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 1466410) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 120957017227296) (lf 139104127639781) (lf 139104127639781)) (lf 3547567))) (node (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 864776897878818844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256153) (lf 103363220307976) (lf 6510256153) (lf 6510256153)) (node (lf 1040503) (lf 8117414157129253093408) (lf 1040503) (lf 1040503))) (node (node (lf 6862900449933387776138) (lf 1026913083346157608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 1135001672419770412) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 130851279847436) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 999920069864292420) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 963877535526600768) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 8560289126291302236172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293453)) (node (node (lf 15637749897) (lf 1144039659006836836) (lf 15637749897) (lf 15637749897)) (node (lf 14832738445) (lf 990890334647713818) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324271) (lf 114361826410556) (lf 69826438324271) (lf 69826438324271)) (lf 3293521))) (node (node (node (lf 1712271) (lf 878300893853155356) (lf 1712271) (lf 1712271)) (node (lf 1564839) (lf 1035913683719208988) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 9445426594857286320136) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 846766893926006820) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478164998020239958042) (lf 1026915282369413164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 95509714830349899516968988) (lf 1035937877941076026) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490641) (lf 8117288045344570212364) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 8707854103567829532742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075617) (lf 123158725681248) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728417) (lf 1144050653250650224) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659625) (lf 130851414065166) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)) (node (node (lf 11068532865973856059428) (lf 8264843990133075312664) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13893165199) (lf 135802974158916) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 127556637229126) (lf 70926084186217) (lf 70926084186217)) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 1134990677303492632) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 5239505895649074839560) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8560009910810986151962) (lf 2056419) (lf 2056419))) (node (node (lf 10268893319) (lf 878294296917508126) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 8265006128515753967656) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 8191345235418162102280) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68726792364093) (lf 120952453627946) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915351) (lf 878307492533633076) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905906333) (lf 9372081002112122585152) (lf 139100905906333) (lf 139100905906333)) (node (lf 57731139018789) (lf 846753700323491852) (lf 57731139018789) (lf 57731139018789)) (lf 70926620958785)) (node (node (lf 1026919682631073957) (lf 1144030866671910996) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035209) (lf 1112497969007476748) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943843) (lf 8707854072781503954958) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 9297933718055750565916) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 5903597689503081414664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 8707854079378573721626) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635278472) (lf 1144001176099864606) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393243) (lf 7084360466799689891884) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 84671790792716) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 936857579513495620) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191075032088930599054) (lf 963877535123947578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 1117018065336205412) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611172) (lf 8781541968785162420236) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 1157564759124410560)) (node (node (lf 10920940896786378424328) (lf 1135030260728823904) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1794255) (lf 13289021510) (lf 1794255) (lf 1794255)) (node (lf 130307497500845) (lf 114360215797796) (lf 130307497500845) (lf 130307497500845)) (lf 3162439))) (node (node (node (lf 918828892453707914) (lf 1026904287253135384) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 516153) (lf 109961632677916) (lf 516153) (lf 516153)) (node (lf 1549291054145634328) (lf 120955406614536) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089207) (lf 936836688792551456) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539877081226) (lf 1116999921246863400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 1144024268192858158) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 693631311247785996) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634616894) (lf 1153042459476590660) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805829785) (lf 1026927930309902400) (lf 10805829785) (lf 10805829785)) (node (lf 96718788228421268288241696) (lf 1035951067114553440) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243941) (lf 9445777877827245113356) (lf 62129454243941) (lf 62129454243941)) (lf 3244303)) (node (node (lf 1342130966965354539) (lf 1135033563021803622) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7449747535) (lf 135800692441124) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 129754989428796) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3178845))) (node (node (node (lf 1712269) (lf 109961632899100) (lf 1712269) (lf 1712269)) (node (lf 2023591) (lf 1144000075715706908) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 8117288043145546956808) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 846766894463025188) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186381) (lf 1116999921515298860) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 1135009369001164858) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474209) (lf 9445453618654073847820) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 9445777909713082318918) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1351717) (lf 126457260564582) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 16577003528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 8117306060842591354894) (lf 136904835899593) (lf 136904835899593)) (lf 3457321)) (node (node (lf 12684992653) (lf 810731503327019032) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 135804584968260) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242088) (lf 129756331606096) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861)))) (node (node (node (node (lf 303113) (lf 3539321) (lf 303113) (lf 303113)) (node (lf 1433773) (lf 900812294920142876) (lf 1433773) (lf 1433773)) (node (lf 7852433477) (lf 630578717441228808) (lf 7852433477) (lf 7852433477)) (node (lf 1728691) (lf 8117306067439661121562) (lf 1728691) (lf 1728691))) (node (node (lf 10671546503) (lf 837756401438113822) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 109962437984296) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 8781650052977196253192) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 1062963868517138474) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521357615255) (lf 1008913530995081268) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 1144030867007455316) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 107598678076773038304280612) (lf 891789696731480076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 116061638510494949099438144)) (node (node (lf 6912598055) (lf 1035945575126450262) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325832) (lf 1112510063635562508) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930661) (lf 103364428267546) (lf 68727060930661) (lf 68727060930661)) (lf 3506491))) (node (node (node (lf 11342651529) (lf 711652313336627224) (lf 11342651529) (lf 11342651529)) (node (lf 11363464596172608782372) (lf 810733702350274588) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076798001593970114710) (lf 8117206978352254140424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 8117306070738196004896) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738724379) (lf 878300894658461736) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 900822191598682156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 103363488743436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664395965) (lf 1062958370958917700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 1035935129162006586) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1144040762612105318) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 8560226075896518934540) (lf 131407277777123) (lf 131407277777123)) (lf 1157563659344150720)) (node (node (lf 15637749927) (lf 1035953267949748324) (lf 15637749927) (lf 15637749927)) (node (lf 1925315) (lf 15570722920) (lf 1925315) (lf 1925315)) (node (lf 1135037413930401964) (lf 130852890460196) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342663))) (node (node (node (lf 148439304617999) (lf 1116999920173121560) (lf 148439304617999) (lf 148439304617999)) (node (lf 1515699) (lf 8265096193911231774748) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 130851011411976) (lf 6376087579) (lf 6376087579)) (node (lf 8658034793) (lf 1062937480237973536) (lf 8658034793) (lf 8658034793))) (node (node (lf 51129505521691) (lf 810742500255236140) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 9297996781644673400884) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 8191048000041778364428) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887615) (lf 1062977062656868420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575613) (lf 1144037459111051360) (lf 12953575613) (lf 12953575613)) (node (lf 62129454243881) (lf 90169483231246) (lf 62129454243881) (lf 62129454243881)) (lf 3162395)) (node (node (lf 59926403964965) (lf 138551552344176) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302181903) (lf 12013043754) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712428351662) (lf 13959299140) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3293533))) (node (node (node (lf 1712289) (lf 963877533110681628) (lf 1712289) (lf 1712289)) (node (lf 4362543157) (lf 8264898036627138740254) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 738665110243147784) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 990882084149559332) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 878304193596047406) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 1144024269400817728) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397716005126304) (lf 7674584201973245181964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023808577) (lf 9445723872015111913552) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894308389) (lf 136352865214584) (lf 55528894308389) (lf 55528894308389)) (node (lf 178127595274309) (lf 806222408020246540) (lf 178127595274309) (lf 178127595274309)) (node (lf 1117020816129425608) (lf 1062927584633110542) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309867)) (node (node (lf 130304812884133) (lf 1008916277895102488) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 135805524607044) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007733) (lf 127558113624156) (lf 1007733) (lf 1007733)) (lf 3309935))))) (node (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 8265096191712208519192) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 1062963873282097232) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 129757942218856) (lf 2023669) (lf 2023669))) (node (node (lf 945853788618670227) (lf 1035935127148740636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362543129) (lf 1144024267119116318) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218715) (lf 8117414143935113560072) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 8781650068370359042084) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873420) (lf 1026927929101942830) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 9298167925027583557696) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 76970377691148) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590881) (lf 9445732885811436437596) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905692598437) (lf 1008922877850550356) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 76969236840460) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1044913185855406094) (lf 1925227) (lf 1925227)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 1417385) (lf 9150341751067296202780) (lf 1417385) (lf 1417385)) (node (lf 134155184283858) (lf 8190984947447971807240) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 8117414153830718210074) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910025) (lf 1008893187278503966) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399019) (lf 8486529186987256873000) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364418591) (lf 639588117464072204) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180253) (lf 1153051255569743914) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421577519247) (lf 1116999922052169780) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 1035951073020133472) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132901) (lf 1062926485121695756) (lf 130307766132901) (lf 130307766132901)) (lf 141304358969537)) (node (node (lf 15503581351) (lf 1026943869671735392) (lf 15503581351) (lf 15503581351)) (node (lf 181426532859982) (lf 12013748250) (lf 181426532859982) (lf 181426532859982)) (node (lf 13429734148749317144620) (lf 90170691190816) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440961))) (node (node (node (lf 1155211) (lf 864774700667502616) (lf 1155211) (lf 1155211)) (node (lf 134702591025317) (lf 9297996768450533867548) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272537) (lf 87970057289736) (lf 6510272537) (lf 6510272537)) (node (lf 16443547829) (lf 1044923081459843104) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008792731) (lf 954870334661230632) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 1008916279237279788) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 122055186694156) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 1044949469739221060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293663) (lf 109964048818240) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 1144052857240010876) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 8707854071681992327180) (lf 131407143297191) (lf 131407143297191)) (lf 3178765)) (node (node (lf 128105521160357) (lf 1117018065000661092) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832771277) (lf 806234503587856410) (lf 14832771277) (lf 14832771277)) (node (lf 69826572574823) (lf 17180917802) (lf 69826572574823) (lf 69826572574823)) (lf 3211601))) (node (node (node (lf 1171597) (lf 756690508633669660) (lf 1171597) (lf 1171597)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 8117261021547782684680) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 8707863089876363362336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521677) (lf 109964250415148) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810925) (lf 8486511179185817124916) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212113) (lf 720652910756888588) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099734106302) (lf 8191291226307494019142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454621) (lf 1144021520621748288) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728441) (lf 1117018059967430756) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642281) (lf 122055320911886) (lf 66528037642281) (lf 66528037642281)) (lf 3359007)) (node (node (lf 59927477723173) (lf 1144050657881211000) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040730831) (lf 1112510066856788028) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202601) (lf 15972810820) (lf 70926084202601) (lf 70926084202601)) (lf 3375461)))) (node (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 8486511163792654336024) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1112516666208354398) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 720660605593452570) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 1116999920441557020) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 900818892795314216) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 8191246156226359771144) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 1062952873400696874) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165851) (lf 1135014320159031342) (lf 52229017165851) (lf 52229017165851)) (node (lf 103915996946589) (lf 1144019866925006912) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930162520133) (lf 1044912086343565324) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889394241) (lf 9445804952201567518828) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1026915284316102818) (lf 116561319690324) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486466154191170060422) (lf 1112492471449255948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 8560181040999756775438) (lf 16040960235) (lf 16040960235)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 900814493943431196) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 9445363544462503018504) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 1062934181703090202) (lf 8389566517) (lf 8389566517))) (node (node (lf 87971199107208) (lf 107212987826206) (lf 87971199107208) (lf 87971199107208)) (node (lf 94905178124558541550665754) (lf 9150620980841263448104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 8559928838321111941132) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 1062952873400762428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218043535) (lf 109963646165050) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1144037464077221984) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040484) (lf 8117459182130410602508) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224555201)) (node (node (lf 10920940896786378440740) (lf 123158389456992) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925325) (lf 12617932860) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 103365099356196) (lf 139104127639725) (lf 139104127639725)) (lf 3195205))) (node (node (node (lf 147337511141389) (lf 963877532842246168) (lf 147337511141389) (lf 147337511141389)) (node (lf 1098981675520925874) (lf 9150449837458353291292) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120868889) (lf 9127362568) (lf 8120868889) (lf 8120868889)) (node (lf 974951) (lf 8560136014899087638560) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 1026927928699289640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 900825490267832366) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 140746884644876) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726687) (lf 1044956066809086020) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756967207516225564) (lf 1008911878976176192) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 9150593983432754987092) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870068535266164902) (lf 8707863078881247084556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221)) (node (node (lf 32438747504683) (lf 1144039662764933220) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480269) (lf 98417296883748) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 120958896275516) (lf 69826438291503) (lf 69826438291503)) (lf 3342673))) (node (node (node (lf 1155209) (lf 878304192388087836) (lf 1155209) (lf 1155209)) (node (lf 1564823) (lf 9150620974244193681436) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 720650709988802568) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 90164517224484) (lf 2056315) (lf 2056315))) (node (node (lf 88521223397517) (lf 1026927928967725100) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557187765) (lf 109963645943866) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 8191075021639542636556) (lf 141302345490593) (lf 141302345490593)) (node (lf 2105473) (lf 8560289158177139441734) (lf 2105473) (lf 2105473))) (node (node (lf 8265006124671624773784) (lf 125357748478052) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953526433) (lf 1144052852273938544) (lf 12953526433) (lf 12953526433)) (node (lf 136904835915977) (lf 140747018862606) (lf 136904835915977) (lf 136904835915977)) (lf 3375401)) (node (node (lf 12684992677) (lf 9297870665461944008728) (lf 12684992677) (lf 12684992677)) (node (lf 16040845519) (lf 114361222430788) (lf 16040845519) (lf 16040845519)) (node (lf 62129722695761) (lf 140750776959046) (lf 62129722695761) (lf 62129722695761)) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 1071961176664227982) (lf 6862900449926877265948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 76974940848136) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 8707583863400931000346) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 774706006654812190) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1008916278968844328) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 8560280116893024223240) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419804) (lf 127550328700970) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915343) (lf 109964250480692) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 1008922878186094676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745918533) (lf 7305757406889440149516) (lf 64328745918533) (lf 64328745918533)) (lf 70926084087873)) (node (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 127557309112518) (lf 990868890009886732) (lf 127557309112518) (lf 127557309112518)) (node (lf 16846282987) (lf 8707863079980758712334) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3309953) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 6862999529118679597084) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 639585916695986184) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 9445777885523826507802) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165808427144) (lf 1144021518340046878) (lf 101165808427144) (lf 101165808427144)) (node (lf 138001528610971) (lf 900818893063749676) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161194702) (lf 87970325725196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224522429) (lf 990900775847247940) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1144039663100477540) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 9445624755439914237964) (lf 1892455) (lf 1892455)) (lf 9482770506747171569856)) (node (node (lf 11342766245) (lf 1135030264486920288) (lf 11342766245) (lf 11342766245)) (node (lf 1925327) (lf 13960110160) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 120957285662756) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211591))) (node (node (node (lf 1171471) (lf 1026927927625547800) (lf 1171471) (lf 1171471)) (node (lf 417831) (lf 1117002669220626460) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 122054918258696) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 990879885126303776) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1008901981559586862) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 6936669403027247153164) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985967) (lf 1044957166320730180) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954585) (lf 1035935129564659776) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705601568) (lf 9298194964217533874272) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500755045) (lf 8781713105571002810380) (lf 66527500755045) (lf 66527500755045)) (lf 3260687)) (node (node (lf 1417261) (lf 1144040762276560998) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 936847139790258212) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712696983726) (lf 130854501072956) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3195229))) (node (node (node (lf 1319049) (lf 109964250284060) (lf 1319049) (lf 1319049)) (node (lf 2023575) (lf 9298275991627431346204) (lf 2023575) (lf 2023575)) (node (lf 68725718605909) (lf 8191075019440519381000) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114833147) (lf 8707709969688055742500) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 1135014320024813612) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665325) (lf 1008916280579457088) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564942032) (lf 6936714439023520940044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841345) (lf 8781713137456840015942) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29140078370853) (lf 13422911600) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 806229004821676040) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 8191093037137563779086) (lf 136904835899561) (lf 136904835899561)) (lf 3522857)) (node (node (lf 15906349229) (lf 9150395792063801491480) (lf 15906349229) (lf 15906349229)) (node (lf 1513271053890756686) (lf 127555362160708) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323242064) (lf 130855843250256) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3195245)))) (node (node (node (node (lf 565257) (lf 3187075) (lf 565257) (lf 565257)) (node (lf 12953444521) (lf 8264898035527627112476) (lf 12953444521) (lf 12953444521)) (node (lf 134155184283858) (lf 6936606350433440595976) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 8707601877799440515098) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 878304192522305566) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 1117002670025932840) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8781713103371979554824) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792886373586534460) (lf 999920069864292394) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014166282395) (lf 1026919680415924276) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298010295745849426076) (lf 1008923977697722454) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132963) (lf 936825693676273676) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002361)) (node (node (lf 15503532199) (lf 117660831318102) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 1153019920293822476) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722662957) (lf 10335322138) (lf 62129722662957) (lf 62129722662957)) (lf 3195197))) (node (node (node (lf 13490135177) (lf 878288798956634136) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 8190993954647226564616) (lf 6510272597) (lf 6510272597)) (node (lf 16980549861) (lf 8191093047033168429088) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982769180699) (lf 878304193193394216) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1126003273486450842) (lf 837764096207568940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918370892693662) (lf 9395798028) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104127525053) (lf 1071965570347876420) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 107214866874426) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 136352864600176) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 8707800028486463782924) (lf 128108608643271) (lf 128108608643271)) (lf 3318163)) (node (node (lf 12416524453) (lf 1035953271707844708) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 557098) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162443))) (node (node (node (lf 1216014783430770703) (lf 1135014318682636312) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564857) (lf 8265105201110486532124) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 140746616209416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 1071944679626932256) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537051025421) (lf 878300894926897196) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 9298023803242437673012) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 8707556834106585333772) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358756543) (lf 1071984262045827140) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805813401) (lf 1116999922857476160) (lf 10805813401) (lf 10805813401)) (node (lf 12953575585) (lf 9298276029010826690656) (lf 12953575585) (lf 12953575585)) (node (lf 66527500754985) (lf 9529802766) (lf 66527500754985) (lf 66527500754985)) (lf 3195163)) (node (node (lf 33538124898317) (lf 139651063988336) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 16576446506) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 14764703812) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342685))) (node (node (node (lf 936836692953890952) (lf 1008892087766876188) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 3825639465) (lf 6862963501421172195358) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 846751500763217928) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 999889283538518052) (lf 17114816731) (lf 17114816731))) (node (node (lf 846764701413228684) (lf 878307492130979886) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100906021037) (lf 8412724209487914467392) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564843680) (lf 8707601870102859120652) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023743073) (lf 8707863116264642429008) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 55528894341157) (lf 138551888470140) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9395658764) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 846754799835119630) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457325)) (node (node (lf 130303739076749) (lf 109961364242456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 130849266237491) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958563) (lf 129757136912476) (lf 958563) (lf 958563)) (lf 3375473))))) (node (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 9150539907251877609496) (lf 61026049810447) (lf 61026049810447)) (node (lf 6107619411) (lf 999920075568562268) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 130857722298476) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 85771236016156) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 8486511167091189219358) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 8781496930589865377800) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607277) (lf 8781713118765142343716) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 990895282853224588) (lf 1035935128356700206) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557073053) (lf 9371954901322555981888) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 891789696731267084) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 8781713149551467921500) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229469349) (lf 1026937272601968724) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 98415686270988) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 1062927584633323534) (lf 7449976939) (lf 7449976939)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 1581229) (lf 6641602571436743295004) (lf 1581229) (lf 1581229)) (node (lf 16376365269) (lf 8559919828922833928200) (lf 16376365269) (lf 16376365269)) (node (lf 8121131061) (lf 990876586591420442) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797321) (lf 1008913529518686238) (lf 2214797321) (lf 2214797321)) (node (lf 33539064422427) (lf 1026913081534218280) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424664121374) (lf 7305550241306580729868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180221) (lf 891816085010546748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014032031887) (lf 1135014320561684532) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 123158725001312) (lf 4362592287) (lf 4362592287)) (node (lf 134705812644005) (lf 1071933684510654476) (lf 134705812644005) (lf 134705812644005)) (lf 141304358772929)) (node (node (lf 15503515783) (lf 1026943873429831776) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 12013797408) (lf 1695949) (lf 1695949)) (node (lf 13429788193594314407980) (lf 103364830920736) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473729))) (node (node (node (lf 1171595) (lf 878307490654584856) (lf 1171595) (lf 1171595)) (node (lf 134702859460773) (lf 900825489059872796) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885273) (lf 90169080578056) (lf 8120885273) (lf 8120885273)) (node (lf 16443416757) (lf 1062937480237760544) (lf 16443416757) (lf 16443416757))) (node (node (lf 102814874558611) (lf 963877533915988008) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738222026781) (lf 1144024268058640428) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 127552744914956) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 1062963868517138500) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 35736342732825) (lf 109964250579008) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 8265105231896812109908) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 8781641047976964751372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195149)) (node (node (lf 128104447385737) (lf 1135032459752079460) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 846775146571595802) (lf 15906513101) (lf 15906513101)) (node (lf 62129856897071) (lf 12617023548) (lf 62129856897071) (lf 62129856897071)) (lf 3244369))) (node (node (node (lf 1171593) (lf 878294296783290396) (lf 1171593) (lf 1171593)) (node (lf 1466535) (lf 1026906484464451612) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 8707556831907562078216) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 8781650066171335786528) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384602653) (lf 954870334929666092) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810909) (lf 1008905280094470196) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 7305631306099873546252) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099733975230) (lf 8707800060372300988486) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12953329817) (lf 116561655914580) (lf 12953329817) (lf 12953329817)) (node (lf 12953559201) (lf 1117019159479058534) (lf 12953559201) (lf 12953559201)) (node (lf 136904835916005) (lf 127552879132686) (lf 136904835916005) (lf 136904835916005)) (lf 3440927)) (node (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1112519962461585468) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913489) (lf 17180917828) (lf 62129856913489) (lf 62129856913489)) (lf 3391845)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 16040583343) (lf 1008889886931681304) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1062971565098647603) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 6936696432321592819738) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 8264952085320225423400) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 8560181037701221892104) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 1153024867290284074) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18144022421519) (lf 1144021519413788718) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 9298276011418640646208) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971973) (lf 1062926485121482764) (lf 59930430971973) (lf 59930430971973)) (lf 70926621089889)) (node (node (lf 1026919682362613922) (lf 1117009268907638868) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489704943750) (lf 98415686483980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726115) (lf 8707754993589701623822) (lf 15906726115) (lf 15906726115)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 8264916049926136627228) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 78074452492296) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 1153006175592677402) (lf 7852564565) (lf 7852564565))) (node (node (lf 101165808427158) (lf 1116999920575774750) (lf 101165808427158) (lf 101165808427158)) (node (lf 105016045559963) (lf 1116985074618597416) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 8707502790911056789516) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 1071960072789721148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592719) (lf 109964250529850) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 1035953272043389028) (lf 8523341883) (lf 8523341883)) (node (lf 1099005867797004452) (lf 8560181039900245147660) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141303956119745)) (node (node (lf 89464347826474012186542088) (lf 1117015862219309152) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1679499) (lf 1466436) (lf 1679499) (lf 1679499)) (node (lf 139104127590605) (lf 11006410788) (lf 139104127590605) (lf 139104127590605)) (lf 3227973))) (node (node (node (lf 11611119757) (lf 1008889888743620632) (lf 11611119757) (lf 11611119757)) (node (lf 1098979476296319140) (lf 1008916278163537948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967193) (lf 108860778528776) (lf 8120967193) (lf 8120967193)) (node (lf 974935) (lf 8707709967489032486944) (lf 974935) (lf 974935))) (node (node (lf 8043618172539944263818) (lf 1035935127954047016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 1008916279371497518) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 5903651734897633214476) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726655) (lf 1062970465587003460) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10805829789) (lf 1008913531800387648) (lf 10805829789) (lf 10805829789)) (node (lf 11806208975238779568160) (lf 9150593984532266614870) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870067985174806694) (lf 9445732841830971326476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383)) (node (node (lf 58827026571307) (lf 126456924340326) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 1112492473059868708) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 122058407919676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227993))) (node (node (node (lf 1319053) (lf 864776899690758172) (lf 1319053) (lf 1319053)) (node (lf 2023615) (lf 1116978477548830748) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 6936696422425988169736) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 1062939679261016100) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638235) (lf 1035935128222482476) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187757) (lf 1144024268998164538) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474257) (lf 8560009903114404757516) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841401) (lf 8707863110767084290118) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11208532131) (lf 125357748936804) (lf 11208532131) (lf 11208532131)) (node (lf 17248559289) (lf 9372081032898448162936) (lf 17248559289) (lf 17248559289)) (node (lf 136904835915945) (lf 738668407033200654) (lf 136904835915945) (lf 136904835915945)) (lf 3408169)) (node (node (lf 11611185293) (lf 8264898033328603856920) (lf 11611185293) (lf 11611185293)) (node (lf 14966972559) (lf 135803645329476) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186193) (lf 120960238452816) (lf 70926084186193) (lf 70926084186193)) (lf 3408231)))) (node (node (node (node (lf 873787397950750854) (lf 3449251) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11745468585) (lf 6862945485923151052828) (lf 11745468585) (lf 11745468585)) (node (lf 6241820741) (lf 5682227753418909384712) (lf 6241820741) (lf 6241820741)) (node (lf 2056371) (lf 738675004102967322) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 878296495940796446) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1026930677478359080) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 8707854069482969071624) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658419772) (lf 129749620391978) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431771) (lf 954870335466537012) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298023808194401697964) (lf 116561655234644) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162274341) (lf 8117414146134136815628) (lf 59930162274341) (lf 59930162274341)) (lf 116061638510497148659695712)) (node (node (lf 3154452519) (lf 1026938372113596502) (lf 3154452519) (lf 3154452519)) (node (lf 114362699792520) (lf 990890333708189708) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 8781713106670514438158) (lf 1941613) (lf 1941613)) (lf 3440955))) (node (node (node (lf 1122313) (lf 702645114081869848) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 7084360458003596869660) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 6936615357632695353352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 738678302637850656) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 878296496611885096) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 9297969755648862617644) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265145767599913156766) (lf 90169349013516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 999907975236206660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104910) (lf 1026922978950807610) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 126457259884646) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 8117504218126684389388) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124213952)) (node (node (lf 92919941079177) (lf 1144037459983581280) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695883) (lf 14765416540) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598572) (lf 127554355527716) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227975))) (node (node (node (lf 148437157003279) (lf 1035935126880305176) (lf 148437157003279) (lf 148437157003279)) (node (lf 516135) (lf 1135017067730141212) (lf 516135) (lf 516135)) (node (lf 6376104027) (lf 127552476479496) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 999887084515262496) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 1144021519011135528) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977645) (lf 7084387492795500675124) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838173) (lf 693631312992616460) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 1062971565098647620) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12953329823) (lf 105562445316160) (lf 12953329823) (lf 12953329823)) (node (lf 11806492703664705568800) (lf 1117015860944175200) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731273498665) (lf 9445795892225754628108) (lf 57731273498665) (lf 57731273498665)) (lf 3326223)) (node (node (lf 33538124898341) (lf 136348770959472) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 1062947929356861476) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 140750105870396) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3244381))) (node (node (node (lf 14027071625) (lf 954848892238331932) (lf 14027071625) (lf 14027071625)) (node (lf 9076653869361316282518) (lf 9372062967922403770396) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 8707583853505326350344) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 891802890871013412) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 1144021519279570988) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399665309) (lf 109964048597056) (lf 103916399665309) (lf 103916399665309)) (node (lf 1013431976714698912) (lf 738667309266403340) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023808625) (lf 8191345275000580702288) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 3020234789) (lf 13423370352) (lf 3020234789) (lf 3020234789)) (node (lf 1728707) (lf 98415417835528) (lf 1728707) (lf 1728707)) (node (lf 128108474212521) (lf 8707601871202370748430) (lf 128108474212521) (lf 128108474212521)) (lf 3162411)) (node (node (lf 15906218125) (lf 9298023787849274884120) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 135805256138820) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380161132323209296) (lf 140751448047696) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309933)))) (node (node (node (node (lf 303117) (lf 3219847) (lf 303117) (lf 303117)) (node (lf 1433769) (lf 8412471988117571960860) (lf 1433769) (lf 1433769)) (node (lf 14765695186) (lf 630578719186059272) (lf 14765695186) (lf 14765695186)) (node (lf 2007157) (lf 84666959085594) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 864777999202385950) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 1144024267790204968) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 78074720927756) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768237) (lf 1062970465587003434) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606352326811) (lf 1026927929504596020) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808193998979228) (lf 1117010368754810966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108474425509) (lf 990868890010025996) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002337)) (node (node (lf 11745419427) (lf 1117010368419266646) (lf 11745419427) (lf 11745419427)) (node (lf 127557309112456) (lf 12013649934) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727060930605) (lf 120956614574106) (lf 68727060930605) (lf 68727060930605)) (lf 3350935))) (node (node (node (lf 13490266249) (lf 878294296514854936) (lf 13490266249) (lf 13490266249)) (node (lf 11363716799950966136882) (lf 7084387479601361141788) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885333) (lf 8707502788712033533960) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 8707601881097975398432) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270064574955225115) (lf 878307491728326696) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1126004372998078618) (lf 9297996777246626889772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 108861046964236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131228) (lf 1153030364848504900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749213) (lf 1116999922454822970) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 138551887888496) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 8781587004781436207116) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 11342749833) (lf 125353654616164) (lf 11342749833) (lf 11342749833)) (node (lf 1794187) (lf 16577822828) (lf 1794187) (lf 1794187)) (node (lf 1135037413527748780) (lf 14764703786) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195211))) (node (node (node (lf 11745353871) (lf 1144021517937393688) (lf 11745353871) (lf 11745353871)) (node (lf 1515687) (lf 1008892085954936860) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 693629112224530440) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283625) (lf 8707800039481580060704) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 878304193461829676) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 1008916279774150708) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 6051252709085342334988) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 1153049056546455620) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863938201) (lf 1135012668542779456) (lf 123705863938201) (lf 123705863938201)) (node (lf 17248559295) (lf 9372063005305799114848) (lf 17248559295) (lf 17248559295)) (node (lf 66528037642341) (lf 103363622961166) (lf 66528037642341) (lf 66528037642341)) (lf 3277083)) (node (node (lf 59927477723179) (lf 1135043454868357240) (lf 59927477723179) (lf 59927477723179)) (node (lf 6375989263) (lf 129754385449002) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946281) (lf 14898937924) (lf 62129856946281) (lf 62129856946281)) (lf 3162463))) (node (node (node (lf 10403111059) (lf 1008913529384468508) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 900814494077648926) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 891787497708011528) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 1062939679261229092) (lf 17114816699) (lf 17114816699))) (node (node (lf 990879889489084556) (lf 109964250431534) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139100906021021) (lf 8486511185782886891584) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214430625952) (lf 8781388846397831544844) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023743041) (lf 8781650092559614853200) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125905424130211) (lf 139651399639166) (lf 125905424130211) (lf 125905424130211)) (node (lf 1468229559387799623) (lf 12013633548) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1049465172316979368) (lf 9445579720543152078862) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440943)) (node (node (lf 130304812884109) (lf 1117002668952191000) (lf 130304812884109) (lf 130304812884109)) (node (lf 184725470445649) (lf 130853897093188) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007715) (lf 130856648556636) (lf 1007715) (lf 1007715)) (lf 3408241))))) (node (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 8265105198911463276568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150867) (lf 1062970465587003443) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 140753461313646) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 107212853608476) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 1008893185466564638) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 990866690986770440) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732019261) (lf 9445795905419894161444) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 107214061568046) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 1116998268758130752) (lf 139101174472877) (lf 139101174472877)) (node (lf 8634112179769926238370) (lf 936825693676060684) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525345) (lf 8781713150650979549278) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125906229502117) (lf 1026937276360065108) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 135799081615372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 1071934784022282254) (lf 7315742763) (lf 7315742763)) (lf 3473717))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 1581225) (lf 6862963500321660567580) (lf 1581225) (lf 1581225)) (node (lf 1761367) (lf 8707493781512778776584) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 999883785980379162) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428900450345598984) (lf 1026907585788018718) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94902964506261946789871642) (lf 9150611973642008690728) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 140202833862871) (lf 7674485122781442850828) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 990895278289092668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218076303) (lf 1144021519816441908) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 1117015866312949856) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 1152998479011282956) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841)) (node (node (lf 8486285992611741450374) (lf 1035951072684589152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 12013830180) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590572) (lf 10737975328) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881))) (node (node (node (lf 1269899) (lf 109964250251288) (lf 1269899) (lf 1269899)) (node (lf 846777897163571364) (lf 8265006121918684200988) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120967253) (lf 9127149576) (lf 8120967253) (lf 8120967253)) (node (lf 991351) (lf 846764695439769632) (lf 991351) (lf 991351))) (node (node (lf 102815008776339) (lf 1008913530189774888) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311931) (lf 1008900882047959084) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 129751768203276) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872510601273245884) (lf 1071971067906097220) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53330676293661) (lf 954870336271843392) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 9150548947436481200212) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 9445723834631716569100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260685)) (node (node (lf 15637881001) (lf 1135032463510175844) (lf 15637881001) (lf 15637881001)) (node (lf 15906611405) (lf 98416626008090) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574767) (lf 108864268189756) (lf 69826572574767) (lf 69826572574767)) (lf 3260753))) (node (node (node (lf 1319055) (lf 878296495806578716) (lf 1319055) (lf 1319055)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 8781343808202534502408) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 9445732852826087604256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569869) (lf 1008913530458210348) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 9298023806540972556346) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 7674566187574735667212) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881518900173848766) (lf 8781587036667273412678) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15100813465) (lf 117661167542358) (lf 15100813465) (lf 15100813465)) (node (lf 17248559293) (lf 1135043453861691504) (lf 17248559293) (lf 17248559293)) (node (lf 128108608659657) (lf 129751902421006) (lf 128108608659657) (lf 128108608659657)) (lf 3178785)) (node (node (lf 59927477723149) (lf 6346382606463792283672) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714439) (lf 108863664209988) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202577) (lf 120959567364166) (lf 70926084202577) (lf 70926084202577)) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 9150593950447406153752) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 1112519965414375528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 8117288053041151606810) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 900825489865179176) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 8707754990291166740488) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889361469) (lf 114354578554922) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165839) (lf 878304193998700596) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971869) (lf 9372062987713613070400) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930430971941) (lf 1152998479011069964) (lf 59930430971941) (lf 59930430971941)) (lf 70926621089857)) (node (node (lf 1026919682631049378) (lf 1135023667417153620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147913) (lf 135799081828364) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 8707800029585975410702) (lf 16846266603) (lf 16846266603)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 774704905331245084) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 5682236760618164142088) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 8560181047596826542106) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640520) (lf 1135014319085289502) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001528627387) (lf 6862999537914772619308) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 8781289767206029213708) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 1153024867290349628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7010483411371519295630) (lf 954870335869190202) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 125357748256868) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260004) (lf 8707754992490189996044) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1157564759124410592)) (node (node (lf 10920940896786378440712) (lf 1117015865977405536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695939) (lf 2023492) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 108862657576996) (lf 139104127590573) (lf 139104127590573)) (lf 3260741))) (node (node (node (lf 13758603405) (lf 1008913529116033048) (lf 13758603405) (lf 13758603405)) (node (lf 1098981675319574692) (lf 1035937875927810076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956272724) (lf 114358336749576) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2040055) (lf 891800691847757856) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 107213658914856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1117002670428586030) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 6051225687487578062860) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634747966) (lf 1071977664975962180) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677910173) (lf 1026926277485690944) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806492703664705601592) (lf 9150621006130030886998) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 3211535)) (node (node (lf 1342130966160048171) (lf 1117019164512288870) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 6376005711) (lf 98417297096740) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 127555966140476) (lf 140203773452463) (lf 140203773452463)) (lf 3440987))) (node (node (node (lf 14027071629) (lf 878307490923020316) (lf 14027071629) (lf 14027071629)) (node (lf 1368215) (lf 1134992876326748188) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 720650711733633032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 1153011673150603300) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682651) (lf 107213927350316) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187741) (lf 1008908578629353530) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890896033) (lf 8707583855704349605900) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841393) (lf 8781650087062056714310) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15235063971) (lf 126457260105830) (lf 15235063971) (lf 15235063971)) (node (lf 17248559265) (lf 12013600776) (lf 17248559265) (lf 17248559265)) (node (lf 128108608430249) (lf 738668408778031118) (lf 128108608430249) (lf 128108608430249)) (lf 3424553)) (node (node (lf 15906218149) (lf 9297933715856727310360) (lf 15906218149) (lf 15906218149)) (node (lf 16040714383) (lf 122057803939908) (lf 16040714383) (lf 16040714383)) (node (lf 70926084153425) (lf 122059750096976) (lf 70926084153425) (lf 70926084153425)) (lf 3424615)))) (node (node (node (node (lf 106505) (lf 3473785) (lf 106505) (lf 106505)) (node (lf 12953444525) (lf 7084306414808068325404) (lf 12953444525) (lf 12953444525)) (node (lf 7852499029) (lf 5903588682303826657288) (lf 7852499029) (lf 7852499029)) (node (lf 1859795) (lf 738675005847797786) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 878300893987373086) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1035937876733116456) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 8781641045777941495816) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658288700) (lf 130849266237482) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798358) (lf 963877534721294388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697948) (lf 1117009269243183188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 107598678076773038304280644) (lf 8560136003903971360780) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 116061638510497148122693696)) (node (node (lf 6912548903) (lf 1026938375871692886) (lf 6912548903) (lf 6912548903)) (node (lf 1044949476249747592) (lf 990868891822161932) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930667) (lf 87971265249306) (lf 68727060930667) (lf 68727060930667)) (lf 3473723))) (node (node (node (lf 13490004103) (lf 878287699444989976) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 7305550239107557474312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 738678304382681120) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 878297596123529256) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 7084387488397454164012) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194654) (lf 9395585036) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527037) (lf 1044943972181000260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843072142) (lf 1026927929907249210) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 1117019164847833190) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 8191291194421656813580) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564758855778496)) (node (node (lf 128104447402149) (lf 1144037463741677664) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 14899634270) (lf 1794243) (lf 1794243)) (node (lf 1067481769849749676) (lf 129753378816036) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3293511))) (node (node (node (lf 148439304486927) (lf 107212585173016) (lf 148439304486927) (lf 148439304486927)) (node (lf 93696104730989123072213014) (lf 1144024266984898588) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 129751499767816) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 1044923081460056096) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477275) (lf 878297596391964716) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977629) (lf 837768494254080052) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 8117261023746805940236) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887647) (lf 1071978764487606340) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15100813471) (lf 107215269527616) (lf 15100813471) (lf 15100813471)) (node (lf 11806492703664571351072) (lf 1135030259722092640) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 66528037642343) (lf 84671925010446) (lf 66528037642343) (lf 66528037642343)) (lf 3490073)) (node (node (lf 24741897609229) (lf 136352529055856) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 135802302988330) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696787118) (lf 13288128580) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3277149))) (node (node (node (lf 1712265) (lf 954870333855924252) (lf 1712265) (lf 1712265)) (node (lf 1515577) (lf 9372080982320913285148) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 8781370829800298774536) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 936838887815807012) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638221) (lf 878300895061114926) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 1117002671636545600) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 7305649320498383061004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808609) (lf 8707854109065387671632) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528357437477) (lf 136352864755832) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 1062947927477813256) (lf 1859779) (lf 1859779)) (node (lf 136904835670185) (lf 78069889318926) (lf 136904835670185) (lf 136904835670185)) (lf 3195179)) (node (node (lf 103915460010125) (lf 963880281621315608) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470322766) (lf 129754385449028) (lf 184725470322766) (lf 184725470322766)) (node (lf 13577380161132188991568) (lf 122060555403356) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3285391)))) (node (node (node (node (lf 565261) (lf 3391869) (lf 565261) (lf 565261)) (node (lf 1581231) (lf 8486258964412544385052) (lf 1581231) (lf 1581231)) (node (lf 134155184283858) (lf 7305541231908302716936) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 1062934181702877210) (lf 8389599349) (lf 8389599349))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 1008898683024703528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 6051171644292049518604) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 1153049056546455594) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606352326807) (lf 1035935128759353396) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 1144031966519083094) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 999876089398984716) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002305)) (node (node (lf 15503515811) (lf 1135024766928781398) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 806234502782550030) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 130852219371546) (lf 68726792429613) (lf 68726792429613)) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716797751741530148) (lf 900822190524940316) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839167513) (lf 8781289765007005958152) (lf 5839167513) (lf 5839167513)) (node (lf 16980549813) (lf 846764694902751264) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 109962438205480) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 900825490133614636) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 114358605185036) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 990906273405468740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749209) (lf 1135014320964337722) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 139651399532656) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 8191345237617185357836) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)) (node (node (lf 15637749925) (lf 125357412712548) (lf 15637749925) (lf 15637749925)) (node (lf 1925259) (lf 15972810803) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 15838576682) (lf 1957999) (lf 1957999)) (lf 3260747))) (node (node (node (lf 7600842271574514024582) (lf 711654512359882780) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 9150593952646429409308) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 6936669400828223897608) (lf 14832853203) (lf 14832853203)) (node (lf 141303956185273) (lf 8191345248612301635616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569883) (lf 878307491996762156) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 1035937877538422836) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 720652909012058124) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 1071986461069115460) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12953329821) (lf 1135014321366990912) (lf 12953329821) (lf 12953329821)) (node (lf 12953559225) (lf 1035953266137808996) (lf 12953559225) (lf 12953559225)) (node (lf 62129454227497) (lf 9530015758) (lf 62129454227497) (lf 62129454227497)) (lf 3326235)) (node (node (lf 59926403964941) (lf 1135043458626453624) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731087) (lf 103366106054716) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202605) (lf 15570108484) (lf 70926084202605) (lf 70926084202605)) (lf 3318163))) (node (node (node (lf 14161207443) (lf 1026906486276390940) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 900822190659158046) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 990866690986557448) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 1071946878650187812) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282853224602) (lf 1008913530592428078) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557138605) (lf 1008911877164236864) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 9445471633052583362572) (lf 6913040483) (lf 6913040483)) (node (lf 70927023611969) (lf 9445732879214366670928) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436579) (lf 139651400097918) (lf 125906229436579) (lf 125906229436579)) (node (lf 179226167328839) (lf 16577036300) (lf 179226167328839) (lf 179226167328839)) (node (lf 1117020816129196200) (lf 891790796243107854) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457327)) (node (node (lf 1062952877763625100) (lf 1144024266716463128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 135805658841156) (lf 15101206729) (lf 15101206729)) (node (lf 1007667) (lf 140752253354076) (lf 1007667) (lf 1007667)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p27927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6c1ea83d71df91d6e40e875a9c470e542be4e0d9c1a338466980d91a29383670680d501c6388a706ce4901ba38323a2c81d0e893abe1ba83c08fef3a9c3458eae8faf08c479047af8fae1fdc3d74fe58cf61b927f1c6910b493f8636c82110bad383e70780e101ae039466b4e0f9c1e039c06f8ccc9c1f33a406d8e0e9fbf136c23f42b984620ae23f7c8150fdd202640486009fbb00140c54fdb8a12168a7ecc7d30f851fce3f9881d0f853ebe32a8fae856f08c415b4fd7853a09d27a5c45d1e953eb632a8fac9dcf164c2c8861a87b73bbc77383db1dc53bbe1e883cf1ddd3f5600883c09f7f13ac7df4fd38dae175a7e8c679056d1fc61bb861a8f3720743cd47758eea1fc23b4c7f70ed11f4e40e87d2886b195421a4fcf88ba12e27e5c45d0dae3f2a7e6c45d1f97139425c4fc981ca11fa7e3c6550ca212f27e2c6550ca212ca7e1c3ab074a3f0629e85d48ebb1fdc3ae4ce389be338a7dfc6d709713ef62698ca88d5b1a84356861a9dff27fc2268b409df30e9c1d68ef5846a08cc00a47f58fbe1fd42d244dd89a6137c72f44cb8996135426484d31e0513562658ef909823bfa265c4cb09ba135477a4fbb80120f2c0284fb7832e3c3225dc4d907f90a663ef87f481630a6405844b789760ec425b4f7b87660eec25a49dd8ca20d047bd46e58ca21b924d6c66d0c921bbc2e386ce92b308bc148824a856b011c11882b4826b256409a89dd135904e612f825b02713d2e2738492856b0cfc15a46658c9e199279bc64f1e95278640e87f2913b1bf444e494b8c9e3cda451c08f1f6e02b244ec70f13c121367be823c90870a7479b48399072252c451884c9073227441c8842913b052444e4a05801a002c00083b501262812155c22d016e0aaa7dcc22d05553ede02380451f6b097c12d812e91630c8419388990f1622c2413c829104d256609a89589f67193c14d86629f63116408980bc8f5720743d54f4b8aee3d2a7d7c09b1f5b101c21a4fab8f6a20343a847dd8fba206c3e047a78f4e1ea44124785902a1e123c8c8290f2120e60a18838914704fc0a488a29f5306141894fa781ba366a7d2c04705ee3d527d1c19b0a910d363d0834c9f33369c65d80d51b353e4628d861a9eeb257411e4f698c9e0a6c7ba49d58c9e15cc33149a98c9e3dd24b0c3450ba925564b089a913aa1c444aa49619ed22584386894a92c31c3c38889a8884b10947c889609b9f039c6e7478b86823e6239fc73f0f1508f6115823c9f4308bc181828d0c7e092a7cfc56312e53e767c681ae8ee3200c3b84f9b808e011425581309ecf12ac7b34f99808e08c433e82bc9f2f337c68480d919a126d623b80b71b3925864b0871113693e563d18813902a204a7c9c63b0d8122760a0889c849f08bc1274f918dee1be44a54f83808e08c47c14f8f8ce61afa7c6c7711006205a4d8c22f051a092a4aec783102104d609a89b10e0a252a09ac7030e222572098c13104d604d27c5c6110d793d961a38f649f13366406e8dca9f0f1cfc3d34f858a0214a27c1c33505693d96023804501363d927c0c64f0c6a3dfc12e8662900f193c31c82930cc51d063a088070c013dfe28085489efb1e843c1c8210f053dee33e86e48f1b1d043c682569ef31e8c3b7c8150edd1fae41487ea9eef36cc26b8db09eeb18cc3314801900620027b9c0e31b2d3dc630a82749edf19cc30d4f6d8f3e0d327b5c6730d7a07cc3604f6992b21c4c4d64f67813e09d23abc0dd01aa36a239ec73d0ead3d9625881389e4708c47914f638462194433e861a91b323640bb817312352366474817911b109261178248849b08bc1264f618652072c33782a9845a0aa2791c67d1e45277638589dc9ebf1fac414876a9ebb19cc3714f5b85323d6604980ae9eaf05b40d346c788c6032a123c22f048d1b0e36386050d853d56118867905753d4e32a8093080e10ca799c64f0c6a28226b0c23105692da631e86c496cf0d54503c2571e661e7a2a3c64f140d14c6329819f0a0a151a295c52b0c0e14c2059c4151ac102ae059825f01552d665828b590e1e2d72583cb0716ce1bcc5b44f518e4a0cec3724f4f86da0d7413a47ad901a1eb2334c2970cd10e261b983889e9b193c7a5c29b0cd110964f089ad0dfe256220ec41d0c1210927a4c6050c26106a507c82f0eff200c3bf4a098536199a502c08f011a12d41de80149407280c5028a090876283a7a3c29d0cd1281e14e866694072804503843d14052806220844714013d1631a86608eeb206c3ba4f438a1a168a7a0c28d06e11de63fb87d68e771cec3bc4f3f8b160f0279ec4650c353cee2c585b68eef20743bb4f2f9e5e1dda79cc46907813cde31986648f63206c3d84f3584ae1e04799c8290f193cc63ba881b0e853c9e1a386731e4d1d3640d874c8eb3206c3ac4f2f903a1d3a796c50f0b453cae23a86290d2d3ca6190822d03960b0c1544f278ca212ac38e86e49e4b0fac2ec42a7845a072c16182a69e470d0415e4f21868219f415c4f1f87de017a78ec17d00293c6e192814306a93c6614a816501612d9632885cf155b068c2a64aab955a2d942af8aaa955b15442aa8aac9e2f154459d4f15833615bc1c185489e27154427f85189e2309e4115817b05aa08ea0dcc1c7037209d25a7c64b0c9a2d3a787c27905820d3a786c4ff0a6d27ce13c828313e5) (q (ReplayFast.packedGroup 6 0x11142218b2693ef2c6c4fb844d163943261e9805aa18f13241fdc3cf07f543161e983f6a0b3189482c4b4d8e7e2092534c55b14d12d2e2b18559166d2d1e32986510ba12d162b5866694071d347f648039406200c5a28443087e2d2a5a2cb4708922d32401c44b100611145a24a95952a43145978561167543162af856316612a5654c8a9b0aba2a52861c58507a21e3a2cbc5970f1d125e08384b4892312441d48496a183134c1fa50bf81de1b1a85ec7c107e942ee2c381d09ef30a047bc50b98c0a19922dec577141116d62da83ab0b793d4633984a71ea142de23480cc833b005477a819d04e93de60d786779ef20d5233ac6750cee0f0285ac15100ba04da859c3310d9d42c62a9865aa15f00140c7481f871e009c40f50ad8ce61c7435e50ab8ce23ee20b1c16306020dc2854c66d0d9d429e314828305b208f2852c32706a1183e19283508c07180c3078420a1470c3c4ac50a18c7e256284fc3d307ee1f2c02c509d8b1616e284dc6730dc9426622e83eb0781425e1e885e507ed42563e58fec9e4b1b5c79250939e2e1794848d06d1035423e0f68050a11b135c2f383f2a117160c34185b8a1131dc43c350838356420c28c5087877616da842c2011fd9420e3e6876ca103191c7ca834ea0ff13947fb507d8f960fd27fbc3eb1fed02e63bb87450b0e077c3dd804b0172074283dc64f0af541e60f28e8aa0ef1364084907587a63fd41fa47cb8eaa1f2a7facff50f8141ce26c83f4a0e31f041f9506f8fc20342836c7b50f8941ae7ec8480a0d3115c3dd506788d204da832c58b0bad4176321905ca007400c06042b98cf20ae2831c5010c3541861ec8056a0bf1d5481c505d830e092282dc5870f7540ce2c381ce9fff033c81980ca8f5f1ebc7ff505984fe191a82bc2051fd941563e78694a0a73ffc81c87550fb53f067e08f2f1fd941460848056a09f026c21b412d867a0ada095c12b025a09d2826c40d08693ffe2638ffea097117424650498856103a015c17f002900a6014802b04e93c5e1eb8f16824704940914f5f832e3d7c405504790420342822c0050319410e3c6876b035d3ce67738f389e63161c0ef81d11e62012a820c6d709f940fe216840ea05f0dcc81747698ed21d4a81ec1bd008140ee0188274a0730f740878056a06f0cfc15b50358b163ce60238f38a0670cfc3f0481f87ce207a818c3cb03f60142817c58b08c1407e31c901ea05b163c2c6861aa057191412450298312062c293824aa04f0e0410085330ba940960eb8fc0a0471ed43ea4fc18b123f02810cf7f0ba93bbe2c58eeea0230f74808453b82de14ec283501f8526199280ec00f0315406e149824aa0330e047d58feca02f11ac30d4eaf8d6a1a8c22f8eaf0c35405619e87e0a027162c0f785b6a023044c02b500f8d52186a806c3c70d5e16ca805c3410cfa1ba27c8c5211f21402638d86c087bf0f7c1028058a00f0e941d985b6a00b101c21950038eba0e8a800c64512b13ffe22a847c9ffb10bc04f4fe188aa3f827fdc7b107013fe629185b69fef1b5c2594099812a026400a4ff58e9a015a7f9cf2f039d3fc632084229fc3130423e4f3987d63ce27e8c027002914e60b785389f971f7c3f64fc1840a073a1d0c3a108fd2036234880c9f7f1b5c39a4fb78eb2115c05e4f178a6a0e023dbc3810b9a1fe43db4f0f88520dfa786c11f04e93bbe1f38fc094030f9c1c345398a3a14e4283483387d200b402f482980760e1a410c67d06820ada40fc53d07112076213837e90370f341fb481587de3f82406c3eb1f7d202e3258fb6901319142104803889a280232dc64b1e1914de32585368c8f191c32d46d18c921b42367c6490d9d1fa62a98f16847308ac11c423b845608ea11fc22b047d1f9e1908f0e854f0ca415347e184623f421edc3db079a3bba3d4c3eb1f951dce3d487728c0320543004257902a095a3cec8150fcd1d7e3ce875e8eab1e743aa47bb903a1eea3b0c7e10ec11f9640187e88ef7200c3bd47df904220223e7c821103d1f3641087e48f2720843c9476390521d8a3dfc7df10651ef640687cc8f6b20343da478f90361e3a300c80b0c01116e3e7845a87471efc1d147bb8f7a0e8a3c7c7bb0745095e3c782569fdf011c02281309fdb0f6402c48438c9e210a4d6c33113593e8e3298fa29ebb19447ae49d5853627527c0c5651f013dfe3298f7e9ea319447a846c7808e1b1a7a3c64f1e8d3d163278f448cd3193c3344a098c9e2822066c0470199032602380c8819f011c06740d1808e03421c6c37307193c7e0228f1e80bf011402f49f3850a27ca15ec23105790aee11882ba8dd3194437446e38ca21b8a065c0470195103e1ba840e80a3010c02846678c9e199a331c64f0cc5198632786608dcf19443734083846a020a125c22f049515263298548955b194c556454d8ca615322a2c6530a893c463178f108a97194c2a5438b86e60e2a1c3c373070d141e1bb85069e2b195478a44318caa10c221cc655087110ce32a8432886f195421b48b1864a22c2799c5731e652d3e3238b4e88c30f9c1e0445f88c2117a104c2091ead1fe63ef87f8804b0fbc10785d48047008c01282749fd70fac22e84e709693d7e7af81aa8e971d2c3ce87cb07ed3fa60f281df1cd13f9e348847e9e43070c13a4e498c761b12091c12304e9117e22f861a87b7) (ReplayFast.packedGroup 6 0xa9e85590a11f7100fe1aa88e905860c843758043008a00fc4d1896b07fe00f403d821d027605840ab890106a621fc453879f016e1e44153479386aa002c0c5879311d20b0c19086eb137a0d3c3cf8791104e282410e890122c63ca4850c9c90cde1c744e24a09934600fe4b5803f141215dc4e04793850a0a0c4e088510c7206fc2a34355937a44e4021835521421e4c3d1876f22fe07fc0b89159044608644648901050206548be81ab1382153c8a4517fa2720d5485087930f461e14409876f22fe271433787a10f9e1bac1118219119224041408195230a270439089a31e56261431b91890a9e451448d862b230d46263b781ab003206ba8c3c69708f221fc185823d1235461630f85630c8d45fe375871b13820a148be830d123641642b18223119145f602181ff02e2088c10c88c91202158c8bdc1950355428615f82c70582271448d871d0e3642844d1917b13811e4e19086eb23010d5619086eb139245f44188f8706aa1e4c43f82c523011e4e19086eb0f26268c8bf89c5058e46028c1c62b04794606111834f050223228bfc311091246023c9c3492272010c25f8735062207fc8c09159091642844c2844910a10d5637589c922fa20c47c3882b0f260d248bf887f02c2268c39a831106a945fe09d8321058a45fa89cc6eb077e0eb402389bd0b6616dc3588f550d5e24d489c89c122de1c6c393894f1392268c190918102760d5443f82c522fa20ac41887931f0e45fe8558351016e0a0c453815110a145f68b1821912010d5609d80471eaa24d4338832102b6053442888a70506127c36888311f0e0d5289cc047077e0eb42d986b11eaa24d435785b7137a1bac8bf894f230244e443f816102b645f289cd18102760c8414282c506a21e8c3cf878510261e448c18fb90bf208f4323891b0ac644e44645183816e229c0ab815122f946060238043020221fc1628e0ca2ff0efc1d682250b6d45f64d1917b889a21428bcc7a70d2945de0238d610576096c3028666a2eb189411d5173851a45c631f8248a2df1ca414b894aa2db0b0448d863f0582093c48d516b90a2112c4c25079891213f271ac0430016063c66e800b11d2063c71a4e699236010c00588e9031e072c1648e6920f234028a1c9c50b3a0b447454e4d8b3a1c2434c4e3f8086338472681df1c7d391649a82bf1236011c02189c5062e18ac33791429c7b327c0848cce99bf337c0f281d71c89337e0218cdf19df07646774e359c7a077c71a5169888e27028b3c00b22cb06f40c551638b8e1bf433890b2a25b011c8965161867a0af2504c03f138218e4504403f888211344ca8851007e3d6a8afc33d0bad4576005915ba03e3d340c651598016063c111818ca2af011c17d8f54a2ab209c367515390623e1c1a75151893245328a7c26f0425453633886d0a297011c021830f091204028a4c6392289451e19c8370907304ec7f788388cef0a0433b81aa96d3122c7a48b68a28b0a4c333514381fa11c434b5141852618e4124513f87b2016289ec3bf075a44ee0f785b8a2730efc1d68043051e06040ff82490c8618fc2d951378c8a26c289ac6b10b7144ce3b781aaa2631fcc2d2512f904e1daa896c33d1ac144ae35d85b8a2530dcc1ba90dea24f1c6c4a5512581c6012a891c24103820622890c0f903ed444e079805087f3134c1fc4451a226114288fc6b90c35447623284b2a2371d348664ee78c363b9c1bb9098a23313641fc41f783ee014288bc291048d3f667ec847ea22b0ee400a51138f7a1f12086c10d00ad3aae31c8958903b207425e47b99d2a348c0ed8eaa8eab1ee43aa90571d291d9e0138388817f115c08480be8297075c74a40558212052c3b3874d00a9444603e81190195443e0da816d03114436293851f0c35421e26183fa8ef70ea484341e983960a9c0f4877b0f2d0f861ce83e10731442e1e885e107f13f56023846d05623f52880c3d9220144261e883f6a20f148c813c3cb03f63cea02cc74d0f62409c02c5105831606440b782450c35417e2c382a520053f9e787905f0f7102f622b80d90179131e07284c708aa3f9a881c3f90fe6168a880c7b10e9a0dfc02b8427092d43ee87d8c58a1ff148c2da50fd803e378a87dc01b1bc543e6234842b0102103a3eac7d50f5a0de287bc6b10b6940ee017903a816300e405850f58076056c0554b178cb22c5a879c16521e300ec05550ef80d60e52876c01f1bc11da602b8769029543ae0b98e7ca1c30cec87050e98f8e0fd2230c37308c1439e6f090e58036315a871c02d07d20e1a870c29506e1437e04984349fab3f540675037819e40dc06550dd879a137c1fa50db801e063286cc4d107e9435e1ec837ea1ab0f4c1fa50d38d761ae429450d1890a18f435e46e789560d1c3734e6d879203e40284e2f8866200a6c5c2db05c20b3c56a4aaf955e2d2c51282c114512d2e55782c505962ac254dc1e71b152a5e5a58a9b0aae2a5a55bc1ef21392abe5138aaf05ae2ada6c5c1db03c239b255ecd8b15822ad41608abc9b17362c55b82cd1561362e16382d9155d02466c581131c5d0236048808d0029433e1e98058a19b1f041fb4fb18a2a143c69047598eb23ec2865c09700292c762a0838c93fb194c32885da8bff19141264331904e192419890b30bfe1e324fcc323032a3de24fbc9f7163a27e422089fc963b))) (q (q (ReplayFast.packedGroup 6 0x129622a84c30b82172484387dd09492706321852892c325842e849bd8bd60fda4dcc4ed0801268e1e68380932b047423480ed0195261614e866492d70f4c860495da18641c24a7c4151fc124d61e784c307e9246e1e790d892030f043f8c3750fe123a61e885e107ed0f5622a83d50f1d23662ea85d3068e164c25586e488fb11f41e7877921d123261e98ff520e522c61e99072914f17ac40d45d985f640522e9c5d90766174a451d17512ba416243fc3cb00a121461528589200520c61ea8f0e8f4b19bc34b47938c4e19bc2cc86948f17383c70643558332171432d434d85ba167c34a42b58c42158411cc2890c8d00fe1df83ad0086002c1da803f047223a415a89c106aa2324113821d129e26f42db89010e1e1e4c0e587a5126a0d343c5818f1392175c7d285c7138a16747854793856a27041aa88c9044e253c4de870f007e370a1aac23911d200fc1df83ad00860d543c985b70f4a343c0f28ea28f4b075c0ec8d548f270d5411c800b0352062c474803f077e0eb42db834c86ab08e41df83ad0b6e26f415a89c1007e1c3c380870d0dea253c4e289a313923d44339899521a210f44c242b5847223a401f83bf075a002c80f818f137a16dc15a89c522de18cc4a5894f0536232446c834d0dfa1c4c4e489a30f1619cc85686bf09120c4a1a6c0431d0e39bc0ef8cfe856b0eb41df82390b6e26f4474803f076a167415a834d1192089c10e856d129e24044dc85d50e121714785434d856a153c11c88e9137a167401f901f123618ac17183ad077e16dc005818f04f6236411d8e870f0e1c243b8894f0356087c0ca8900856b08e447489bd0b3a0eb41df85b7001600fc80f818f1e9a19a4464894f11b21c2474342a78f060d3211cc03f044a253c11c89c522ae24d415382bf05820b148b6891b10fe07bc80f863f21462da48b589c0854f08944a7821912020c8c11188c9050226f401f82b5054e27042b1870f069e0d543d185950ede45f2153c2b504722714112894f0446232414089bd0432240401f8043001618cc80f8661031a153c0ff859506aa1bf415389c886ab0c8c022834f1d1a35f43d2820506a320042f842b584722714112894f0432240419189bd0446232401f83bf076a0c3448d82b513820a9c4e485d70dfa171c70342b58502158c312870f21010a9e01f83bf076a18cc4a5866104b63d742ea856b12d508e6112894f04322404191822311920a044de803f077e0eb402186830e1216cc11c834f0f461e7c3d087851026209c3e79185135a27044e4901f0f16246c8ac89350c5607fc33783171c8a05848c389a284730efc1d686830b6608944a7822311920a044de8219120200fc15f82c705b224d448d878b203e27244e089ad225e45f201fc0430dd644e401f89350f16272411c9157138a088c11282191192253c48089bd0e620a040ca8327135a20b4418876f1f0e460415f81ff22ee05c42a781aa847300fc49a82391f06253c474912d1202011c7aa89c505ba0ad4458878b13921bac153891b04f20d3c4de879f104e26b2153c03f126a011c11c82bb0c0a358412d8f8311d2002c153818b049108e6474803f126a1e2c4e486eb008a0afc1b3894f064e08e47d289c5054e2324140834f0f3e209c85485bf06a20cf44de82130b86068c4dc435184720d9c4748229054f00fc49a8fa5138a1e2c4e49139077e010c1da821d137a175c39889010b3a18e48a285c71d42354c0df81d71d0908e601f89350f1627241b3894f064e0afc375891b04f20d3c3d1879f0f0a209c11c821d137a24042e390b30bf208f211cc94f0f16272419386eb123609e41a787a30f0a011c46488d9047618ac4e28679057a0cf4114403f807e253c1b39139007e253c11c822511d2002c113821f031626f448091730396450a11cc03f129e089401f894f22720d9c734821f120100fe15091390dd6011c021834906420d5447482c3007e246c13c82390f262144153813b02c2055c1a8887f0626229c05b8a0519a50a9e48d827911d20b0c19086eb054e04fc453915314111e4e11c800b06aa00fc0c788e92272010c022816711460a9c453879319be2364464803900f60ffc4b54cdf808e010c0228e3c8f27011c022879319be077c70d81091ae9337e02380451ada042470a4793808e01140f281d71af2042470f423986aa23a4161803f13461e4c190891b04f21bac09d83510f461e1411e82390c3a189446c89c1119216f44b54ccd8c6e16f2502c79f0f221e8c3c2823d047217e40eb82a88f2700fc1aa9139054e050c0a488a711462142153c8e919be38d201fc35511d20b0c1908349054244e43758047008a1e4c01f88c905020d3c3cf87a10f22209c3e782a7134633344538e131fde12648a689c91eca0d1c4ca812f088628144284e13845e0efc0058151029a21442268449088627044b58985132a193c149863922822d1420383190a0e1ab2666c9a305860c841a48ccd1c2621fc0ad8e4d10a2450422689c09c27041c4d180d3016e05ac8558fb90522272433785ff138a261438d9168999b268c0a182c3008e010c71f8e4d10fe02dc6668e1303ca3822726c9a305860d24375830f138a19bc79589850c8a09341498738854f0b0c19086eb008e010c1538a09114e02dc43f81612296271433789bd1c9a11c407e4a0982ae3e6c7f791511391) (ReplayFast.packedGroup 6 0x1d0c3a6906100b62ec4102902f17812f1e8f68b9d176a0f4c45887c10e9a2f1c02b51ed803e2df28f0c06b16df2eb400d8b6e9deb47845d14bb781a211a45db4c05854a29ea5e3c231046a041c084810f178e3bd45f74bc9846208d45e48ef5180947ae3a687c1218147a60de919aa3cf0f1c81751e5854a2eaa7e8c0651fa2018c5be51e3841e0fbc2c585d49fa3005c5b74233846608d41b98fd0a3c303cc8ee4ef588d2034201bc0371de9477e0fe887ea3bb118c71c51db809a04128ecc25d04d20dc28ebc66710051b6e39c87350cbe1b6c13a51d5a30232e28e9c6430c35474600f8c12a39f375c00f8cbca39b005c65d4243848614940c843f9803e376214cc2990f920fe2711c5230b1a062c0b6854d1c45472e06a8e24a38f008462251bf80c646fa8e2c12700bd46fe8e391bf2389472682d8cb6a38f007c8e2ccbb00ca470e00b8c4aa37f01948df51c189ca10728dfc01b182546f635785b4a377019460951b99bb246de00f8cbea30b115c06c89b8a23f0a240d5510383b2161c28785eb220542ee88f90bb19e9447e0f2911ea2bb236c0bc88eaa23f076468150bb83be39aa0f0d0bb03c2076c73550bb9ce2075c7444f8999762ef600e8dac8fe71fcc8ae447388e60de25ddc1dd21752e1e5de8bbb04e92e165c38b8504e912961bb83a7077216e425285b687e713841f94e09970a07545c44d9d882a33025eec0e31c11240618e8e3d01f916ae35186b50b5624025eac5ef23092cee7c480db01ce367258acbdd03ae2f524fdcb1513f6112c59d4f7181a2032c07682b68d4f1a9c88f4f0389b23c0a703c60d1ee128a65148d61155d28a651280cf14521f8416c8a309537381c54d51b5952e2cec59a855b153139ce83380ce95372a6c73951b3882a37ea8d8c1bb036609d205ec109017906861e683f4833b06740d08274a35f038c6e549c984ba46ba1f0c3e113920e628d7c25b042546b60b48228a35707cc87b51a987761252745cb250e122bca739ce7303ae3a2a8d3c38f070d469634e861a9ae724d46b951a3821e4182874c53321d1468680f86650c6a06328cec33b0bad01661ec83eb00b1466610591988fbb1d143ee4d6ba33a35aa8cfc6530c9e15fa8cec2012315466e1178233031146661068274a32f252c3328637092946560958209805a06cc2a18208a32707ac07a901d0d8d46462998e22a31f07ac0c8822906ce407a85dc2a521754636393901ea3170d9c11451898d060c5285ac68d21693c2e0f58f0aa30f17343fc87c911d1461626783f2a30307ac114517f8c8625621c5c027071545f6284901ca2ef40ec217838c8bbb16142ee85a09b9f373c6fc51758ca2174a8b9c0e71bfd379e20a8de685d30d24174516da136175a85ac5df216945ae1c18802a2d3193c3288736a2c716142f085a4a2bb16142f085a2a2b33a8c06851578fc2208439a4fdf9fbe18ec2c051538a4a18fc0c85151841a1b642e94fdf8b0215fc280852e93731a2c7ef43c3878626e2825c3c309c6412a077c0ef1ee5453619a82f10fc1452e2b08a64a28b118c06845978b2e11fa8a1c63b0a5d17361e885cca273173c25951378b9e15ea2e6c5850b99423621a84bca0e3134c84685e107a241c2863d0c720da20c264cc3d1193144be3e1905b1831417e22b905ea25b109c25f84b4a25716141eb878ea24310a44b351138b0e07747f450e98402174a773c69f0d563b9a86cc5430719430e824861a9f9710147e54c73898631ca85ac5850b4942ae36e8680a147173c1c647df8fbe1fb440550a186160632846c4572185421e222899aa1031b5c2728736a0f70b6445150179f1a191a801c22f046606327fec181051e0c2c1234ffb838206d413a4ff99ff61f020e7c58703b2073a7f7c021196936a6007818887d30fa46d44fe98d1a16927f3c3c92225131e3e884c69e43115c88c90c30f8106de0db8f209fc301f40684fb981ae417a7b9c463019900962c580248eaf1d5c7b98d9c9f5b08bc119818e9f4b115c06e847e9f370d9418e4f8387520eec2dc4da98ca61954016838c9b4b36a40738da49ecb101c20d4f51882a2ed2733c4c309ae399a795c65307193ca60f98a0896d30e945b44f0f87da083c2c58fd29e1706ec7374e39846a08c40674e099c7203747044f0389a213847814ea388da405a1fdc4d107f53a861d48e8d877616ea743c63f04953a1600981889cdf09040c843b3874a0ecc2dd4e69862a393607682bc9c8b1814308852c9c7f195404d82749c7b0c54061831c9c6b1ac484d4e1f8ca641ea012c53d0049129631d852c87ab0f543e0439f873e12921a6c6270699362e1ec8fe683d30b0c0f44b4b9b162d2a70dc3cd20e538561e8908c938b07bc4e248a384fe228a05fc0d9017d384e7a2915c9c1f1c048c24e0d87b23c3a703c1e71fd1058e14681629b870d0c85a4d7d805e3ff26bcc1ef1ff10d562a883549aeb0f641c04b1d87ce2c725a2c6371689203608e880c901715544054d6d8792448267fc301226d337e181917290871c9c42145ff852217fa669c63f214516460498fac8a73164429c49d58c6a27525b4c3b30b7128261e3912a940b092c0c849c986e60f024e2c3c70392148c0c89013031605b40b785b50d5e272400289c493930e3c2a6901f0af5271602088430b011f763e185c989be43522e0c4730b41)) (q (ReplayFast.packedGroup 6 0x29bc53986f514ed2cde539870d14c129ae0ed81e71d2929a67088e4319da392c15281db144d287e5358a69143e155c5104a698ac629a2535ca2314da15645354a4f9432156c5274b3596c204ba3f4c7e9166e157459a4aab80763c62552c50915562a925b1cd1103ba340a598cb3b1962037c6604b2fa2e6332a596cb31165a155c5974b619ce60322555c5610aba233a552c8d113ae157c4e14aa395462aac5b18aa516c13a2e23d84791305253e19a82b69063253c81188309ccf044c83a4aaf90361fce83690d688a3105422890c08f1f1fcc47444978e9a1e3c02b8453092d179678b85e5155d345e00f8d16973b0f645ce4e338cc23d1431985b29c53162c1e480f308c607d47dd8fff0b71383e83090d7093a0fd2147cdc5003e32e20c0c181051d3836242841c8c4318842ae86469c1301141f78f3e9b87136483590729a030a5c8cb4c0389120c243614b5fa0aa204228dc51b205a1aa429085b48a3716dc2dc85210a364692287c5150a1e3b2a554ce93054a38a23eace711c2e0a9473544a98952413a308c6170c2211ba1d0c7d313c20e82240c4150faa1202553c6050c2214ba552c559154d2a8e5518b5f154a154c5544b5f8ac2156c5af4aa38ac6155c2ae8aa296cf15442fa4ad98ada3e8a2fac5c30d9e17d4400c801105d1ffe2e285f50ffe1fbc40985370bf6191a560cdd51c660a9474f47db82f236d2060c0c10fb52ad626c8fd911612ac683087cb0341131e22a912b098d2abe83690c494871fcc88547a7a2020eec89f469b84223c7a170c69b0f4e0b9c1708ada8f4f1a6c56082e515611a6e16d82df05ae2ad234cc709058e0d3c3d387928bf315840bc8aae851f0a3c8b843578d3217e434d43538c960a040cb8b6684a30d5c1288352947709e442690a4946728cc16482e305c2290a519ca3b14660b9c56c4a3b85a20b3c51d4ad585c60b4456a4b6b8c4a3dd482c4b0b85860b7416a8ad8960f2c245838b6b16152a6e6e88a9b19e60764680491b92361f2c81c43fba0721f2c1fd4b098d922c22307c2830c1d2f2e26c8e66979317ac84f458d8a3e163251ec63114790aa619682a88487070c1214bc7803e2ef25e2c1ef21fd2f0e1448e0e976f023c6e14585813616125dac09720992ec61d18c029753400c8824ba79d162ca25d2c6d30ba12e8e41084b6973f1b5c1f58b9d8bae1744100853320312dde1e98b7687bb0f743c745cd8bc2173205ec0bd0f8516360b785410b1907ee0fd85b68bbb17444b08fe48b0b12a480244738a1a16144f087ab0f7611cc2ee4b9b9f56435a5c4d0a103152e1e7d88cf4970b3e9c6ed409181223baa5c0c63b1f1614ba5becd9d19752db65b58b07161b2dac5b64b09961a2c1c5b58b08961b1bd437e86ef16192db63848b6c96d71c3c37c8b6a96131bd43768b0896d71c145b54b7981c6414a5bbc4c907ea41b47064b7583fa39b205ec75b01792dce08e90be96bb13ac7df4b4b88ca119c1dd83eb0dae42742db85d10d52418a282c6b1213907de07881f6833f067c28285488b4f042483043a18742169a58ac56320b12c1614b86350e5a1992557c70520f5183e09f860e94ff08ec84481ac947b09f411f47df8c9613fc3ef46198c32182c20d4a35955e2d2c51e8a33058628d251ec2d5059228f253dca7b146d29f653e8a7f16021bf45ae4a7f8df61c4c5874a7d8e1e1c3437a8b0494f70b241708a408b1b16342834a1388ba3fdc7d787a8855319c4154489b878e1abc84e4083881a025c041475f8c6e1992060c75f0181226601b8bea912b42444d1489386760cd434043a3975a007c1d1476987d63f4a3aec1ef037e148c0c847538f96415a2cbc58b078e42621d1c1cd006d07960398036839b01b45be40d58f82016e3a690ce806f3f445d28037173a0f4c02d8109017f3fd42e4405b80b6079406a801716e602fc5bb40d583ca016c3ee80d50096034c5e340bf87a608c411a8bc701a6012c3a187470e8a1d343bc87c300ae40e408380bf01a207345e441e580b6074c1d181e516ee47a458a41e583a6077c0f28b7523d22f2a1d1c04907e200d403d41cd88a613642cb911881ab00745e191e903d6074c5e280e1009502fe11882352289016e05f83d300b61d34118823500ae40e40838bb680b7016c5d140bf817e1f044588bb4817f2df477a805b80b641dc5da40b58f82172202dc26304ce02d4097826504b22df45c38ba900b635b45d68021174d016e8f2810904622eac06b81dd1426013453d4037974a3f44132826304b2099c118822f23c22ec405a812f01aa2de45c283d30212419c02d803703e61aec18d831501a60d241b38b9b09c21da201bcb89054a00da02dcbc1170204241e9826304b2099c1328b85016a08c45ca84d901b2016c05f82a5171207cc4498894817f29ec50981f30201016e22b810904c609641338265170a382444c80bf0eba1d4c1d181cd00b522660e9845701b20424118822f03963edc02a87d10692462423f40d587e2035403d8bc1003a2e7a01bc231113229fc44d803681ab03548338a7d03a647763ee804a94fb47a48ee4895912a00dc53e51dd803a2e9a833c3f100f52ec68f08ba51fa22ec25e3c26304ce08c411a80c920ce38e25e0c1ef23d12ec65e383c7046208d45be8b9d17522e8c1e9804723ba118c06980f501a22eac08381db0096) (ReplayFast.packedGroup 6 0x33124bec15b1005152e134854912c1140e2a4854b0a061b841f585d68f6f14b40f78528834b009c0d285488f4b3ed48a345fd87ae1eda129c4ff0fde1804129865a8ac319cc319871b0d7d05463838150869b05dc2cf86270ac20ad440b88110fca1f3c28c85fd0699188614286210ec73e547e747339b4a32ca2ffc6790d89151e16282d715ad11e623c91af217e345223ccda519c106c680b81b0883f21341284407810e0c943c641ad850e06b48448a3c85fb18ac0b9823b211245ea17ac357169a08ea16dc23b05fa3c4a0a8c47506ad051e384834e825b416440c8f870fcd030e2d78e4880732d0457c828501862b8401c88170ee205441488147158a0b6c15f905d16660bd45a182df058e295c57689591ffa445c3028a9d02e215848bd812d15a10bd614882bf20ba2ccc1428cd3030245c452b8a9d02e20b142b0876285b7051c56280c315c205445a08b2b05b60c3480089fe85b7051c5628b4101862b8401c88110f9e2be4595871116861ccc30f8dd505e60c2c5768a5708f21e920a3c1511682030c570803910323e1c57c8b2b0e220a1416d84070e6637540a38a5705ea2bb4190834e880f0b6c6698a8285b70b7416d8b4319a6295a0a8ceff165500e659590d915f22cac3888447163219144bf897d052217fc80082bf00722a7415a8b3302fe11047ec8b1f02a2056c2038f530a8e345c7a5841e8073110401c8b1e93ff111c58c40c396822cac57c87110186110458f844d13fe2cfc54e803980723d6a59fcb41162a2cfa061cb4115f22cac865871110323e1c0618a8394ae051e0a38250818720647c38b41089a27fc8658711050a3f3c78d8251069e1f9c5688a8302760c7c576808f0186017409750cb85ae0b6452b8b43088e2c64220848b0c7a432a4aec3d112b90ae6061833f057106061868180a1b311344ff50cb883e101c58f4fcf86460d3a59cc5630f0b05cc4514763a2f62bb42ec8ad08b23065c0d745478c7a295c1a484bf02762a0c0b583250b222c7c24e808b08822d0479f85470dd609443d1879f0f0a1d8c08b80b715da0bec17b8ac515c208ac7888b331e66159454e83531671164631e85911ea6101c1f28fcf083d1d2e3a5804aa18b40ec1c640298052017a13ec27d230529fe432886902f22202317c62f02f229fa860c27d04792cf62e881a30bad2a4e5928a930ab22c8a575caf5167a0b1c57550bf81ca32e2852c19f0a920ddc00a5043864606541409042a143162c2e8450f9d9a143c73c50918d3a16ca512c2cd1449422e2c583c707de2d1c3f8845f1c112d5e5aa8b570e0a2bfa83dc34105792d761b48b5ca0eb02bc4fb506d84be096c09b45a98b5216b41e0506ba09e16e2831cfff1ea90ece82781f907652e961dc837706ea0ebc2928567174a186a82ac69d0d521fc2829cf371289413e35286b70fe141360ca911ea07306642e5865aa05b0ce409b50258fa61eec845847e90ff07d443f4ff587a63fd4860502388d2032a23ec4c308aa11f27e0c20503b23f02539c1df040a29cc819501b804e0e3c02044ad881612b42375019a0c21f2c45350058e461b8a7f2c30506e13f8e215838c94eb3f8c53a86ff14bd3f8e37c871114c50e26018854307113f6604680ac9fa7161c0ee8fe29fa3162c7944fbf873a438a7ddc6a50c353ede2c584f50ed213f279ac22b064a3cd47ba4fb1866a1cac17883709ebb0d14339909b1eba1b042cb86be9f5f1c6c84d4fa7852e198a7cbc2970e5a1d7a7c5c371228e0cd40664f758c560b6411d4f3f8c6e2612797c16123b53c7e31c901a8527030c02e8130849b18e4149824c813b02748654ef5811a14c217ec7e50f0d0ae617e82b8995f0f4c1e88cae9dd70dbc5ae4ecb890a106a0e6c1cd00e247b274fc2250e712ece0df819096db081484f41cd96da007c0e64b6f96de079603b81e517653a363a690509c17155c4b74b6d806e2eca588cb0916da2c425c6cb8d03be2f621efd0251e5e0f7a5b5c773103208e259dc27f16d529ce79790ce94df0e8c5d944db89ae136c7284a5b94b2296c21e8a5e9433294c50c856314a121ee1ba83a70926108a1dfc3bf14be21ec52e43bf94de29cc3838a6c877b05fc321822f00560efc1de8b3a94df1c345374b3b8d021fc2071c0e31f2e2cec06c8ccf03b2336a5eec3a70b7214ba071cbdd01c603740eb8e0a9c23384468e4e7386761b92721ccef19751d5e3ab8e431981392e6d380d91b35390e65980d9196133be6ed80e31b4d0efe1df9114877b0ef41db8014967733bc66e41b5836a2cea708d1cb1ca516ee6ff80dd19950ece1d383b90b750cae1d98d171d1a12e2155c32b055500fe440803f002921c643888730029352652c862314bd2cde2e390b29003166440085f0965b158c11c4a4194822cdc5304a4f949e294a3f4c7e9165934e61e585b289bb132426e4d17874a0ea425c487590ea222259bc2d1145929de01883e721b129c653b87010dda29c2537c70314dd21ee3808b3690eb21d4223887a99db2d84676801f1cae3b0c48d8ed299db33b469c891b1a912d860328cab003e360a59dc16d03152cc61d383b7091d2bc659d8b3119712b2668b8ea895770eac8d447f78fee0b9c1698aba8fef2b241678af0837306e42c0453185220594056438b87160e1c1f385308d1f1a3c3fb8dd08d1f1a3c3468ecc94ef)))) (q (q (q (ReplayFast.packedGroup 6 0x42743658f3a9f4b316c380856311961b2c4694e7f92f2158c4604c7986e6316c06e85e316de31e42f783af07722d1c73f8fa50d962b127d2c3a7077216dc80981f51cee007468d4e7f98b60ee41d3912b0b7131e61b9839312e91b2e1dc83a706ee00341d78eaf0ce63e4a2f1c0dd18b60ee41d786cb17ea178c3a3cb4717fd178e1b98be90ca6056629a85e31399037662d83b9074e35e406e81590d972dbc6fb415987720e9c0f985b90c9e19445e887d502b207861f189db13ae1be44ab415983e60e9c184805117b6075c5c740dd98b60ee41db83af01ba0784130826d0c9e19445f68b4717fe179c4ed89d70d961bdc37c8bf11356255c7e3815906e1078606e8b6f07720e9c6bc8c5b03c21d1c73b8dc91a3607d42db85b918f23a3a3a3c1e118b603743a381f51975394e33983e29c2b233c0bc89208e8f2dbc1dc83a71af20dd42db85b91f2219e433987471c2a23bc49d82c30592255c66f89209c2b0ee41d385b906ea16dc7c88673075e179c70a85d72142159410f83e29c2b0ee41d385b90b6e35e473f8e9718f30754729857111c51d1e1dc83af06e63444752806b072a018c4ba8d7b0bce2e7475641e183c20ee41d38d79003a39c20f0c0dd16de0ee41d38d7918b6007473b81e10b7216cc62d8225223245042b8891312f60b644a241e187720e9c6bc8377001a0ebc3418eaf1cf2039c0f087471ade019400b8c788e8f135c1dc83a71af20dcc73a83b7075e004402587430e8e1d143a687790f863fb48308fa51c2a08040838e171cfe411c2eb4e5387720e9c1ba85b70faa19cc7c844db89b63afc2708e5291270ee41db829711260dc2895c225223344644ec89d70e0a255a882ce25135e26cc38089aa9ed7223444387011115389671289d90e1a277a712c7070e06275a637c96912f61c1c4ba4ba18ce60f8c4ed86f913ad0f7e48c86ff124d037603883df16de03721efc07107720e9c6bc83af171e2f445a38bff17b60f7c0348ba08fab23d447786f511e1037606e8cba87c744ec37e870f13c503761dc83a71af2316c1bb8373220a037441087d50b5e176433c87e107c61fc413486330a9a29fe111857a8fab04d43ea822512ad1f5609a87d50dde08944b147d5826a08944af4135826a1bf438489e4826b276c37989d881bb0ee41d38d79220a316c09a80dd0b66276411289570e0a275c2d5c57112e9037609a83b9074e35e488283b7001a0ebc2d580dd110e389409d8104826b0ee41d38d79220a316c1db800d075e31bc09d81350b56037489587d50e1e041444547d58b5e0ee41d38d7918b645147b5863f0faa3c9c112895b0e1a25323eac3b700220344082886b10de1f541108a7ea28b316c1bb83732276085c11083e30af647642a6513b92c61bd44ad512b81ba16bc09d83b9074e35e462d91410c663dac895916f020a21ba895c6fd0696249c4e58e7102f2088c46a413598b604d411289450e1225ea88cd11712be1c044ad51178e1e1c244ef413587720e9c2d98c5b0ae20ffc11281350e26445638789ae826b0ee41db83a7075e04d4383895e98df01dc03c801718dd389603c911481bb0edc00880d31c4a3ffc75380dd1c4138961db801101a6039c06d8fff1c4944561dc83a71af2007471b510598b60ee41d383750b6e16e47c8867303c223bc47a86fd0df61bd446f88e7160a23c287fc55911d92eee3bb8bbaa1c725e42208966a1b3260c1ff896490e721cc43e4c5b98b63924665487387fe21ca17cc3b705f105060a088a50292227a844c54f06ee4364466855f0ac626ec84489ce9dbb007c76e50d986ee155c2ac855111a2422446550cb8aae156446850bf87720ebc2ea89cf042a158c46650898c6a1eda75ec19b0a9934ce699801f1d79418e31f818c85cb0edc008886f05ca418c4af506b92220b344945043937e232c2b189c298b73794035801b18b540de81b82c3058e23ca81bc8df05a2257a80bd01711be0b24488501785860b0446d4141828204fc4a64ffd9fc2236c49282d1121d3f867f088dd05c624fa7f0c2c9059a23ca7cac95b108a3d6e22289489ea744fc3e040b5a27e02d277fc01b1855392600f8de49bef0ee41d381f320d5369614481b099c30dcc1c94cd392be2494160893e97ab25a421d84491733259c8948846972f110c2208858972b260c4c68b9386ea0dcc22684411092437c4c04b438c7614a25a0c4290982264a59fca99133a10fc42c4a99887a112c425481d90de24a4169895e814f021c09f80a68393009c8d3410d80ca12fc2758d3519520f4c6748b3f1a7e04346a2881f07d61b5c6958ab10342041c5ce87c107761ec440e410d87a6442c3e487c10ff21d3408681c9166634aa0e4c5e10392153c01a8b95172e2e4c5cc83e5004e0e3c80d8767070e024c299853f1e9e2a642e6904315e92cfe6548b3f1a8a33a40878d3509a2442c3e0874d1656432259fcca919d2207c6c58d2a9667415c6844b2b840a3422057c26704b202ba58fc04708c6479a17cc01101960be40684b19883a103a57cc0ed023a42da1f1c58b07c6175a576c235206d0f161e2913a826b04d44a683c08dbf1b7c8324235846a0204886411982323f82570c52319892b461e78bd48e6737fc2678df688f31ccc23c80e101ca3302562cb3d1efe174254ec7291f4d2a0e232910c94af119c88649ff803e) (ReplayFast.packedGroup 6 0x316c1dc83af11323e2c5a380e30c661fc433988fe81c7015462d801d1f1639640a583af07722d1c44c854b076e0ddc1ba8011038e0c1c17883090d4e3f846c180cf09b613f45b1887d01c638420e3c2250a96316c00e8f8b1cb20dc40e3805502960dcc7f08fdf09ee300c5b190ef0f712d8e473870d11e113de1db80111b063ffc3dc83059f32219a0a5c3031e81015600e8c5b00aa0a340a58f8b1cb20dc41808ec3203e01520a5c055203e015400e8c5b044a2d8c2b683011d8501562a5801d18b6052c02a84f7060a08945b1856d80e21ee2182c30516c601c47f0859e89ef01540a5854b18b613dc2f6856d060a2d8c74781d91cee3f860df8e848adb316c27b85ed00aa3724346892513be1bd44f2822510423f8227bc22518b6007402a854b16c63a542b684f69cb30ee41d78e2b866e46722b6c013038e0d7c0c48dd103aa39f227bc01d18b63e2c74a805516c60ebc1dc814b043e31e42eb81cb06760dc4177893d0e0224fa02ac14b01a60d2400e8c5b052e13dc8258f8b23c242ec7628e5909c215b4100820d041e0dc46c280f500aa38aa2b6c2970a9600741dc83af06e617542eb856d1f020cec8218e6d06e142ee62d801d1f1617b485d51e187720ebc7f28217233942ee1dc8013075e0dcc747821f044e17540c48f811cee45740ec88b4a09713dc14b86650ebe181431a904b1ce6007462d801300e208941138189208642ec47986ef11e923fe10f85d689ef052c2a588ff23c20ee41d784f70ad647be10f85d489ef0ee41db83a7075e0044200807109ee087c08280fd0bae0bbc25580d0a3c3007462d8de10bbe378a87fc297067642e437148ff852e316c26d84fd11fd3e2e7c585ed0bbe3b1a7c5cec50bce3b7a47fc01d18b626cc37789b706760dc47f282ef11ce24cc2ce8e950396087c47f4f8582f639f27b5c59911d5052e6c1801d18b60edc1d38ec302963e64446870710fa3e5c24a8d019bb60bb63458de082970a5c3278d83003a0ee41db83a70026001c1d780111c72033c7c58fd505da1fc431a8d011c862234433814b007d3b0e6c1801d18b60edc1d3837706ea00447b58f991c8637840678495044a2d8c2cd859d138e277c32086f51ec627926c1c3a7044a01425b1c8f314d723c438088ee90cb12ac4ee459fa17637820a5c013031e167c691814b1cf9152e112822710ca007462d837706e6087c5358b6300d201e403887b9116a235c2a5854521fe360a2a5c3b906ee0ebc1b9854b0baa47841b84b6396c617a42f68ec296c73b642f78ec494d70dcc47787b900e201ac1cb89748f731ee45b181df14d63a22432c01d18b6377c432830506120bbc1808227043e3e1474291ed1d2a39f48ae88b51176072c45b51ed8bd223bc8f4c9bf0b3e2762821ce851a463a5473e915d03ae22d2432c3651bbe00741db83a7044a0144432835f044e3e145528fa7135218dc24a8e42954b2a948214f8586ee004c2958529048a0622432cddf003a089c44388650ab2157c2b188831102222c31a8f84970b2e1465d51e58c7a10828f0c25d0a91476642b844b1315472e49091af82f236b28d4c035072945768ae817302ee24728d3c9450ae244628d2c57112f51bce37989e50dfe26ca379c70b0de626da2d5c5ab223145165d79144a31310f44c951838026148c0c65145a28a3712765c63d1d95451e14d894aa28b2eb48274beb87462faa89dc445107944ae4a3843d1291432e2538430a17f273c2ae89ba8a970ee41bb83af06e6152a844c169220939fe8658e7f13ad411e2a88555119d3dd632886730fe13a4e13c8f748d9705cc6d645e388ea21f229ac373007a0e5a167c37317d214d45ff421593be0b744ad415986e63a9429a8eac81bb18d4296401d81ba08545b7837306ee15141dc83a702b216dc2d981ef03ea0b3c00e85e3137e154c2aa89d71ed2233a2f1c5512112155c7b489c2859f0ee41d380dd042a2dbc0ac85b703ea07bc2d9837706e615144e689bb059e00766da801d1a410b3e844855d1ed2273a0acc3b9074e316c06e82151d2616e425281590bc60dd488686cb059d05661b983770a8a2fa45fa815917fd0b3e06e8c5b1d2612941678edb8026201c554c9d503110b3e1dc83a718b6037410a8e930b7219e41b983770a8a178c1db80110faa411c1f1912b217e278c4a0870d0aae26dc7548edb059e0b2455485c5111e249c068890d0686058a85fc6f5217e24f410d8fa5121144ae4e786f513a542fe37a85c311a2156476d504798b6037410a8e930faa0ee41d385b90cf212941b983770a8a275c4e689db12761be44ab8fa5120e086c7d08e849f4b072c2e58e969d270ddc3db85af0c6a44aa73fc55b119d360e76d8e93040a360a63cc90712121c04485421581ba31e410a8dde98f30ee41d38e3284cb09643058662842b0ebc1dc8b470bc60e9c13285330baa17444108e7f0ab2155c2a889c311a224f410a821b213a23c463c895a9cff0ebc13285330bc60ee42e888210baa2d1c1d389d71276154c2ad89bf119e085410d909d11de255c63cc6cb05862f7a132c3af07722d1c2f180dd18b60ddc1b98c791cfe27347d18549154a099459e89bf0d9625d41ff91049cff31e42f180dd16de0ebc1dc8b4718b60ddc1b990471f4615245528b3d1f4a270c365910507fe39fa823c3af07722d1c1d385d1217e)) (q (ReplayFast.packedGroup 6 0x4c80f818d113218d438485aa918f316c07c81a9118e2aa2376ce1d01f2316c15486ed061622643848055003a0ddc0098b890c6a16ae2d585289c3b03e462d86ed15530c2c44c87091c39177e0098aa9031d0c2e185824d061603e417682a900aa007462d911918b61224187863f1f1e177a729c1d91d110c2e02a8c5b0616446418580f905da0aa462d84891c232e3488a89aa971b1c4c38889d68dff260c4d7844b087a213c89489928bbf177c4db86f9135d177e38886ff13c50c2e2ef830b118f0aa4176848901f2316c8a388c69703276c37f89aa918f233c38988c68ddb193c176837706ea0f7e353825912950c2e2ef863305520bb4244830b0a1203e400e8c5b07be18545e786bf062245721efc6330c9e0ddc1ba86a70fe2158433c83df02f239c416089330dfe25022efc30b0dda24944bd85df1e6e234a2efc0f904f2007462d81791cfa2e046da856b13b227442ef8f5e9703316c2f489d88ddb0c2c07c8c5b0dda1c248e546ed81f2316c3848e8e861703e417682a9003a316c185837709121bb48a189a50e22270a376c7f5134a1c4c4df430b81f2316c18589c70e1226fa185cc5b003a14ac02a80f90fea445c2d540f980aa007462d8377061603e4297852b0c76469a07cc05501f22542287c04d03fd03e618582ed0552015400e8c5b12ae03e44af91190b3239f428788bd02f205dc4888e1111bd143e02a905281f30ddc1ba8489129a1bec386896312b619442b086a701f20c445fb8b8d11bd0c2e15480130616143c376830f0622063a287cc5b00aa143c4af801d1bc21a346e246ed80aa0c2c62d91190dda407c74846ed8026456a287c2ed0552015400e8c5b091225344ab86fb0e1a258c2b0895a86170bb41548055003a316c185850f091218ec35f894d0ce615b64b186fb12ad143e02a801d18b6469c4af8de10d1a0ddc75485290c6a19644ad430b83d60aa417680f500aa007462d83770616143c12291a70a51143e4af8c5b00260c540c489d512b61bb4791896286170ddc869830f1fc10bb61548055003a316c009856d05da257c361830f06220c2c0c4818f0c76275435e8e5312ad0c2e02a82ed12be0074361831111be0c3c4888b810b3e254407b80f102f635ba176c055003a316c76d830b0a562544176850e8617316c00e8edb1cee1a3c02a8ec30fea25447c288bd02f205dc1854f858aee2512761cc5b0d063b0a185c8df0616244276dcc5b0d06015488c8c5b003a1a3c341901f00aa004c74881eb1db6063a748cc5b0026469c4a28577031915b662d801d1a0215b2747ce1d119d39de73e868b1cf1387679b897497430dd41b990ca8adb0aa402a801d18b6004c2b68f850d860c3c1888e1d031e18ec5d086bc9c3b0074361831118b638742cf8f8a9c3b0074361831118b603dc0788f8b1ade378470bc1d91c823a4470e807100c63a3c83b8d769adf39e471b8e1700e2018c73b90771add3e2e478870f11dd3e162b68f4198b63b0e02a911890870ddc0b98177124a271c3ecc6430a5d15b6154856d0fb222644218e1186164502421c8991086249400e87f5138e46bc4694b638fd6177c40549b98c6e106a3fac3770fe9226600e8377113218d48d285289133004c80f818d10873cdc4bd47d980261f64421818f031606fc40348438026275480f81888fb300741bb824d0fb21fd631a852e8fb315b44e388f30552007462d892505aa05ec73e87d91ce115b6154801d18b61b0c319830f06221b2c2b686fd137e1bf418789210dfa0c3c18880130c661b2c0c78de111de1f661b9859f02f603c407b8e751c2e39e471b845713721f44031874d0b4e35ba2b6c2a9003a1b0c1878311002618cc365818f0d7a19cc47a89270ada272c2cd8f848d970ddc294852f0ae63a122b6c633003a1af433989da8553015400e8c5b10de15b4365888b05521c2c37f888d111e18cc33986bc85531b2c44582a9203e21a2154c87d0d96222c2b6805510de007462d83b9074e0dd41d7823704f2210c44686c30c660afc21186bd215a21dc7ea8679111e18c411e831310d61bf46f08ddb1b361e040e984570f2211fc15487d90b0e1fd2421c56d0fab0074382cd0118b51b2e02a886f0d96316a2b6c05510de316c2b6888b0d971c3c443456d80aa21bc62d856d10fa1c4c443456d80aa21bc2a58843106e121443b83b7074e0dd41b9919704be10d421f88788a97316c1db83a706ea223424a870511160bc631b842080ab01540b482f089ef10fc4cd44db93ae276c37689d885e301540af82f0860b1bdc4eb42f189b600741db83a706ea0bc436191e5091d0bc662d9105060a01540b282f11356138e4c5844910ad0bc600883b700aa05540658c5b00da0bc226dc36500a90c161db863710f50bc61db83a709262e14446870710f9071e5d686a680ab152c02a81c7044a089c47788cf05e23f84365892085e30edc00882eb0602033c6c18f99110d071e02a854b003a0ddc1b9822511de087c4838227119e071c146837104d20cec19a8e5913b624ec2a68fa51399071e4778fe1124205cc73e8e7103ba39aa071c013052e468202ac05501c6071c178822506090c1e009863b20c50c1600e86c30ada316c3ea8b630676138c84d42f181c601542a5801d076e0044038830705e20c241818fe1019e167c18241c7a2de0152071c055003a) (ReplayFast.packedGroup 6 0x3e042d980e9029e08841b280e303fd053e0a9814e82bb276c38389b682a703a480f85de829f0ee41d385b906ca03a414b80a3076e00448a0815d1042054c0a780d10ebe0edc1d3823a82a70d9405183b9074e16e4074914102ba20841db849302a508ee246810282bb23d449382e31535054e1db8011019e054c54d8af110cd03a662d908901d1054e0a9886705a623720a9c2e705a221aa074cc5b04761c0c09a894d02ae04d411d8c5b0e062534074884508f6028c09a896313ba129c7ad40e998b608ec3818135129a028c4b1813b02a605741548f2301d111ee09d816101d304d444f89290cde21bc40e82ab016e1e643b080e908e211ec20e8946847f060c295423b826a256c8448c5a835b112c42d40a38146316c36481ad09b5071e1ba8808835b1bd437789de8147316c00981c709ee101c0d6901f047624943188669160a153c051897a8477316c27b8407035a18a437781c7002619a4582854f12ea028e79b856b031a028a0d6c98f0dde262a051cc5b0146271c4ec892511a6274413d81790b86202c3f68783047d028e36483af0772174432486ef0cda24844df88cf139a08ac13d817909fe065c05191291336100c3a087810fc608ec34685188147248413d822b0c92215c51e81ad1b721e0436680a30f1913de27b86ef0de226aa27bc9d90df626ca0e3c13518b6257c3778956826b316c0e386c90269071e1a48c5b038e44621f1cf63127d071e0e38c5b09ee0f8c4bd8571076513de0e38c5b138e0f8c4ec8407131e18b44bd83b31e6e153c2b588d3203e27441408197124a13fc0bc81ab21062d8c3b5440786ea0bc2132c555032e0b0431741c798b60f8c20381c704ca152c27b8c5b0e120ddc1b98135131626fc5d08b650c5225d44cd89cd1e6e1934201904709fe233c80f8921045605e474987810f0e1d043f286850a3113de62d87090c6a261409a898b10ae2e8427b440784ca316c203856d026a316c38486e70b5625d2322cf810ba916ae1d783b30ad623622b6c3e318b5101e62d840707c5152e1ba86370616152c20d44ef89fe420a203c26518b61c241bb8375026a241c4558ba10646266c326808b09de26fc4ea8635119e26147b18281032a215c49d813f045a0b1c2038f6c89df316c38489751e6e233c80f8281032a24840bc8f3486170dd424389b884cb316c1a49118838f316c1a4911901a6316c384801310ca107480f81c704ca15c42bb89bf031a262c49088cf02f211ec6d9426598b61c244ba41c781a6219420e82650766071a132c265203e034c432841d05be316c38583491d16372c6fc830b062d0ece1b983ff07250c2e327801d18b60ddc1ba86f31ec618d44d2850d0a2237ec1d98db2838f316c385896912ca25fc7a38ba1108e10fc4b340f986ea01563228422803b316c347830b026a03e406981c70616219402a801d18b634044af430b8d1e015462d830b0faa0f7e2d5856c86170c2c0e3864f06ee0dd41ef84ef038e18cc07c80d3003a0edc00886bf0cf2033c6e28d9b01ae369a456cdc51b36036c65d47d58d1e015462d86f78b562532277c30b003a316c1b984e709de375c6f08dd91bba17b4863430b874e03e41dc80d3075e071c319801d0d7a1b0c7ea8b8500aa0c2c33c81f106251a3e18580550faa1bdc4af81c701f2034c00e8c5b06ee0dd4432868f062e3d8c31b894708f6376a3eac1c701f2034c00e83b7074e18cc3398f750d7a1c1612c91968def071c07c80d3003a0edc1d386f71e7e125438280f901a60c2c0e386f71e7e0e9c1db8495124a263c16b8dc51bb611dc4d982a913811bde37b80f901a6071c3ea8865876e0e9c1ba82f109291bde07c80d30616004402a83a710b624940a282d71b8a369c18b89dd132a3d2c4e043e387c6276438989b287c71c2438589aa8617407c0e342ed86ea10820e3cc5b00aa071c88c42a9876e004406788650195071e02a8c5b0552071c117863f1eea0f8c17686f913b50bb6117863f1eea03e40698055003a316c1d389630dee25341768051061a1b0c4ac8485108a112c4a342ed80aa316c117863f1eea258c37b894d002203e406983b7003a0bb4067837506e62e147cc830b090a139c4228947086210fc4a442e58c7a0dd420d41c780aa22b448881c7083a251c225843d108a44a44a441c780aa03e406981c71b8a0b2c1728928915b316c1ba86f923ca22b400e86c301f2034c1d388c7003a378436180f901a60edc1d38011019e0ab417d8dbb00a2390c65d899503be426c47a49c181a60e9c463cb8503e20142456c0f901a6316c1db83a7091e071c6e2834b05ae0b146d38927121e139c4ee41c786ee0dd45d781c6855303e402a837706ea256c15488c712460b5c5d78bad1159231e07c805512b600741bb8375045e0bb449e82c5175e22b63538dc4861718fc117837706ea25645d786a685db18fc33c82f70d7d0aa600e86c318b603e402a895b1382034c1db83a70022275c1f18f2701960aa45c282fb00a10aa66ed80d3076e0044067893d1b36392c05b8157115903e618580f905da0aa402a8c5b118e44643878711091226aa463c30b01f20bb41548c5b118e12244e0cb8d135d231e1858f409133446462d46ed86ee2702185c6ed01f20bb4154801d18b60c2c24485610b572e0438986fd136d0c2e463830b01f2015400e8c5b06ee))) (q (q (ReplayFast.packedGroup 6 0xdcc305863b0fc6284a5c6c63317133dd45c0c259224d15be1bb83730add2dae117863f0c352d8e16a88dc960b2c145ca4b4b8ce618cc8044b378f2e0b943854b0d929210ec4a34aad86ee0dcc59b86cf11ee16fc2e18aad123d1f9e16087e71b9237443cf85e122a924762cd891c8def38444a6895b0e1a255a1efc3df0ded111e28c8b952252111a582c9af08762672223c44723112b561bb83750d5a2b5430d4ad995e221da56ac3b7002219e434f80cf0f150c1618286fb0dea26ba182c30513552aa61ba8eca953b1c7c8704a6b8c7a29aa54dc63d1ee929ae1ba848b084528a6490817311dd284e1bb837511b22a9432989c10c763dba4eac6f50e1a26da4e0c37706e622642a246bf8b961afc4ed45cb8b8e172c4e6455b8512065c2ad8b6b035d26e624c849f093622bc3c3899e90171fac2e1880a930b275c21e899a9303263c2cc898a9283061c3ec403f807e223248cc3b9074e16cc82e85b891d7065c88f48df93b2248416c89568aab155446948d99cfe23344e68563139d177e2ef8cd2842f085c73f88cc918f227c0bc89210b32249244fc8d30b32233a44cc3b9001a001c1d7801106e6224e59e90a50ba103762b880dc8fc73e8c3f1487d91de0b8c490403f8026001c008803f0b32221a3ecc3770fb121961bb8375045e474a40ec8df05b2236a2efc5df20d5200632786510e611fb64eb82218442266a2b9c5730fc6275a3f2c9c310a611144cb47e38ae627342a989be8ae742fc2a885571385060e2b981828fab0ddc1b98ebc8adf066c2b785488a332e5428c844b089226ba28cc84f0a322162385c7d510961c2c42447d58faa1c2c22189828fab264c22489808f331e5c3a0c7990e82264c226899c8f33213c42c844110951e5e1db8375075e0dcc2188435013612e23c3c37506e6026c21c477f86ea0dcc218428385160a0c4ad47618c56187c4914741888a110c4d7470b887e10ec4274135826a038c4af40a381c6028c4f2418387720e9c1bb80dd0c6a060c2dc85288e071bcc4798f6b11dd1bce8f486f18b3a166c4e346e78b8a3c22371c6050dc51b6e19086988d9b023c81646cb893a2682322c2890c891afe2e289d28d1f170c48245df85b20b1c48742558502177c3d185ab04aa24f4322c1af1f1a2f0a2d5c2810b5509561408255032e051c16389388c5f256c4a985e985122f0c0cb8f9c8bbf204c3b78bc3035e065c4e745ab86420b1c0a3458f8a9e038c375837706e62ab42b285bf12da2004367456d86420b1c1a7455591720b6445e454b937e15644dd40dd86ee037210bc2171cfe158c4e6453b82e2210a126c26704990f7e25f83de8a3b18d43654519888e2e4a288c58f212113de318823c8527053414944ef8ac64132271c1f322690e2e013838a89b70194624448785ba2b5223dc6fd16190f6628e853a87130b447b043358e56300a17fc63315390bf61f3838881c71a0c07142e7857e28a216dd1690db50b4e1ec8b9e859b1784790427b87522d2a126c25f22ed08ee2728a1282c7038c09a895f043e316c07189b3026a257c71289d90772004c1d783730baa3e044e380e911a6157c11288f3031605dc6da856b12f503a61bb837315b1038e62d80e301d244120aec03b072903a60b1837301d20ffc1ca40e998b603a4380815d10ae00ec0b1415d81d2316c05180e302ba2e8438090868443111442b421786ee0dcc2a78e7f0a92273a074cc5b01c608ec63c89d7014605740b180e907720e9c1ff8225044e29ac2dc88d10b3a085c0ca82bf044224f41948f6103961e5c74c877f0bce081a11dc21f01d1058e071816312f1088619d867d057a0bbc154421790423744168893c82c7316c380897482bb278c38089da81c703a414b864f01c6028c1bb837302ba224c1b8826304d20cec19a8e590fe2407c49389410a9a187431a82cd12fe3cdc0b1415d829e03a414b80a307720ebc15f815d07663cdc2b58571203e199430e860502c60cec8f7900482f7457446588b902f622d20b1c9db11aa274c4e589270b3209ec0bc82da82bb028c4bf82bf029e03a4327801d18b60cec0e68df7044e085c6c1804d02c6087c2ef87f502ba47b46db851112d9085e07482270c9e00740e68df7057e0ee41d78373043e0894334854f21fe191400e901f0026062c10b415d91c623f4460815d1225085e10b897511c6007c460859902ee33ea10bc903119623ac48e815d84f60bf20a7cc5b18de0074074829718b6028c0ae81cd0676193c1dc83b706ea0ebc1b9814f0cd2437c332856b0c0a39cc37184b50baa023c8cc414f81d20a5c3af80e318b6028c0ae833b06e2004c0a78217100e0bfc2bb85710316093210bc9190e0e24820a7c23701c603a414b8c5b01460574327833b06e200740e68df7076e0e9c246821713560884745868b10fa3f940a785df0fea36dc0bd89a4844337ec2cc85e9134a15c46fc42178e0e138a074c13518b6085c44c813501d224443158957128a0ecc79b85710a9e15ac45e895112a609ec0bc81970b3213ba074d01f113101561ba848700a9038e09a80e318b603a410bc94d0e0e255a074c0e3026a03a420380a312c62e844a48167128e10fc42240e382d2038a0a9c3751371053e473870711dd038e0368c5b014605741ad80e9052e038c85c900481c703a41dc83a7075e0dcc0a782170baa) (ReplayFast.packedGroup 6 0x1c743e68673076e0e9c1ba86c50842123a359c6bd0e361c7432880c306ee0dd41b986ad0d660e5401d86191ea221244c6844d13051af63e68673076e0e9c3ea86330ac23dd435e83110e091f5662d87cd018608940e687d50ded151e2a389568fab088c33986510fe20c1c1bb837506e60e54039806b09fa1a9c0ff47cd8ca2030c1dc83a706ee00341d78373039a37dc07490551d5e2d2c2db8c5b044a1bdc1ca807309f91e8e1b983948f430dcc0ae479f9c2a26fa3cac651076e0044188804d1e5e040c082814d02be2d2c06886f70462415462d476399c2030a37ec3b7075e1b5425946fb8c563a4c5a6869483971bec4af81cb12211bee37d892505aa23ca37dc2dd10391bbe1dc83a7075e1d5c7ea84788ddb14ac3768e848dcf03c48ef46cb876e0dd41d78373211919c6895895a85170a2c4ef45ff91e22cec46d45f982f636d2182c30513c627544ed45f18d3e0b922ecc6f70e6e316a24fc49f136e1b2c459449f893e229424d88a0893f127c25189928b03086c2eb457d91a22cec45c4389876e0ebc1aac79709650c8e2c087d50af10bce44f88ca85bf0ddc1ba8b6a856b0ee41d382250b6e1b0a153cf7d214d0a6e1ba8ff08517275c2ce88f0839708dc171881c828f0edc0a341838c3e0a145af86468303187c14287630c8d05de1538f1082a7058483c41478c8221ea074c63b1ee9030e0618969028e25144ba871318b603a439a87370c6625fc1939169075e0e9c200837706ea073482a86ad0c3619ac33c869f125a1f9c4898eab166d03a60a380c312d225144ba871318b60ee41d3837706ea06044bd873901d216542d981830c6a23047b18281125a0b1c2b687a10f9e05441ab896508e2054a074c147018625a44a289750e26316c0c0873912f60ddc1ba80e9030618d429487f511823d8c2a7856502e20a0449689710ada065c89987a281d306040a380c312d225144ba871318b61ce44bd837700260dd41b9896d0b32189c07488c10502157c0bb897116ca23f41918699125a3d8c31c865d0bf105de4b689751182157c1dc83af0a6613fc0cb857d210605dc471821911fa175437340e9830225ec4ba8599028e030c4b489450e26316c39c80e912e2154410e88fd06aa17143f587fb0be106060e68147128a030c4b489750e26316c38d897922d20ddc1ba8f750d5a18fc3f18913025a06020a3c147018625a410f8227044a07344ba88fd1182238c0ca914d125a072c194828b12fe1bec2e386712166283c103428b8e3e3dd462d86330e1a25e20a3c97b01c6051c391897512f2087c113828b11821e544098bc2851723f4071822506ce238c1c48181904224b20a3c0c3076e0ebc3cb84b312ce051c4b8897f12d2126c1dc83a7075e10044ba85d10b863bf422184df108e0594732414792fe25a43cb896709360edc1d784b312f60ee41d38147080225d44e0856512da16cc2cc8efb0886137c42381651cc5051e87189688187051c14d897905be030c142828b04fe25144238913038e14c44b28093087a259a061c2b512f225d44bf86f518b60bcc1bb837506921cc45cc880f10321fac7c385ff057e060449682310cf2030c489863f0c3609b43f040c3830224b433c82bf12fe0ee40098007075e004416b82d510e2238c24485d90186175c47e896d0faa40e44b8418185820b0c489818111c517fe19386f5069d0b7e4ba8147053625e417982df0dd61c74392897b128a187c142864710323e1c111821d11c623f416e8fce85e70ddc1b9854f0aae3e8c4b842df98b61c3c15ac22712890a6e14d897f0e42038c5c6897a8537051c14d82b512f61c9c4a542b5828e03a44ba89710b861a0c07186ef03061cb44b689450b32189c19390a910561f340108f12828f25d446082b512f20bcc4bd80e30dd61cb4390894512fe0a041938147138225c42e18559032e42a4416876f004206aa0a3c2b512f20bcc4bd80e30e5a2514390897f064e19b4460897505021bac16f81470f3e209c4d686cf11fa170c2c7897085bf25d446082f312f60ad44bc80e30e5a2514390897f0cda0c9c2ff89130cbe0ee40098007075e004415f82dd05be450448c88e310e2061c026896d0afa16642c785d711fa171c00f8d528bff0a0431582d9109a051a179c2b512f225d41dc83af0e4e316c5c6897f0dfa25140b48297043e3ec42eb88fd125a171c6e081cb044a238a15ac8c112ea004c32b85630bfe16044b682f312f60ad462d870f0dea25144bf81690676052c2fcc913069b06343ed42b592ea1bac38e82b512fe2704407880b12e10bce4b689750ac60ee41d3868301c61c045e185990b6620647c38b9f0e4a25142fc834d0b56244c471892d05e620825cfc97512fe270444c89710b863c222ffc5ff12ea316c07186f512f625fc31d8b93839a3dd22ffc975118217fc4a2872b0e4a25ec4bf8bc3101e209c4d6821f11f917fe37588c1051225d42b1837706ea07345c9897b0c761c744bf8327173220647c3834f1806415430d869f057e18ec5cf8913128217fc47182c31259300e4ba83b9075e194c5a3919f181e170c4b84b9f857e18ec16082d5125a238c2d785fe9733191c3118aa912c92e4e1a482890cae25d41bb83750d062f0c4008731102220643c18f870b5624b433e8f6310ca1904489896505b213da509c43d08962e623f1c54f06ee)) (q (ReplayFast.packedGroup 6 0x182034c06100d202ce1ff80c280d301a433980b317020c1a059c0b318b601a432883b9074e0ddc00683af0dee07340748eaf209e0ad2059c0690ce6194416f837706ea1c7c35786a920aa3d8c17280b30d4e3d443ca82c5128d02ce35780690ca21c6c358905505ca2f8420a8b9480d302cc34e8069039a0c1a034c061074e0ebc05984010d5e0edc1ba85d900d20e443cb82e50966073482a82731e3238ba034c061016617644e0806920aa089c46c8bb880d327042ec83af076e19541398fc5044e2364605849f02aa01a481640b398b60c140eb8c5a80c3054c030815d01660f7c62d40b380c2054c06187a3007602cc3578b368167030c0a9806102ba17643d1803d025a18cc10b9003060e1a7c059421786ee15c4294412d80c2054c0ae85d904ca030c3d1803d042e04b435991410a1e05ec11e850f0d4d09961188679060d08f600f806b19e5085e0ae806122d21b120aec06102a6057462d916f060905760e680c306e643bc0ae41ff98ca325463a907718790786490891d11b505761d7815300c20edc1aa837301860aa4394914d025a057c03080c3076e004403d803b02ba03443c3874082bb00ec394830902be040434f86ab02ba1fc20ebd16f07bd04b60308375025a4794598415d8caa1d02096c0c306e605740308153166d02ce01d8b3680c3030c3e68011016601848c6812d061a18fc125826105be19e40f0869f04b6097c0a981d700c6085a0ebc3b7002202cc03080c3231a04b4186863f15521e84125826105be19e406781e10d3e08bc56a81d715b10786030918d025a0c347438c5b00c246340a9828d03c104b6061815300c202cc00887a115523e841d380510c7e0edc0f08c5b025a092c13082df0cf21a7c0678ad915e2075e41b844b111504b603080b31f42054c0f08c5b074e0144117837706ea1b0c35640b380c2122418780c306e60e540b0806b02090186061837300c20e52053c229202a1a9a030c0a70912058406187a102a60edc1bb83af00220dcc01a803d07260b9427e84f50a9e1bac3958727025a03fc0828f2f1d0a075c03080d11f8e1b2c118867920aa09bc3f886b30c3a15ec0bd854d016606c6424898d11860a0c0d841d7818600f4053848902c20dcc1c984fd025a3cbc742872b01a612fc341837705721a9c6e4803703ae142431d852f09022f8c82a412d86ee0dd418886b11d0a1acc70f817b0d5a00dc5e940a781861e841b981ff025a08f433c8e0d10ee21a443788370c621c1413c90c10f121cf43d18035014e10fc43084a910f108f609682fb01860dcc11e8c5b0d421a7c8778af0847b030c09686790cd6181430a860d03fe054c13286eb1c1a0ee41d38377001a0ebc1b9823d03c217b42f383b30ad60e542e88e0500e63abc27e42658dd60ee41d7837304e2088c10c81e10bae0ecc2b88df30ad60e5433286bf006a09dc47d88b7120623e447b8265120909c635383131b9108f600989db127624844ab854710ae262c3188279047a051451d87810dd607843c88f37076615c4155879f031a22ac0ab8da2825b0734183812d0669075e009818d0d4e05ec6d5412d860e123c0ff815301860ee41d786eb03ae2d1c44c87f10a9e18f4355812d0f460194059c3b9075e0dcc0598b9d1bcd075e24780c306e6075c137827104d21fc4355839502a6030c00880650f9a085e59a86cb09e9075e1b980c3072a0ddc1b9854d060e123c0ff80c3007a085c363863b03ae1ac418981eb0a5d075e061863b0fe2180c32a8509007a1bac183848f03fe12fc0eb81d30b5e19c41628dc917ca290c6e841d7874e01443538e8517ae2e2c2ff81d717991b1e3ea80c2891f0bec24786c718b51f561b98393072a00f42bd47cd86e601cc1ca46c784620ddc1ba82bd057609b4356448f84620c1c0ff815303c10bee1db8011019e123c17d8ffe891f0edc71c801106ee0dd424786c70d5a3ffa363c3a700a21b0e00f8b7e891f0edc71c8011019e19e4183833583fe054c0f08c5a860f193c31987f083ff0edc00881ff229a033a0ffc1690e5608940e680c303fe0c1c35d84fc860f05a439583a707720edc1bb800d075e0c1c27e84fb1f8e3aba183c37305521e920ffc169097e030c1d3837300a2089c74286b302f607fc154c065072907fe1b9830682a70e9c0098007075e0dcc328867305be1f340ff848f097e1c74793815302d20cd40e68051055203a40c78227043e05ec02f8307803e33e467b8c9f199e33740848ab082a7123c793871d03fe1f34328867305be00440a982bf0d4e1b0c3eb84890d8d054e247871d0ce607fc32882df0faa054c154830682a7123c38e81528fab123c38e8c5b0f9a19cc8688ba11ba237242f6898b0ac217b44c2448f8186123c01e87a28d4f405c4948b63121d123e5c6848f0faa316c0ff86510ce60b7c3e68e850d6605ec1bb8375039a2a6c35347d58ca21b161bb8375039a1ab2247cb930c7a1f342b083b7074e1b1462d86c30dee123c37fc15f153a1462362c1ff06e60ddc3e685610ec6194433982df1d0a1acc2bd86bd96ca1c7c11446b386ee450a353c6a71eee1bfa183d07b062507fe3e686510ce61acc35e804d044607343f8830703fd1af635986bd0e361c7406183730d8a18f41ca803b0a310b163828869058a243a382c2d7058221aa096c915131a24bc09689468d8b) (ReplayFast.packedGroup 6 0x9d43f681930556072c16281af2366263c4c6864511850b1606182c51b910aae33e82ab10410be61a082310772004c00383af002217540d38f6720150a4e1a0867d00c22e84051813510020ee41d786e90baa0be4149821906390be611880c302aa001c008809f233106be15f837700c2028c09a80af018615c4398837504fa3d8c30e83410cfa08c439c81550aea0a7c5d085671002153c3758013000e00441b984ab072a027c01a82751f2a064c0d389f305560a2c323881710321dc47c381af069e0c9444842ab85f2458213ec0610186028c057856707720ebc1b982ab04fa0c146e48315062e013400f8d3b1a5207ac10c8cf90baa341c69e91bf1f82329a182c2ab00c2028c09a80af018615c439c84bf0ace14241dc83af058a0c5418b81d3009a007c0f582190baa0c140108cfa860b290c17dc02119f90b1603080a3026a02bc2b88739097e15d440085091ba20b147428bab03a62e945218dd284fb0aac06180af0aea460c13e82c5804236aa155c0a300c2177a13ec06107720e9c05184e3026903e60b9891e81c7158c6d240af81861d8c0578061014604d41dc83b7074e0dd4006837307fe0f8439c803b0c6a199c12f84350e1502be1ba86410841028e1d383b900c202bc16286410b66028c07c827d01c60aac39782250e06089c10f918b1ba220847fe42c585da02ba155c407015d09f605180af00c20ee41db8013075e26cc13e89df0c6e0a5c4ec80c30ebe2d1466687230cce03e44e888d30f2e279425985d10ae224940c689b90b86271c0bc8e8284fb018405189b306ea0dcc155899f21be09f2155c0a300c211044d9427d889a216a0e3c37506e612c421840f9876e0e9c67f849301f1065689d88c4814702bc0e38061015e3e5c061837307fe0e5401e81550146038c3b086eb0e4a06544938921108222e4491866d165a11144078917104e16145568333112d065603080af1f2e030c1b983ff07260e5401a803d0146038c392854f04fa0b8c10f822511ae21f447888b5032a191213ec0e30dd61d840aa82ab13ae278c42c866d04fa1cfc41286950d2e1664238829b13850aae07186eb06e60ffc1c9854f072a00f40aa837520b2228c40887cf08421074320847109ca1dfc3f2879f0b320d5a051c37302aa3e5c1ba89df10b611144cf8ba1086247040514287933e277c222885a848f23cc42188d282c726044c3414f90ae166442940af829e02bc030824702c60b140714247829e030c0eb815587fe1e820a7c061015e19440aa854f0e46038c0e6814f048e43cc061424786ca089447982a9044e234c29d821f1216263c1db83a710b60a1c8bd876d0f0628f4492863906021fc424a8d830dde22320a7c14f05c906b60308163835a277a0aac0af02aa058c17282ab0026089c11286ed031601a415c828d048d0b9619d82970e460dc2162c7250a310ae6742852b0bf109c601d839882c702bc03081630e4a038c4c7872501c619a403080c313be2e841ff87a1153105960b2898f111a11dc4d94163815e0d9c0b141659d16178c43b41638676018462d91051f4e058c371415580c205a40b2815506d2038c4c7885b089226ca0aac16500c205a40578519029f057c1db801102aa032c3eb81690e46053c1db801101960e9c246898f111a24fc4d989b5115d02be15580af00c2028c39680c307fe1e841b9821f044a0ae413884e5072a0194035801f195a34ec6978b771a950ae614581ad23b2167415ac8e5089620fa0d6c1ad131d09c6061837307fe0ee41d785d7056a43bc1ff837304e2019400f8cad1a8634ec6868d2f0ea625aa15ac01f0036354c0358c9a85570184154c3b9074e08942dc4279818609c61ff87a2815f030c05787a1015e146403087a3007a09c413c42838ae216ca13cc06107720e9c009822500d616e428e818f0e0605ec00f8cfa84e3193c1dc83b7045e18e43f8868105d63c7a11ec54b119502be03083b7074e123405790f10f2e1c2a057c0a3076e0044037816506d2057c0aa80cb15e22b6441b844910e501a61bb83730ae63e8c552406180c201a406183ff015e18f40ebc37506e6111c5ca8519135e10ec86f899c815f018403480c307fe0dd41b981d70bb23dd41338435047a0e440578740847b0dd41b98267086a0ee41db83a7001a0f8401d874083af018403480c307fe075c38f8797047a29ac2238b04847b018403480c3047a0ffc0eb871f0f2e09c43a08aab04ce09cc0388ad484e31e5c439888b088221e211ec06100d2030c1ff81d70e3e1e5c0b2874083af018403480c307fe316c1828b9303ae018403480c307fe316c37b83050c7a1ae437f8b3083af018403480c307fe316c37b82e521e614620aec377168501a68b78633171201a462d806101660f7a034c0690c9e1b120a9cb0d129904b6447886b110e09e444140798ae2030a034c12d1296018403481cd060e04b40a9866b00e201e403b856104ca18cc1f883b7074e0ebc37587270d3e100410b801f0cce1e5c2a7856b0966057406981d704e208f44d58933134e09e619685f484e30dcc6758ce5106233a211ec4cd0036308a0ebc797136e264421d89a082bb1bac183866b04ca18cc3278ad5111e21ac443888111060cb45b341538be2252a096c06100ee04b41dc83b7074e00341d787270cbe0f84200412d80d2158462d81d70166))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c127856d0c4e45e2127c32500f2018405181350dd6269412789ba84cf0c9403080a3026a1bac4e889b3049f050c1a9423d864a022c1d383b900f201842d980a3026a1bac4998939028612746068352836302bc03080a3026a064c1ba8373035a10c41bb865d01661cd47b18079133625244cf88c5132e24c419282810d3106b60518061026a02cc39a8107015e064c32e8801076e0dd41d78373096a045636a843504ce1fc2059c10b007e02bc03080a3026a064c32e854f074e0ee403c85b310021bac1ba83730e42030c2b5815507fe1e8c5d880350fe206b43358333016610c424c84e50da2106c41688c3128e26243b782810b2102ce03080a3026a064c39080af0166030c2b5815507fe1e8c01a81ad0666153c3758949118a266408a884a816702cc03080a3026a064c39083b7075e041c21384bd097e00fc05783a7077201e42d9837301861e8c032856b02aa00d42e881ad09463bb47838efb1b26172c84a81a0835b02bc2a78061014604d4375896311aa274c42e8325022b065c09f8f78821706b4085811180c2028c09a81930e4212fc01f83a7077201e42d9837506e61054088843109d2139406187a300ca3ba477b8d910fe60682088c4190826105401f8193015e153c03c8061014604d4375899b133e265c4d086490cda030c349856b104626642e18252821706b42088107007e02bc03080a3026a064c32e83a7077201e42d988010dd60edc1bb837500220dcc0618735091a15ac7b180d1082a30246038e310fe21b542188f01129223144cc8111021604541a941ad882a100c2088107007e02bc03080a3026a064c32e83a7077201e42d98801075e06b439080c30ad605541ff85d117621fc4335843f0832215c41e885510ba214c0d7c5c3177e1f7a0d6c427007e01841d383b900f216cc1db83af06e6123425a8ee908523c02037c43b135500fe01f816506e60dd486f806f021a01e44c38997087626920b2c0af00c2028c09a81930cba0bb2086c155018501be0868061007e260406187a300c20edc1d380c302aa123405590f500de05945be801718a1043601f803b018500fe11e807900c21c0c05780a3026a064c32e854f10020dd41d78373007e10c421a826701361fc436a87351f9a13a420d80c30f4600d410c801f00d604340d68415130106b603c8061014604d4375895110a6240c454813f13f100fe11e8193015e01e40d881ad007e065c1278599035e26ea127c193015e06bc4e641ad80f2028c4ab859912a100fe0d8823d00c2028c09a80af0326197403c837706ea00fc1938321035a16644e58f63126d08f603c806105e500fe03c81b1029e02bc03080a3026a064c32e854f100201e437583b906ea0ebc1b981cd0fe219ac01f89bf132e110c21f80c3134a261c1bc856b07fe1c8420d87ad137617444e584e50f8a17d41ed83f4807f064c057854f00c2028c09a86eb0a2a166433b899b0292051421f89ab007e0c2c4c041b180f201840518135015e064c32e854f0dd6257c469885b138e267c0d8823d0a2a110c21f86771366263c0a2830b111908f61bb8375064e0c841f189e4836301844698193015e065c4e881af8ad6030a0d6c37706ea0c9c19089db1ec624ea0c9c07900c2028c09a80c30e721cc40aa8ba10fca018405181350e6201e40618739174205540d68193029e16644cd844513ad064e05781af036201e42bd853300c2028c09a8739097e064c1d383b90b6637c411cc3cd04433fe40d041b180c20e9c1dc80790b660dcc647801f00d634ba0d7c3730186064c8d441ad80c2028c09a873101861ce45d08155050d00fe03c8061007d065611e9047139a157c46640af8ec600341dc83b7074e030c03b83e08113397477d8ee51b16363a03cc0af011206b403c8061014604d4061873913ae05545d08220811302240578061014604d41d7829b032a064c2b883c2832b0ddc044864106ea06b47b180af0a9e0184051813506e6030c3d083950aea15c42b380350e722e840d781b104aa065446841b181463e520d7c061050d06b60578061014604d403c8730811302bc044807903270184051813501860ffc39c408980c2028c09a8801015e0ddc1ba80c30aea15c42b387390e6205545d08b4f0326190c4328f630cd606bc0d681b112b623444eb8859133a24f44e78281011208b42d58321032e281a0d8c9410b2a02bc03080c30aea153c05181350dd606c445e88bb058e060a0d8c61f128216540c3864300c202bc2a780a3026a1bac11c88110f9e1a5415f824e835f01840518135015e030c2b887311002064c43286d506ee0dd43218f630e7215d42a783b917ba05c40d7831902c2007c0d84293919e23ac4e6427d931e262c2ce88e4836301841dc83a70b72030c05181350e721cc45d081550dd60dcc1ca84f5006a39b4663828b1532263c30f81b0835f0ddc03080a3026a02bc06185710e620dd40c986431ec606bc1dc83a70b72200443286d506e61b4c1ed87391742055425f85091b9237441fa828b0f861eac54c8378835f028c0309037125224fc16e88dc8327018406180a3026a02bc2b887390e6205542b38575053e09f40c982931041064e03080a3026a200405780c30aea159c2b887390e6205545d0829f04fa0be41bb83751ec614841a082310022153c003837309ca12ac1ca809f006a) (q (ReplayFast.packedGroup 6 0x18401e803f06e6167c038839482eb00fc0ee81e31cd505ce01f801d06ee0dd45e78e7117a21ab20b2c5330ae505760e98061007e00741bb801306ea0dcc5fa8bf31db21ab475481e703c634846da916500e20e5a03cc3b9074e16da02ac1d307720e9c02a85b900aa01e40d481d3007e00741ba869d02ba39fc8cd852317ea44320aec193007e0074358869d03a60ee41ba83af094a06b47c880e904c22d1c5ff8bd122e205cc51485c3124d015603c81a903a600fc376810d02ba3a14292817502ca060c0c380551bc1061e01f801d06ee0dd47b182eb0e6101560d481d31d0a04340c18187001a001c00883bd03a6018401f801d06ce1ce418c81551742015459f827c830f00fc00e83671001060e0e9803f003a0e9c1bb83750d5a0c3c5fc8051171e077c5ed417582ea074c03c81a9021a14cc01f801d07720ddc1ba83af13ae060c07485d113c6170c5ff86ad1d59060e01f828b1bc105d60ae81d300f206a408686ed00c200fc00e82bf02ca275c0ba821505162fe45d2821f1dbe1714484417583a60afc0b289d700f206a40868533007e0ee41d780e90ba2278c2e181af1dbd05960e9807903521bb40ae85251d0a05c40868165032e00fc00e86eb051206ac3b587730fd6206432385fb0c46187c29b817501d2060c4c585c31321060e8008aa90f3105d61ba8421131d05760e9816500f21acc55387d902ba0afc0e5894f1ff905760c1817502b9060e0e9803f051643ac4914175807e00743758b39124a16740ba8e7c82bb00fc00e86eb13ae1e14490410d86ee182c8cd852e80f3074c030803f07720ddc0c3807902ba04343058bf317ba15d48cd410d80f20574030803f003a04342ba853507fe089c39c410d80f2061c01f801d0dd6234408681830fb215f20c1c8cf02ba234c2ce810d007e2fe40e986ed00c200743758e85174a219476f866b0b8a060c45b821f1179043601f88cf02ba234c2ce8bf903a61bb4030801d06ee0dd417182d1117222ec32187d91ec62e9408688d482bb074c2998061007e00741dc837706ea0ebc0ae86b30aea466c46780e90ba223542e18bff1dbe1ab475681af83ba3a5a03cc18703a6018401f801d07720e9c2dc80790aea2fcc5fa905480f30ee41d381d30b72064c03c919b035901e64678533007e00741dc83af01d241542e8807911a906b601f8bcf03aa2f620c9c03f2289061e0e9816502b3153c01f801d07720e9c1bb8375075e39fc2dc84a50c761ac40c28159168e226482a871f1ec61a9c5ef4159807e007435882cf02b2415411882270d4d05962a781d300c20ee41db83a7001a1bb40a9c03d07c1053e01f8dd8828703840f3804a82830dd41b981c721be050441d884f0286211209ac3cd22024332088c15b0925042e1db83a7092602cc59840c3a3b61a9a044c6bf120e1afc347890c80c301844b280c300c225945ea8975007e007437583b9075e1cb43908727128a25fc4bd832702163ccc460811112e217442e18559215220bc0448350822315944e0410b807e0074393897b0e4225fc336872d128a0c9c4ba83b9074e0ebc2d9896d0b32042c76c81110b1e23f42eb85c71dbd04464bf8975007e0ee41d789710ba204362e18ede821725d42a78551138225c2061ca1312f102ce01f801d06ea18f4211869f0fe101861ba8061084102be0a7885a80c3190431b806081473ae42148ed4811300fc2ca859d0fea238c11281eb030e251475682d9122501e62e18bfe80c3107401f8061011201a45fa80788113018420e85790ca601e601f801d12da25d42cc897b0c7a1a7c037cb6f0fe1018620e803f003a0ee4806837506e63ae44bc896d12ea157476c8323047610c48908ed4807f00fc030803d0185018613c803f00c2028c09a80c30e7215dc057403f80f20184051813506ee0dd41b980af0326197408580890e6a3d8c05990df02ca054c140803f1336267c4cb86db126100fe03080a3026a02bc0c9865d100200fc0858089018602cc01d81cd0fe219ac1b9837521be05943d1815307e20ddc39a8f630a9e1bac03785f70ffa20143e78f87021a10ec20a84190d2626ca086c98f0b5624ba037c06f131502ce0518061026a022439a80af03261974400837506e607343f886d5086205943854089816600fc0578061014604d40c9865d0cae0e9c1dc80790b660dd41d78373097e1c840868411083613b427284f101861e8c032856b0ba20f6c04483f50f821f143a687bd089e015c6c684291b2502261b98088821b043403080a3026a064c390810b015e0ee403c83af0222215c423885b10ba214c424856b0cda18a420985d1035e2152088c061014604d40c98721097e02cc01f80af0a9e0e9c1dc80790b661bac1d783730222263c4c58947132219b419380c321b215ac3d180650ba226242e185f51b2a2ac47794111887e0442085c0b306e6224408584a9118a059446180c302aa10fc41e410b80c2234c03c88cb0c4e02cc44880a3117a233c057813503261974375837706ea030c39a856b1ec6071c46688bb118a192c27f822d0cde0b1c3c988230c02100c0d840b3815e01840518135032619741ba810b035a02cc0d8c421118506b608580a302ca251a059c2810362022c0d6837700c2028c09a80af032619741ba80b30e6a3d8c061856b007e200437581cd0fe219ac11e822d04ce) (ReplayFast.packedGroup 6 0x14603083b9074e0dcc028807900aa01a41ff85b30ace0e4a034c07900d200fc39c801c80ab01e4034803f003a1ce402a806102aa21544e7806900f200fc00e8731174211144cc407980d2014402a819300f2254c042822f0462247c1608938810b015403c8085134e014401f801d0d520edc1d790551eea19547e289d31332126c5f8408580aa01e44e78051007e007403083ff15522fac4c490550caa10f44cc407980a200fc00e86af00c2194c82a8beb07fe06a2034c051007e0074034872b0d5e02143298078810b00fc00e80690e3e0144357872b043e02240d4818320a901e60d4905480d30aa4028c05500c203a403480510aea15bc4e688ed1376166c0c3405180d203a402a8061002601442b3810d139a233447680790b3a274435981891f4203a4028810d00aa01a4030856711da273446680790b3a274400986b30312273c042815515522154225898880f301842b388ed007e00741b98bf91d7201e45d28edf237e36143aa8d7480f300fc3ec80f91cf9014603480e9007e004c2bd818b00a21c0c73e817b00f2029c01f801d07720ebc10f83670bae374474a8edf03aa23bc47a85c711ad029e146803f1cfa091c00e83b7074e0ddc1b98b650e4a3a548c58dd12056075424688e501ee239a03cc0e900a201a42bd803f003a0ddc1b980790e6101460748013031601a42bd8e1f007e00741dc837706ea0ebc1b9810b00a22fdc75c8e7d0d5a05ec8b8825d0a9a175c5ce820f1b09014607480691c3e004c0c5803f003a0ddc1ba80a7045e18fc66f86ad049202141488aa900a220fc472844b11e1029e07480691c3e15ec08580130316153c01f801d0dd60dcc0bd81e11cea05cc5e780a70fe219ac33c869f0d4e39e40288e6b11e223d446e905905960a8c4078867104e057c36886cf098e38da053c0e90026062c0bd8173057e18f405380e9007e00743958051088e23c2085c03f003a0ddc1b986bc80f32d94114406981d200fc00e837706e6054c3768aa500f201a45fa82b90e0615144e086d305bd03de23a8ecc80d3015407488ed139a01a403c815d0de103a603080e9007e00741ff8375044a1ce48f281d681d301841b98395029e074c01f837301d2034c026810b01ee34641e681470f6a1f141fa807319c5051e0a780e9009a0dcc01f81d301a6042c07b8d1900aa35d40328ca281ef034c030803b007e0dcc02587430e8a1ec43e188e901ee3aec0a390d500ca35fa0a3c03f003a0dcc26f84c909a6393c75a8eb302be420207bc055079a03da085c0610076015401f83731d72348c1e6804b0e861d143d887c301ef0df45cb83f481d3053c02a803f06e6375c1e68221007e2ebc5d684bf09a6042c6ed4085845e00fc00e81ab0e7101e601f80691db1015602a808500f200fc00e83b9074e0dd45d68ddf175e415428d85b3009a148c7c44055807e01546f0407980aa00fc03c8de1010b05940ac82231cfd01e602a803f00f2378401f83a7077200745d68baf20aa16cc2918dad0032312c0358f8880f301841b9827100aa00fc76c8bf3003a2fd482a83b9074e01e407b85b280f30dcc1c9806080ab01e42ca8055007e00743758377010a275c4778941124209fc0748e7f20b220443c181470d6614bc320898b09ee089446f41478a66165403c808513ae0154477894101d239fc490803f003a1bac82c88170ee205c414940e980c215d411f408580f201841b980850aea00f41cc408580f216540a3805500c2021410f821911e2043407485d91552055415a408580f216540a386b302e218ec73f8533007e007437583b9075e17540428941044a07ac0f68197030222e445e88b71146171416082d71d2e3cc46924197877214cc1d785d5007e256c49189090b8a060c7568bfd0fe20b0433c893c8303065c01f801d0dd6447c3b587730fd6206458a8b2d11ee17ec2e28536810b004c0038533034e01e42ca81470d6605c402a803f003a1bac47888b5021a235c1148289032e03a42e284ef06ba0db447a81830ed609d40428330828f39fc02a8061007e0074375814707e20ffc39c821f044a23c445a88d70512065c3ff414780aa192c299803f003a0ee40098007075e2dbc0a3872f0e7219441b3821f044a17540d388f111e622d446b8f4f17860a240cb85c5104202144078bfb11ba0ca43c6414780c20dcc8d4806102aa39fc03c85950a6600fc00e86eb028e250410c82250e62200414f8ba105f206b446888d30aaa22f40c088b6835b14cc01f801d0dd606b44ef89250c4a156a0d6c2550c5d051e02a88f111e617a445a40f780c20ffc0a3851880f303dc2998703007e007403c8e9e81ef059401f80f7035a2fcc02a853313ae23bc03c82250bb22a6c22341ad80aa14cc53f88ee835718fc7ba85d881ef16540d585e10b8617140b28533002606b410c82250446240c48680f70af622dc33982df069a23da0d6c16500aa14cc47a88d70ca219cc10e82df0af60ae20a9c06107720edc1d3800d02a506ae2998b6f00c21f54030818307fe02cc0eb41a98c32075a0c1c03f07720ebc3a34175843a175207bc061007e00745f683ff22d101e603083ff0fa901560e9805500f2060c379818680a300fc0ba80511ca639c2028c1d3074e00fc2cf80511cda03dc0788e171add061e01f8de0830701540b281d300f214cc0ae857b037e))) (q (q (ReplayFast.packedGroup 6 0x6be03e809e835b415c6df419d80d606740cb8c4a83571a447e441a980c630b20d3c64b0c9a0df2051c6d705a60eec7fb80a3097106863e0874d20ae342a0cec01b238d065e00c8dac832b43743e0874d166506362c581951952063448d87c11a7e068405784e11a8d06568f18533047213842688d471e1e34fa0c9c3eb02a6061a0c6c91b227e0fac69f418787d62d1c79e81408307039406c8c5e83031b2438a40798f820fac3a687b120c2435c083842700b20eec03c8f7a82f707cc352909c82f31b5c27e9100800f001c2d44099800e02620b9c007033905960038ef4813b001c04e4163800e3d720aec0071fb10236003808c82b7001c7044159800e40d20aac0070b2d00ae003802a82a7001c33a414f800e42620a3c0071e7105160038f1c8283001c1e04015800e005207bc587039e1dd407b412d8dae13d2095cbcb1cc1045603f910c82231d34842410d840a16242fe410b8ef63ffa07cc41506f1017e6d3805f003e32ca07bc5eb1e59029e2f580a680bf01ac02f40e981ba161c0ee83cd1036427c3e187c10406278482d87b10b4616947a18d7521ae142c289865b0d0e3f2a06ed0570f9623a2061c3d307ee427c3e082010e9a1ec48308d75020e14cc06580cd0ba602047b140b38eb21f02057c58b05a5029e14c8fd280bf017c62140a3820e109c02b8fab06fd02263299174810b07c47364079a08212f203ac74d0f62433c87489a280df04ac0144069879607d46bc81bf220e388a030c45d20fd017e00d8da680ab0afc15d8a3480a3066c2b48f7e807f0814864403d9dc21304771401d8e1e1882009c5651efd004654a8f7f236900362f584ba800f0044003861d00c201440068595042e0dd421080070026271c316898e8027001c314803c801b00fc00e805100261c840068011000e187403083b9074e0ddc02a8ed50b6616e42b887b680ab001c30e806e8027003400880070c3a01443278061007e00741d3837506e6004c1ff8beb07261fc42b885111daa139420d8ecd082e263c01ec627130d004e0068011000e18740288061007e00741dc83a70e6a0e2414b8ed50506199a006c011002600f41dc83a70b660dcc01f8eb90932001c1ba8431085200344cf403d80c2001c30e80510772037410b83c500a200fc00e872900d1004e003861d00a2193c01f8beb0fe21264030801d074e0dcc009842907263ae42b885108027001c028806106ea0dcc00884310726267c2b8800d8c4e265a003c05100c200fc00e83b9074e0dd41d78373002200341ff8721072615c42b585b30ba2004c24c8431000e3ae476f8429133626642e189a0800f004c01f801d00a200341dc8721075e01841b983ff072615ac2e884bf000e10a475d8eb10bc2276c250895c802700fc00e8051001a0ee439083af00c20dcc1ff83930ad6174432e85710e5a05540088375007a02bc009830b083613942788ed71d8239542f08957028a221a009c01300a20034030837307fe0e4c2b8801102aa00f4057843f02c500f60098427007e0074028800d07721c841d7806106e60ffc1c9856b0ba20e9c00885710b6612fc1db8eb91daa3b7c76283d7097a022435f83f500ba1f045018d84802700fc00e8051001a0ee439083af00c20dcc1ff83930ad617441d380110ae216cc25f80071d723b7c76283d707ea1f043d8837e800f00fc00e8051001a0ee439083af00c20dcc1ff83930ad617442b8801106ea001c3818013095210c47e684eb0432022402f8ebb1cb6361c7638ecf0fe622c2009c05100c20dcc00683ff072615c400880b2801b00f4008805100c200fc00e83b9074e00342b8865d0b6601d403780790026028c76a80b3002201541ba843b1012260404240a3874e0ee40288061001a00442b885b3007e0edc1b980a308523ae402a8443098213340578eb30222393a051c03f003a0144006865d0c9e01842b8807500de01e43f8866b0ad6153c00886eb1336267c4c98997133213042cc84ff0d26145c3ce882280f300f401f8373045e2f9c8018bef179e10a4053406f80ea0144327803f003a1bf4037407580a2193c01f801d06ea0dcc21881150f2d003601e805100c200fc00e83b9076e0e9c1bb8375001a0dcc1c983e100ea01e42188797086a1b5c391825f0a8a05043338e570c6a065203cc05100f20dd4178870a807b01440308373007a15dc1cc4013802201443278061007e00741dc83a700260dcc2b8865d0b6606343f886fd014639f473a8e7b085202ce4cd899f0b32265a051c03f003a0144327865d0fe21bf4030857106ea029c21080a2814f245c4cb81791189028e1d383b9002216cc01f8373010a231c0514085934a10ec4c3401180a2018401f801d07720ebc38d87290c6601a42de80850ad61744008822f17fa400c0448bcf043205ea008c05100c202142b5854f007e0074393871b0f2e0e2413287290c9e1bac1db837706ea00441b983070d5a02cc335869f0e1600ec1ca83f1014e02245db849f01a23b247138dcd01be04b4755815b0185029e01f801d00a20ee438d83af00c202142b585d10e4e1e5c1c483731d9e3aec5a08ed6810b00fc00e80510e4e1c6c3cb86330c9e01e4333870b04b202ca03cc06107720edc1d3800d00760f82034c0510c6609943278061007e007410b869d032616bc16f86a680ab26ac4d985991349) (ReplayFast.packedGroup 6 0x4341f583cd00ea099c3d890d7084e161c24b84bf1aea14cc3a68fed0402418408382470d92017c11c808b065e06643e487bf0f8627840c985bf009241a408b87650fde332c2f6868b0e2a42c42d040af9a122e0c687820709a617b434580af0ef9064e5bb826681df01244b58d3e815f1c5438b828504ad01d6057801b00e902be0c9805e80eb012413380750432331c01a8b6f021a0dec02f821500920fc42c581ef078e226c6bc9013156e349c69083970a4e147c35185ef12e6061c68f80ef0f822b4203ac2670092331c086821500920f342c581ef1a3a01d468f80af07d6135c89f90bc80eb01245c7858b042a0f3411e84c308aa24d43e0874d00ea44fc8309011074a0ec45b49007020e33548128673046a034c065421980be01240398c1c835f043402f80490f821d343d8906121ae041c2138feb198504360248cc9021a46fc10b804903ce08c2086c1cb043208541308523035e09c401a81ef037e46f4132801b042a148c02483f106f6340c69385e723220432138c2150a4601241e681ef138a46f46088c191856415c2f3911a835f0854130852300be064c0f790070ef6099c00d8049079a347468190570b121d3c3a8874d035e41a43da87c11a3e33541bf90d5023a44b2133c05f0432064c132c0490036328a0c9c0730325098610c805f009201cc130909300363482130c0491822179461242558b123062127cd4d02aa351a057cd1f015e349a124d13f07d6330a123c3eb097a0eec2ed423989d608e211fc7a900c2041c2138b9b20c105e63d890d7084e1d34830810707d605e211ec3cd0e9e1ecc3e18e0e8477162c44d8f291ba908e61f587a681df01243a6807520c240444ee810701de335211bc049198508565e382148463012464e422380e6017a10cc06700bd085e0248cc6839b012466541cb809233220d8c5ed07e506a60248cc4833b162c3b4419398260126024819d03da3f9c0e540dd96e6139c08e90b7176a2e8a024c049044601ac0248193190d01260358049079a0dec0e6806d00be06c426c83f501ba1f043a687b1042e439400d83cb0352468c78b8c5302b243ea10bc231079a13641fa87c10f621d348d18f1721f6378410c8ddc839b067402483cd06f601b40d888a70bd603743e187ab042e0734118c0631abd085e45387c30f5617ac1e68231039b14341bc8217039908c645387c10f623c5c87d83cd1b76029c6e281f7074a0eac89f42259042033210cc3cb02b1072e10c81cb0036366a10cc06b1882072e10c81cb00c6006c6af42198352072e0e5806d00bd075e26d8c3481bb0374112806d00be366c22b83cd20e6075c3e140dd844a01241e6837b046201b4031805f00d241cc3e0874d2126355c06e891b043108c6112806d00c6017c83b8d5e83af075c6f0422d816624d2112c2250447006c111422580da017c00d8225035301ac0d44225a0ee01ac620422380d63142110c0bb0e9d08662c5913f07d6389a10bc9e10b0e170482d40f98a1a03e20e7c3a9074a1b8409084bc835f0f5449a419587d60652088c01b1a4903766b485a71b3d01e61f691c480d306c402f8111042a01a406e8cc5039e25ac0e787c10e9a41840838fed0402468c3d880bd038a14e401b90d71aea109c29985d30ca201e410c8525044207ac8c0918b06b20d7c33282170afe3d5c87981af04e908864108105216e330a10cc1c50af6463c41081051e3e436c06442178ca2000c01186e10682456466c41e1868e41920e7c065193906c610a806901ba06b660981a1803632ea088c21500d2330406ec06b035a017c06e8111039a06840f684d9036203940ee896b0d2206fc3e187c10f360e843a685091fda2ecc100823705d208a20d8c96b039e06fc0f683cd0f861f0482d874d08a63fb48308201020e08a40d88dc501e2033406582eb1b5106c60d8801b0431073e70d81bf03da41dc26c87c90f821efc3a68fed040208a41a481cf2316078471685ed0d161c5c364807483c3006c62041cf98be006c71041cd9b76006c62341b187560e947a98e1a822301ac0318110835b01ac62881938036376a06ec1ad1c0606b406e806b0b160f2c02f8043006e315448d801b20262adc76985270a3e064a0d6d10700d6439a0cac4670b26050206ec0631aca441c6b3406980be46fc0348195193a037466484d922161f043a681e081bb351406e8d088343085c6ef419580be06540d084d9035a442c3e0874d20ae36ec26c910b0f821d3482b801b039906b603590fa834306546fe80dd1b79065603581119abe006c6164069842a46fc034805f032a04446a08d4f1956068470d41959aa6350c65681b11c35044610a91bf00d20f3402f8ae1032a327483381c503de2f143ae9165036a05bc2a6857b203e1ca4839822902221f020cac05f1a8a065465440698442088c0e7805f00d2381470d87c10e9a06b46b342238442088c0358c928447017c0348f051b2243743e0874d20ae3a72034c3f100d601a2110c3f1006a006c6f080691bbd08660fb8c48842f006c62a4215833a080e7f78cba83e709cc136812f1f8d079e06e8cb683c3415c65b40bb8eb602ea0ebd05b1b75073e0358c54839b01ac62341cb8b921f2c2d3407987e2362c4b5807919b1071e1f584690e9a1ec48808fed1aea13f410085331e4905e60bc84bc83631f043a690571a19)) (q (ReplayFast.packedGroup 6 0x35620e5c3e70b1614f42ee414198c2320463e81d51eaa301209ec3cb0b16010c1f58141032a07d45a3813c8193018c0c3405f81ca310a026c043079640bc235846d07d20f9c2c58eef0a7a3e44108877b1a72428415b804d00be010c1e5902f009a162c2d786a90191048609086e1096d04f609e81ca83cf13d48eb41cd87ce14f4850838d0cf612b20e5c5b71f263e0a0e3ca2100d2285450b8a230e1e2b02064c3e7168e11b43608ea3102a150428387e10baa003c02e80c8835f063400c8021189506b626c8c7282b70f9c107815b106641941a3909a83533a8c81741a78c3610ac0ccc39d140100961f38b1f078e083c012815b00ce20cc8328347013704cc04d8fbe82b70f9c107815b106612bc832419389623efa0c6c06b030f3e2400f8fee830329dc13a417987ce162c5a3824d023e10bc2a085cf1afa12f400483a91f061adc073416f9efe174a0a1c36503de46ac358818516d207e42c5808b0d622b1418e83150da6393209ec58b07d609ec0a041359cd23e6a092c3eb041a049204cc09904e9049628189608047008c03f8014822f0da427941118d622d72086c1f91cdd03be2da877b20dd038607080d081bb0fac23480dd20c903a63868a4a81cf06540c340dd820a0892061c0c301b90386410906481bb03740248dd90036313a06ec04900d632fa061c04907f102d65668acf0e222b2a057ce450c2211bc304852c8147141481440758e3a426a034ca21143a1574511405f82b21b94092869b0006032202cc2691efe2582024c069002e039c625837b00b2017c057807500d2007c0248b771bba03a406988ad014603746ed4059815e01d40348059003e37143ee814280eb088c034801f1b7601240348059003e01d409d8f991c86118c057821503d603840de8a7303be161c6f180b50402462c6f285ed018502d67f98fec80eb088c03a80b5042a07ac03281bd00b201a41e68d5b03be012c3a487450e761f0c81981b11ad5038603980e9015e01a402c801f042a06f4024805f1c863e640708ddf1b8a17ac45390191b761f0c08381df0b0e27847ed919281d3088c0578075016b01a402c81df23b901d6034801f1b75016603490ed06f6085402c85bf00ea01940738d5f0bca377a03ac1ef00ca06f4291875d178a062c0da91531f4205bc114854d042615ec12d8f1f2356199202cc06921da016405a807481cf007c03440b5816a08542c581ef141201a4039805f01c2007c6e240b580d201cc00f8cee80b3016403ad0fd00d10166034821500b227140f7889b0b16282403a801f00e6017c6ef8069003e0fc41bd891b1bca37742f780ee80eb01940348049079a2d8400f8d771b1235ec2f7807480b302bc0398069003e376c02f858b00d2007c458891b0f8201646ee40af80ca01a400f8d5e8147039c6e2407583b61d2a034c04907e201d409d80b500a601ec05a80490146079c0348215009202bc4e28cc6815f028c84981a88147072c0518075009203a405a40a3814602d4034823f042e02bc2f681cc815f085405183eb016a01a411f821708ba1264057807500920f341fb909f026a1f0c3e08201097e27843a687b120c2169c86b8d75020e109c29982470d9206a40df913f0b061eec0868d2719aa030c3dc8fe91a21030e10a81bf0a720f341fb87c10e9a4184083919301ea1494061410d879a0fdc3e087b1034e1f243df87c30f5602bc2df806908e201d410a8049039a04341a4834b23a9043620287170e321a24342845b04a610f41bc40af816a01d402480af01d3246c66140af816a028c0348049047e02bc10b8aaf0c9a0434147804919762dec0748cb6821b012403a80a3016a01a411f80af08ba0fac10b8135112a14cc80c8107213e08045578427048e1b2425f81090a9e0fc41bd8393114e1f243df806900ea0854024810d037a06b2086c1070a9e332c658865901ea464c38c8f45027a293a05ac23100ca01240d640a380d2085402483c701462b8480940a38146162c034847100ea0854024810d0bde07bc44d891b049e0ed405a410d8a9e028c034807500920fc41bd83fb198603be0aa839312e5028e03483c700ea04ec01b82150092404c55b85270a3e1a8c8458c9c80d3028c1bd8075027601a402490931991028e051837b00ea04ec034804907e203bc48d810d1a8634fc45390190f8204240e38cd6821b01d405180491236330c03a813b01460f3483987c10f6235d429990d7084e1d347f6820120ee012407783f107d63c940bc84fd08d2125c66d858719a103be077807500920632077c075079a41cc3e080a31236162c02482488147012464e804919820dec03a813b00d201240869093022201d41bd813b00d20f3483987c10f620dfc21383810f921efc3e180490a66478c10783ef09b2331c07785eb1e4a028a086c049237503be6618cc708aa4722057c5eb0bde3552051c9e10fa6331c65b8ccb20b6161c8c2868b08a632c42d081270aa6060425e408b83f243da03ac049021a01d4133808b0146206c2f680af047e332a057c193046d028e0458267032606ba045c267032601d40868049079a022c40d83f501de17b425f80a312d6351a051c3eb0145022e133819300ea04342df805f00921f243e087bf0e9a1ec47f6906121ae35d41008199020e0cbc04584270c9a14cc6618239048e1b240578cc10f82) (ReplayFast.packedGroup 6 0x28d4339909b1b9a1aa430d807f085a103c208847d1b95031e53e8b5916aa1be457f4069818e01a2080c1c7018e084453a8a7d1491031e06385632295031e536855f14cd023e003809b16de01340f7858d07ce162c3c58101017e35840478527018e042c01381bd083a046481481891f6a3c7c8bf89b1207a08a407080e700560ea404190a301dd04661f3858b168e003c00580e7075216b485590c28217026c03d40c7809a023c00383e7013602fc0f780c71e3e45fc26e818c81c320d4444888510be218c4368563027e29a2063cd6102021e2c26e841d09ea29645168a7b1b8a10546e5408f8136001c02680c701c2023c0269013075a07bc3bd85b50b163f740c88fa10c7e2564114807b207a03bc36b816281df0f9c2e883830979038602681ef0b6a0f9c05f8b6f1f6a04bc743826f0322048c0de839c818f01340f785b5011e04043c581911e3e18fc4ac84dd030d02fe02681ef0282023e0de807a805f0e741c3400787ce162c5a38b6f009a07bc2c6800702b211a4017880d023a023c29385ad017e063c11a8f1f13621b740fa85d10d0212f46ea80c507062cbc0fe40bf823a11a41f38b470196456441081611a2d023e2c58b4703de16d408d81cd01de046480e402f800e11a40ac83e70b162d1c5b7804d020a038429385ad15da1b74340802f031e031c78f89b11a2e1cc427e402f809a0f9c5b7810501c2011c04d802f0056009c03d402f809a001c01783e70b162d1c082846916de038457686dd0196175c04d81ef020e087c0828479011e0b9c05f8cc11fea327205fc01f03b635dc05f8e4081c307bc0858137031d02fe1e980be811f023c00f8ea71af6232472340dd835e2af42438adb05922b9a047cd151fea3282017c20d02520372003c04707ce162c5a38b6f009a07bc2c6808f00e6038478f81cd005e003c03e91b1031640a4293836b1d46001c0e581610e7207541038b570bde085662a801715c1081e724820684273574104c0d521a9072e02683e7011e01cc07081cd16de162c5a3802f00fa46c40f7800f20520dac1148201008e16340c585271d46001c11a917f1e3e026c109873902d6041c06381cb0d02173c10483bf0fee17bc6e78ae0841308441048a1e842701340f78b6f011e03841f381cd005e003c2c58b4700fa46c40c580470b1a149c751800720520dac78f8157019a208439884f284233b746a84209a2e6081e77f8d2683fb295451582dd148907d65848b11160e11ec3808b0e839b07bc12d81411d0e06142da402f9e3e011c1f3858b168e1634077852722fe00ac751802f03ea05340b08f710c2607320fac3e7005e162c5a38aed0196184c0ab81cd9fe238ba077c1ef0216053407740e1811e0f9c2c58b4716de01342c6818f0236149c75180e1009a0f9c5b7808f0236063c023858b168e07340f3c1bb207605120e6c58b009a16345b783e7168e023c08d85271d46063c0e6809b03de079c02683e716de023c08d80470b1a162c5a385271d46001c0c781cd00e607bc0a6816102be03448ab81fd03ab07d40ea8d3f003e3b220fec39d15ba2b0c1718b2883cf37341e7814d02c2057c6ae80d122ae08a46ea8201099e03541fa411b831e162c5a381ef0b6a1dec0c8811901c3083408d80e0823346c43f08118831f162c5a381ef001e01f40408189031e44340dd91b123321b7a0e6c08f009a011c04d83e70b162d1c5b781ef0b1a042c2938ea3000e2bb488880cf019620841598107167a175c703820106d6055c8ab81cb05c20b9c0e681e703eb133c2618ed1003e351a0f3c1d51a7e076c74d41d589ae38020e6ca6105c628da0e5cdcd1baa0f3c2678d5d20fa4322047c3e70b162d1c5b7804d0b1a04140478f1f026e149c8bf8ea304962bb412f8613083a13d4717413783de16d40858e8703764072085c10b0b69023e082809b07ce162c5a38b6f009a07bc2c6807b037a443c0c481410322003c2938ea3019641b471f8137083a023a0a0c20d028106be1a48b0b1579064e2688c70831b041423c8187883a13d452c8a5f089627a2047c08f03cd0506832833b0451048e1f3858b168e044c10681e0822738fc064d03b1401026e1f3806500ce083c4199065068e032404d83e7041e419441980650325032602683e7041e41944108833068e08240f780670b162d1c5b78127024606ec114836d05ca13e484d811308f204140648a4102573c0c0954113841e20cc1f39065068e049c84d80671baa032623c8105077d02be5b780ae809b063402680c9189d03ae5448a8f05aa2a2a064c04d003236c2026c0c3019236bc0268fd1031a030c0c3804d0192010c0aa83cb00da018c71481f5213a04c400c8c8b18c230dc08981408193061c1d1804d015f010c1e5902f07ce05542c581f5213a2d1c44d8eaf0a821772026c0c3035e36bc06481af030e013402183cb205e114c0fe806d213a1a0c8ef80d303aa36ca026c1af018636bc1d18187027a01340c681af188901360c38043079640bc22983e7035e0e8c2c580af1dde072c1008b47009a07d443f909d0a36034c341846b00da03ac6b884dd1c32399c74040eb81d611fc3e887790e9a1f1c8678d72809b010c1e5902f005a01340e640eb8986136471d40af830e06bc02183cb205e114c03181f510fe3cec84e80d3015e1a0c07581d5003639e20eacda3156a)))) (q (q (q (ReplayFast.packedGroup 6 0x14141f3858b02f639cc47f409780560c7200ec04d000e07e400a850509e6013400a8ab70d06001c0fc850502b60074021903100da40bc0698453012e04ac6fa8dff08fe1de43e390d5126a358a04bc04d16de0f9c2c58b47002a404c003817b221a0074021902f156e01b429381f90a0a1984034840908160f9c063909b04d60504058880280d301a40748dee80d313845e584cf1cbd0076026858d07ce162c5a38b6f002a404c293816b000e07e4282801d012e06bc2c583e7009a07e42829013156e034c05b858d168e2dbc293816b00d2031a05bc1f9213627747d48140812f013400a800703f21414103801d016e025c08a410b87ce162c5a38b6f009a04040f3809a816f01345b783e70b162d1c00a9013000e05ec886801d12aa40bc2c6852702d602dc07e40e9898a37b205bc409081625f200ec04d002a404c293800703f214143304015809a001c0fc83e70b16005435285ad0d6200741818e730b02064200ec007002a1ac42798007002a1ac4265801c812f025c53687111491025e38980e8803b001c00a86b10796081c1f3804d000e07e400a86b1012e426c1e583450d6e162c2c6810b12c227742d68113075205c42ca801d061e033408a8b8513fe046457f8aef150e2b1c56980b703d104662f791b6822b297c52e870f148d00768c082bf215e007401740b58e1e157457d401d9e2a02d45938b2515e600745904113900e3ecc0c840978b1600541f385d7167a2d1c00385ad0d4a1adc026858d1e1608345b7903b023209d2034c4d5035e135c399401587520eb4026800703f20f9c2c58b470b6a01a4117824102fe044c1758e2b2076005408a83e7168e38ac81d83671ce6184c0178097086504562c58b47167a1a0408a8274838f1b4c36c910d2076005403f840d0301044e026800703f216d4034817f030a090411783e70b162d1c1d68113230106be2dd8da0826b2bcc5948add174e1bea034c04d000e07e42da83e70b162d1c1e583ad16de01a409a810103ce46c40c7807f01fa443418d831d0cfa160209ac04d00d206ec00381f90b6a05f45b783e70b162d1c1d680ed0bae044e1ce811281db0d9418a83410cfa03b2089c3e7041a466481d809d070d03b61b2813480d30e74026800703f236a41f3814116de16d4293858b168e0f2c2c680ed013613d41af83670226132c07f80690eae293207fc0fd05de4562076c04d03f216d41b28f9b062a03b40b082bd0cfa1cd42658f4502a6081a04dc09b2301001e003806d01fd04a60948af481ff01340d78527000e40c41e5858d07ce162c5b78b4702d603fa0d7c0070796404c02641a9957e2acc1608ab8825704ac6fa418d883a21d20c5c4dd1b91061e1f38027026e0104500817d013a3fea096c739025a1cc2023c3e7004e04dc023823302d5027e216809e82d7011c0d4411385fa044a0b1c7350e721b647eb41599042457c6b0405d8b1613d47db86d700ba03ba0a9cb5702a62d6c3878b0282a71c243838701160104e623390aa826f1954795412985aa0b0c56b41238e721b4c807411b87ce042c37080ee82170d1c1a185d68207040c00f83791a6a34dc3d78ce68207346c75f8d811ca22de4760410187ce083405f81e11065001e00391b881ab08a404dc20f00f5023e01d838a80d33a8c0654007800e040c047804d07ce01a4106835b039a4194410809a80d3001c578804d00d2023c03980d5030a3c7c10a839d14310356003804d1ac2040457880690a4e023c03983e70b162d1c5b7809b06de0dac7d3903b026e054a04dc101000e2bc402680690a4e023c039809b03de28d456480d50376048c331812881ab01341f3858b168e2dbc0f782290402357406a821307a612fc1fb85ef1baa3bac13d8ff70d3a10ac8864101800e2bc402680690a4e023c039809b03de04040c289b112b2092c1148139040205ac25f839d042628fc51582c314890406026808f000e026c0f783e715e20404106835b20ca208408d4101800e023c0348af1009a149c039809b07ce162c5a38b6f03de3584080815906d63e9c81d815302fa46c410d9065213644f4085415383de058c2d68f9302a605de005818882c7058c5198a31144a289a0b1cdd515920efc2f78a1f235a29b42e78a7082b32bc408dca351b9a35746e5822d1b310406003804d1ac2023c039809b07ce162c5a38b6f03de16341b78a351b9a056408081bb236240ec08d410183de04020acc08f06de01a4026807301360f9c2c58b4716de07bc89e8101037605f48d8903b0217027401741018452080410984c31b9501a600381030216001c02681ef0b6a3d5480983ad0ef6023c2c581590c7e2bc478f89b11d0e06ec034822902ee08440b1811d01de055c08041778dae13ac39b41598216001c02681ef0b6a3d54047807307ce162c5a38b6f215e06440dd8af1024626a4094835b026f46c4217802e825328d46ea839d0239048e10e819c8217001c02681ef0b6a3d54047807302760f9c0818af10246042c18f820d06b6419451a86d91696375409485ef159104a65178a6d14722994524827f02ed048e57881031e3e3a1c0dd8069198a007c00b8c88823b2944522870f14a5042e003804d03de16d47aa877b07ce162c5a38b6f0b1a064408591b082372dbc354869d0233186c216802e82172bc408183e70b162d1c10e822720ca) (ReplayFast.packedGroup 6 0x24ac47082c3128500ae0268007163e003c00a839d11363d141e3858d07ce162c55b8b6f02b21a8c757909b221a0004500842d236225cc4958977128622fc44e8563158100561f3858b168d003e7e88007809a0f9c0038015004e04dc0078087007200ac0de81f90b16064480e8fa105d61074750813920922ea2015c04d011613f40fc8fad07ce009c09b858d00761b8401580470c3610ac88e404783f2091435b8315067e0caa01dc04d011613f401d81c103f23eb40da83e7004e04dc2c682750b6a1adc352861b08ca031201dc04d03f204340268fad00d61dec0474039802a00ec0038039009a07e41f381408073005401c803b837a013201cc04d000e07e400a800f036a0f9c01381371f5a043413a8039012620a201cc04d002a003c00381f91f5a10740da83e7004e04dc08682750072022c04384f91006003c026800703f23eb41f3858d085a026201cc04d000e07e4007808b010500ae2c586a5055e04e2007c3e7002a009c09b804d000e07e42c68527001e1414023808700563d1427e81bd03f2162c8cd809708c2002c02181890eae00e4180818c8057013400a81bd005500d6034812a8057013400381f9001e141400a84cb0a4e00ac7d3808709f21634023803502e201ac0bd8ab71ce60c2420e8757143629746a48a6314be1bd4071402b809a00540de804d000e07e40078505010e00541f38f45028201342c68527008e00ac0fc919b07ce009c09b858b00821a9471a910d167a09d4216838700fe009c03281310076027a020cab7009900ae01381f907ce096c891824100160a7c015902f0d4a11bc2058828807307e4282858b2336025c230800b031210742dc8955061e06bc43a402b83f2062418a800b057a19fc817400f809a149c00a8027000e0eb41d485ad1df2003c01c802b09fa0104333805d86ce04b2020c00f002a00e40268007075a0ea42d680271df200ac27e86d703f2162c12f825b04820d8c096829d030e03bc02e80948057149c0fc858d0b1604447a280a902d200ac0c28161063900ae1f38027026e05840b38157063a0c6402080ef00563d8c08d84a700fe0602054c1c104820d84054829e8073162c1f38007002a003c0268073007202dc71580271df20ea409b821f0baa41942a186dd04ea4434062c42f00fe2c6205bc04d004e3be41e583a903f2023e1f38027026e01340de8229020246642179139049900e60268007002a003c03985ad0796149c0fc858d04820d7c18e8315083a240407e8d1721f23d8a007c0070072003c08b84f4801f01340038015011e00e41b384cb00ca021c2938667004e3be41e583a9075a0f9c09b858d083a02dc366815d015a003c04980ff01961d5c52d40b7809a0054047841d007206f429386670b160f9c0138041043e45ac2ea408f80720d7c0034039809a00540138ef90b5a0ea41d6852707ce04dc01c8667011e13cc39881c70da61b6420e800f02da443481f8274811f01340038015004e16b41e583ad03f2021c0478185028a0c5418e80c501f9023e043804d000e005401c85270cce009c77c83ad07ce04dc0fc8229233202dc049808f011902de01383e7026e009c77c85ad07960eb420e80b702fe027440140b783f236a418a831d120203f404f82b12219021e03980148073005403984f5000e013400a807300ca41b40e081f9045216b4120831d01a609dc12e825f004e3be41e585270a120f9c09b82bf02e216542df80390dd61cd40b185cf071a3d9406380b7010e13740818449142227c4315847505e9021e57f8a8715ca2a7c5068b51064a021c09f822b06a502de05b84dd0be6040c3fe88050f9e3e1c0a880c91e3609440a489ea819311244fa40c793fe377a05bc0b7018e15645508a79151a27b4315813f083d031e5058b4915c62d4c54282a70c1d02de548855915f900e6003804d002a07e42d68241062a448c0e082bf07ce162c2ca89dd0ba200e41c5803b1e8a0a7a01cc02702e20e0c81e8f47099604d401c866d165102662c58b470b6a1adc7dd409788ca295a04ace3d025d020e4038f4d032100be120817f0131005600a8007009a16341f3858b16de2d1c041817b20264434293842b01ce00040174083809a00545b7809501060f9c2c58b47000e07e42c68097011616d478586b70d4a186c21584fd039e0e740644097875a013400a8b6f012a020c00385ad012e02dc1b384fc816f0f9c5b7804d03f2026c0858185063a063c07e409796de01340fc83e7012e41948d6818501d9025e1b283e70b162d1c0fc820d02c2059c18e81790482466204ac3e70b162d1c02183cb205e065454190128107001c00a83e70b162d1c5b7804d0b1a020c0bd9013221a149c21580e700020662041c04d000e00545b7808302020f9c2c58b4703f2163404a85b51e161adc352903b034d02560268007002a2dbc04183e70b162d1c04a835f16de087c03d9195106502560268b6f010604041d483ad07ce162c5a3809b021605f48d88095013a12d2041c3a907ce162c5a381f90b1a020c2da8f0b0d6e1a9430d842b14ee12d40908f0c81070f9c2c58b4703f2163429385ad01062be44ca82b10469020e1b283a907ce2d1c041836507ce1b8436e82bd0c360c64215814d0969020e1d483ad07ce345c25985d1029a020c1c28096803b006c8e84015803a013400381f9002a)) (q (ReplayFast.packedGroup 6 0x30c000800f00b2019c10791e301aa066c28181bb00dd016600080c31bd60004026802503de0e5c061800b0082003c0048f690fd23e8c3038617084600cc1f5858b168e06cc09291b10ef6016403d8161023a44445c28de7162d01660dd83eb00f6047c25a8f5900b227ec389870d15ed016659280b5164d01060c88807152900ce0268033004a409a019c025009a00540008033009a06f41cb80250186003c0048f69001613cc2658b25164e15745904035879607ea019c025018600040078009009a162c0f790130452401c80e8fdd075a083484d8892804b030c000800f001201342c5851f0a4e16b401280e7010600cc7b48051037a0e5c4bb800b1c1625ca019c04d0186000400780090b5e147c2938025010608a4105839300d100ae00080c3045201cc105839700b900960618001001e002402685af004a06f4114820b072606f40358068804b030c000800f001201341cb802b00823da4028803523c60094244903100f500960618001001e00240268397005601047b4805123c606cc0be858b00fe09ac02c8033076a0514058802513ed00d627c803515e62c8c5928b270aae1c3c7784041805600041cb80c3001e00242d780d5045208341058f7f00821f8402a8011100e00a4640801b1d490156646801b1d6d01060618001001e002403185ad009a3f440fb84f9006a04c45498091150100ae02680010186003c00485af00560614020808709e61a8c244848300fe09b457680551b8d021e026802b000206ec061800f00123da41cb807f04d610dc83a407f8002014484d803c8083000401580510186003c0048f6900da002c1cb8fd109e6132c5938b230aae2c9201ec21d0ba500ae061800100da0e5c00780090b5e01fa014c1a901d604a42ac8ae905922b7a007c3a318010026000804d0b1600241f58087009a2adc026803d009a0eb4004800100821b8432880290dba4434007802b0b62147c1f5858b043e17540cf81a5031205941c9903c8053013455b804d007a022c000800907d600ac02086e10ca20f1c1e586690186019c10791e309fa3dfc12e8029024e03f46f58757077d022e026800100120fac015808b00821b7432883c707960ea41cd86690186002c03d836502be2bb45788a188117162c0f7821b036640842da402b80120fac000804d0b1600ac043c6d7158a00f2015c04d007a00041c9802a8107162c02183cb01cd01fe114820b00d33d1402ec0110015011e000806723c6014406a402b80120fac2c5802b000201440ba402b809a00ac01ec1ef0b6900ae02681ef1e8a42741e580010186002c114820b0021002602681ef0011008e134833b066e05ba007c1c102fa008c7fd4009809a00242c58b690002003c0de802b007a0db410f85d5033e40a201ec04d000200242da909d008200ac410800f00e606f41e5889b018608a42e7800701ba3c7c23c8105143e37a2015c04d0012003c03981bd0b6a000484e80410796226c061918b0b9e01743908ced07262a4c26e803c801f0134004858b16d22d1c2da8001213a0104369805907963e0c44d800f008e00ac06a836d00f6083c8f180291efe09bc099810515d900ae000802a808f42741e585b5009a00041b3809b005701448f1807a801f013400080090b6a427402080471042030c1e5800b06de0e5c01580072292003a023c0c30002162c0268009213a0f2c005836f072e2da42da804100b2050c0769181041645240084025881a0092020c58b074a2b1201dcb91003e2fa201cc16113ed00ae18a80dd000d0026000804d0186162c0f78ab716d216d41e583c70a3e149c56289dd007206f403984f9006a0024015821f0baa067c2a481a5031209bc1c98531207900ae0a98d328013201c7d38009005500e602681ef16d200042c585b5158a01643728613156e0f1c1cb84f31e8a3d24265843116262c9c21e8b1a80570c540034025813a10e2007c0dd15d6061454b822903460042005cd2d003e3ada004c8071f4e0372003cd13003e3a92000c04d0002001c53783e70a7a4284339858b12c22d1c291858d0012093436b81b70af6407c31990451fc6186a004c3e70b1614f44b090a1168e148c777858d213601d47d7871f226e048c0e181b7085a4312003c001178a0132000c00103ca001c00581550002013400786af1c261aec1f38b1f1eaa1a8c35a8009008a117401381370b1a186c21590490916121425a80251f6a1e9474389551baa07bc51a402580e60002007c007078e0102005c3e70002009c09b804d000e2c7c1e3858d0b1607bc0358fd100ca06f45e08073156e009405f8159113604c4757909b09f638cc0058425047640a40058189052203ec41c80e11b2e036c678400187ce001c0078155000204dc1e3804d0b1a404c55b8b6f0a4e1a8c0d34025878e0f9c2c581ef1fa2404c5a38e2b1136149c1b881bb0055003e0078007015e009403d400f801e01340038015878e404a007c04d002a07bc003889b001d00ae2c68259051a117c0bb91e6801f003c0268007078e0f9c2c5835b06d62adc5b7903b0d46426c1ce910d167a28042168274801f01340f7800f009a149c0038b1f0b1a0f9c015826b04da098c22f91e700020e7450084330c260aec026839d00860f1c44d852704b6198c0a08ab7030a00e42448a351b9208ec56485ef12e500e61ce89550476) (ReplayFast.packedGroup 6 0x20a026c06d009a0014034808f09b2007c60c8c2918220814104404d800a01a4029801f00bd00260368069012200246318c8318fe0a94638804d07e2018c61c83d3021201bc64b800100ba3252037c221007d0026048806900da013400283f100c601bc000809503fe02343488009185e024e1e98088801313640048092811b01b4034808c812b30c46368d9718d631d41e9905e80df01a4036809100c601bc04a8c2f18ba319c10284d904110256034806d0122018c026808d00de025483b8c3e812b115c1e88851012741dc619406f986231dc6368d9718d60f4c037409180d2001403f800500d201b4048808f07e2000404984d9003e306c60c8009184d024603f808f0122024e00f8c1481231364048801f185102461e883f50f8641a400f8254811f007c60b4007985e30f40038c3e811b31b462f907703ad022e0d6893519320fd2026c04d190631c406b8c62809b01340c18c6c811310546e14087a0e23102041c455184e44bc1fa4081803e306a03fc01f184101b6036807d803a001203dc3390e6901d6346913080df115c06f885080d3006c00240678092008467b4005800a312a02fd1bf182101768288bbb0e9d00168e68063000901660e9878e800b47340028ddb1abe01b40cb8da703da3f9c1e985c90f823a346cd405583c6290a028ccb71972444c665404f89ca3d3c16d400981b2115c004404d81ca037c6cb4047894e176a01dc74d007501161f8800118ad010602f8c488077043c01d8018807b27240b9403b873e4322017c02f196d00e61028cb6806b17845b640318f9600ba004c0090355001601a800500c636ec1e88d5f23d600be10290ce800b0014625401988aa0f72002c0190009002615280c0800b00146f183f1007500165b7803500c601b402480391bc600140048dd6801b408c85b80811b52407415891d2801336b46af80091b4e00346dd81bf03da11c405280ab083a43e46e28baf01ca1a440ee89ef13ce454c0278146801b36ec6ef83d3014e3712004c1ed1abe010c07881f70756000c0048da680070eac1f581bf0a7a14e47e18b470005002600485871b7500266ef83eb0b2a00345e485eb11921f0c100810713c227f43b49023216e379403e82ad0d1646c48be85a08007000c4b085d1071a002436e842b2332090c30d40059abe00bc1e98e411b2e161c002896a805f41dc6cd4005a0d21f0a001c469000600140188fdd2046033c0c4833f005d00ee0008de08073018c0368ddd1abe246c6d3400d801a22c46c24035a38632ea019c0491a5500ae0248d308053071480d402580923462011c049197900562618192802700046644011840a340a007c0cb019a0bdc6d4400b83b203da004c3e50499001e1e882cc8003013400380c30002441c8e74007818600040078009002a1ac402681ef000e01ac1cb80550022009417f800a80230134000800700d60e5c061800f0012005435786b1027a162c01a804302fa014410e91510112174c8d88b4b00ea00aa005c0c30002001c035804d001e002400a86af0d6204f4036858b006a01541cb81ef04520094106820b0e4e004c3f08a930052062a003c04d03de030c000800f0012005435486b1000e1c7c1b6800b200e419410d8a048017001c00a80c30002003c004871f00ba16b4026836d03de087c2e9819f0145001e00a858b009a07bc00390070186000400780090d62008c0ce86d70ba2067c8b28397001608740084023802a01340f78007200e030c000800f00121ac43578023037a45940cf90a116960162011c0150b1601340f78007200e2d1c0618001001e00243589013075a0e5c005801100461fa40cf821d0bae1b6403a91b10057023404e89f68047030c000800f0012005438d821d20c900460c88f1f1529001e02681ef000e01940234007809a030c000800f001207bc00a86b1004606f4114820d04161f84003800b07263dfc00880299e3e00a2011c04d01860004007800903de00543588397004605f40c2805122a21f840158033076a00ec00391b1146a023404e803900f500ce000802300a2162c0ba402b802a000401180510186003c004871b0079008e0618001009a002c1cb81ef001e002400a86b104520354106820b000e00ac3f08f7f229200a200ac0c30002003c004804d002a0bfc01983cb20620c240af806b2026089c1cb802306e2015412e8010804b004412e8024806700540618001001e0024026803307de01142c581ef00ce083c715814b0bae089c84d81910b16147c29385ad01cd00ce01983eb002a030c000800f001201342c581ef1c5601040de8073043e052c2ea819f0311010601980c30002003c004801505fe01341cb800b0082089c54a40418b16147c29385ad01ce25dc4b98f9f0aae22fc028896e806700540618001001e0024026858b03de00cc0de80730082401c0c88e2b0295010602681bd03de00540618001001e0024011909b029606240cf821f0ba500ce02681ef002a030c000800f0012162c1cb800b0066401c0208e2b043645b2019c0150186000400780090046426c019805d80a2086c2e940338002030c0078009002a0134005839703de0bfc03d801106ca0dac012c16d205100560268025204e00940268015004a030c000804d03de00cc0de91650322067c40380599546002a019c03307d6162c5a3804d03de))) (q (q (ReplayFast.packedGroup 5 0xd7c4e491808023000c0328cc5193a00e45e4400b806a0024005801d07ca3fbc001838f0ece14cc0328ce31946442c3e487f900221732005c00300ca3fbc67a8ca31a42002c681402b800601ac66480090056000c032802d007606f401383e5026e00dc01f838f039200a421780ad04b60a7414a89c90372142402c8228807f33142868cb90f1e077465b403b800601946718ca322161f0401d8d02805b00b401ac2fb1a4900b601580091fde000c01383e5026e00dc6718cf51a2200b488581e3071e07243e18767085e278429f9163216a1a0c0278d26805b338c67a8b8700aa3442015c00300d6000c032802b0092329401a8d04803b019c012401984d6453a005c205001500560358002801301cc001400780ca000a002c4d309be33a2001c0050012000c042807c800701a4628804d00820f4c034806d000600541fa87c1188e161c00c8c52800701041e984d307ea1f0c016804100da01a40108049000e002400e81f1006e010c6219077007e310407881f70006313201fc069188900b63d5804d00d203e462a400780d23164004807d000e35b402d4007809a01a4020805d008a01b403485bf188600b402685e122121f0c3e0874d00820f44239802100fa002400380f1009207c45b78069189a31545b88c45188e07dc0df803f0756041c1ec800c808301a40228c2c800f01b40228007009a01a4020805d806a31fa020c04d00d2021a003c0690b7e010461880071871005600a81ad1921016e03491c6809b01a462b804187e200040348c5900fa01045ba8008808301a4036807d0012010426f83d1008a0fd43738c51188202f4616404580c601f2020c0691885004e1f880128013002403e804100d200141e480f3211e471a020c06d00d201f4020804d189231040318c4301ae01141f88001187a30ec1e784591f7230ca026c04116de01a4036800900fa312402183c9029e160c1f8800100c6012402d8d9718c230bc6328c5d009a0f4c0ee8c69036217b403a405b80c6310c06b8c47185a0a941e9810901761d3c828404d88ba0fac0f984e500c21ea436b842f085604bc773807a808b17240598c52808301a4036807d1882010463681d7190a04242e487c10e9a00fc63d404180c6310c06b8c47054a30b4084806f18b100260348c51000a01a40368009009a018c62180411892011402e8c2c809b01a462c800900d201b40318c4307a241cc6168031188d00ee102805a805b022c6168c5300761f02004c069000a01fc004806d00d20014026802d0102023c1f8800101ca007c6088c2700bb0f4c3488088805b083c1f880010092023c26c801f183e00b403c8c23079e) (ReplayFast.packedGroup 4 0x6f480e91671c3e1d744e2806b0276014c1d183f100023e841148019139200f41a1833d015a03440148757012600ca006c00300d6331484b87c10e9a000c035802e8013002400f800c801f0fc40008de2800f003c00f800f0042001c001400f977a002a004c009000601ac659400780d632d2002c007003e00540028cc6800f3784002c005003e001c6af8005003e00140068dbb03be161c1e985c90f861f043a2877701721d340e88057224a012c6cd82a1020e376c0698f72801b00246d34005800601ac0018065001a001448d8c9c801b00246594005800a330a005c0151975001600a820319760024005800d001e0014001806500460f9440f81c9005232bc21380a108a1003e024800300ca32a469583e5103e0e3c6a287670bc214cc5959186801b32ec00180650016367466285eb0a1a0de43d687c5137a0ff41e98fbc8017000c035800300ca327400580030046207c66283d3001200440058cbb0006008c0138cb307d604dc0de803708ba17ac2868bc907ee08043e187c113c21eac3a6837920a2015c20881070f5201440f58cb101ea464c007800d1576124458e8501008d004600580091fde000c0328cf5004a328c40f83d319c634848818d02801700ac0428cc90056002c001800900460f940088029039210bc05681bd00ca)) (q (ReplayFast.packedGroup 2 0x2001c00300ee01c46094003800a01ac0014007803e00060008dd8800b00046274003997e0006002801f00060194000806b1939001600180651abe0006000801f000d00060028001001d001e001806b000a004c000c001003e00242e480311b750006004800b001a001400381ef0a461dec5e286830006) (ReplayFast.packedGroup 1 0x6005c00040038002000c03b801f1895000e0038001800a01c40008002800b068400140018036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27927 : (runProg 6 (evenMask 217) (s27927,get4 s27927 0) p27927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h24 h36 h38 h44 h72 h74 h85 h88 h98 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27927 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5021,Z1148,Z1148⟩,⟨(R Z2058 u120 120),Z6570,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z7286 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1399 27),(R Z5270 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z6830,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3155,Z7552,Z3155,Z3155⟩⟩,⟨⟨Z721,Z4398,Z721,Z721⟩,⟨Z1538,Z5735,Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R Z6960 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3275,Z7834,Z3275,Z3275⟩⟩,⟨⟨Z920,Z4592,Z920,Z920⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z6046,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨(R Z2699 u120 120),(R Z7129 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3563⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3875,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u88 Z1238 88),(R Z5084 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6725,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2948 57),(R Z7343 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2394,Z6890,Z2394,Z2394⟩,⟨Z3188,(R Z7630 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z760,(R Z4456 u120 120),Z760,Z760⟩,⟨(R u27 Z1554 27),(R Z5768 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,(R Z6997 u98 98),Z2578,Z2578⟩,Z3296⟩,⟨⟨(R u91 Z979 91),Z4648,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z6132 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u38 38),(R (R Z7187 u10 10) u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1344,Z5131,Z1344,Z1344⟩,⟨(R u44 Z2229 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2980 121),(R (R Z7413 u85 85) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z4276 u36 36),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,⟨(R u44 Z2436 44),(R (R Z6911 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3207,(R Z7743 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z784,Z4512,Z784,Z784⟩,⟨(R u91 Z1592 91),(R Z5787 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,Z7023,Z2632,Z2632⟩,Z3341⟩,⟨⟨Z1029,Z4682,Z1029,Z1029⟩,⟨(R u101 Z1904 101),(R (R Z6226 u10 10) u74 74),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2810,(R (R (R Z7225 u10 10) u74 74) u85 85),Z2810,Z2810⟩,Z3689⟩⟩,⟨⟨⟨(R u72 Z380 72),Z4124,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1382 91),Z5176,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),Z6770,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3099 u108 108),Z7478,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z685,(R Z4330 u36 36),Z685,Z685⟩,⟨Z1517,(R Z5616 u36 36),Z1517,Z1517⟩,⟨Z2455,Z6935,Z2455,Z2455⟩,⟨Z3257,Z7770,Z3257,Z3257⟩⟩,⟨⟨(R u72 Z818 72),Z4550,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1644,Z5854,Z1644,Z1644⟩,⟨Z2662,(R (R Z7047 u10 10) u74 74),Z2662,Z2662⟩,Z3456⟩,⟨⟨Z1112,Z4726,Z1112,Z1112⟩,⟨(R u101 Z1985 101),Z6510,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2862,(R (R (R Z7254 u10 10) u74 74) u98 98),Z2862,Z2862⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1180 88),Z5033,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u121 Z2096 121),Z6662,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z7293,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4178,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),(R Z5317 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,(R Z6844 u98 98),Z2371,Z2371⟩,⟨Z3169,(R (R Z7578 u85 85) u98 98),Z3169,Z3169⟩⟩,⟨⟨Z726,Z4412,Z726,Z726⟩,⟨Z1542,(R Z5748 u120 120),Z1542,Z1542⟩,⟨Z2541,(R Z6965 u85 85),Z2541,Z2541⟩,⟨Z3279,Z7849,Z3279,Z3279⟩⟩,⟨⟨(R Z930 u66 66),Z4604,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1814,Z6058,Z1814,Z1814⟩,⟨(R u37 Z2716 37),(R Z7136 u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5091,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u44 Z2175 44),Z6729,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),(R Z7358 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4232,Z608,Z608⟩,⟨Z1469,(R Z5408 u120 120),Z1469,Z1469⟩,⟨Z2415,Z6895,Z2415,Z2415⟩,⟨Z3195,(R Z7693 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z766,Z4472,Z766,Z766⟩,⟨(R u27 Z1564 27),(R Z5772 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2588 u98 98),Z7001,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3303⟩,⟨⟨Z989,(R Z4658 u120 120),Z989,Z989⟩,⟨(R u101 Z1891 101),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,(R (R Z7196 u10 10) u74 74),Z2784,Z2784⟩,Z3620⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,⟨Z1355,(R Z5144 u120 120),Z1355,Z1355⟩,⟨(R u44 Z2236 44),(R (R Z6753 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7438,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z665,Z4290,Z665,Z665⟩,⟨Z1505,(R Z5504 u120 120),Z1505,Z1505⟩,⟨(R u44 Z2440 44),(R (R Z6915 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3211,(R Z7754 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z796,Z4524,Z796,Z796⟩,⟨Z1606,Z5797,Z1606,Z1606⟩,⟨Z2644,Z7027,Z2644,Z2644⟩,Z3378⟩,⟨⟨(R u88 Z1034 88),Z4690,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1940 101),Z6270,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2821,(R (R Z7240 u10 10) u74 74),Z2821,Z2821⟩,Z3694⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z4140,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1387 91),(R Z5183 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z6778,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),(R Z7490 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z694 u10 10),Z4346,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1526,(R Z5667 u36 36),Z1526,Z1526⟩,⟨Z2469,Z6940,Z2469,Z2469⟩,⟨Z3263,Z7784,Z3263,Z3263⟩⟩,⟨⟨(R u72 Z823 72),(R Z4564 u36 36),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1648,(R Z5870 u120 120),Z1648,Z1648⟩,⟨Z2677,(R (R Z7051 u10 10) u74 74),Z2677,Z2677⟩,Z3472⟩,⟨⟨(R Z1117 u24 24),Z4914,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u101 Z1997 101),(R Z6536 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2870,(R (R Z7261 u10 10) u74 74),Z2870,Z2870⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,(R Z5052 u120 120),Z1194,Z1194⟩,⟨Z2117,Z6713,Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z7303,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4192,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),Z5366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,Z6869,Z2378,Z2378⟩,⟨Z3178,(R (R Z7591 u85 85) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z737,Z4428,Z737,Z737⟩,⟨Z1546,Z5752,Z1546,Z1546⟩,⟨Z2557,(R Z6982 u98 98),Z2557,Z2557⟩,Z3283⟩,⟨⟨(R Z935 u66 66),Z4620,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1863,Z6068,Z1863,Z1863⟩,⟨(R u101 Z2738 101),Z7160,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5100,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z6733,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2956 57),Z7385,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4250,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1483,Z5432,Z1483,Z1483⟩,⟨Z2427,(R (R Z6901 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3199,(R Z7733 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z772,Z4484,Z772,Z772⟩,⟨(R u27 Z1571 27),(R Z5776 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2593 u98 98),Z7007,(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z1015 u24 24),Z4666,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1895 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2798,(R (R Z7207 u10 10) u74 74),Z2798,Z2798⟩,Z3642⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4098,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1363 27),(R (R Z5153 u36 36) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6758 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7445 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z670,Z4304,Z670,Z670⟩,⟨Z1509,(R Z5550 u36 36),Z1509,Z1509⟩,⟨Z2444,(R Z6919 u85 85),Z2444,Z2444⟩,⟨Z3234,(R Z7758 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u72 Z808 72),Z4532,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1629,(R Z5843 u120 120),Z1629,Z1629⟩,⟨Z2648,Z7033,Z2648,Z2648⟩,Z3385⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4704,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u37 Z1961 37),(R Z6364 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2853 u120 120),(R (R Z7245 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4150 u36 36),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1391 91),(R Z5189 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z6787,Z2329,Z2329⟩,⟨(R u57 Z3118 57),(R Z7512 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z705,Z4360,Z705,Z705⟩,⟨Z1530,(R Z5703 u120 120),Z1530,Z1530⟩,⟨Z2477,Z6945,Z2477,Z2477⟩,⟨Z3267,Z7793,Z3267,Z3267⟩⟩,⟨⟨Z883,(R Z4572 u36 36),Z883,Z883⟩,⟨Z1655,(R (R Z5964 u10 10) u74 74),Z1655,Z1655⟩,⟨Z2687,Z7089,Z2687,Z2687⟩,Z3512⟩,⟨⟨(R u88 Z1135 88),(R Z4987 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2011,(R Z6552 u98 98),Z2011,Z2011⟩,⟨(R Z2881 u24 24),(R (R Z7269 u10 10) u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3864,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5078 u36 36),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u44 Z2131 44),(R Z6718 u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2944 121),Z7314,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4206,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,Z6876,Z2382,Z2382⟩,⟨Z3182,(R Z7609 u85 85),Z3182,Z3182⟩⟩,⟨⟨Z751,Z4444,Z751,Z751⟩,⟨Z1550,(R Z5760 u36 36),Z1550,Z1550⟩,⟨Z2563,(R Z6992 u98 98),Z2563,Z2563⟩,Z3289⟩,⟨⟨(R u27 Z954 27),Z4632,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6080,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2764,(R (R Z7177 u10 10) u74 74),Z2764,Z2764⟩,Z3595⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4054,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1328 u10 10),(R Z5123 u120 120),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2222,Z6742,Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z7405,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z628,Z4264,Z628,Z628⟩,⟨Z1496,(R Z5444 u36 36),Z1496,Z1496⟩,⟨Z2432,(R (R Z6906 u10 10) u74 74),Z2432,Z2432⟩,⟨Z3203,(R Z7738 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z776,Z4496,Z776,Z776⟩,⟨(R u91 Z1585 91),(R Z5782 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,Z7012,Z2621,Z2621⟩,(R Z3316 u120 120)⟩,⟨⟨(R u88 Z1022 88),Z4674,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1899 101),(R (R Z6218 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u120 120),(R (R Z7213 u10 10) u74 74),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4112,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1378 91),Z5158,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),(R (R Z6762 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u44 Z3069 44),(R Z7450 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z675,Z4318,Z675,Z675⟩,⟨Z1513,Z5596,Z1513,Z1513⟩,⟨Z2450,Z6927,Z2450,Z2450⟩,⟨Z3246,(R Z7763 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z813,Z4542,Z813,Z813⟩,⟨(R u88 Z1634 88),(R Z5849 u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2654,(R (R Z7039 u10 10) u74 74),Z2654,Z2654⟩,Z3441⟩,⟨⟨Z1102,(R Z4716 u120 120),Z1102,Z1102⟩,⟨(R u37 Z1971 37),(R (R Z6410 u85 85) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2857 u120 120),(R (R (R Z7249 u10 10) u74 74) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3747⟩⟩,⟨⟨⟨(R u88 (R u72 Z399 72) 88),Z4160,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u27 Z1395 27),Z5201,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,(R Z6796 u98 98),Z2345,Z2345⟩,⟨(R u121 Z3138 121),(R Z7525 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,Z4376,Z717,Z717⟩,⟨Z1534,(R Z5716 u36 36),Z1534,Z1534⟩,⟨Z2485,Z6951,Z2485,Z2485⟩,⟨Z3271,Z7807,Z3271,Z3271⟩⟩,⟨⟨Z898,(R Z4580 u36 36),Z898,Z898⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6030,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R Z2694 u120 120),(R Z7104 u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3524⟩,⟨⟨Z1139,(R Z5014 u36 36),Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6560 u98 98),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z7279 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5022,Z1160,Z1160⟩,⟨(R u57 Z2067 57),Z6618,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),(R (R Z7287 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4172,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1400 27),(R Z5276 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2358,Z6833,Z2358,Z2358⟩,⟨Z3158,Z7559,Z3158,Z3158⟩⟩,⟨⟨(R Z722 u74 74),Z4400,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1539,Z5736,Z1539,Z1539⟩,⟨(R u121 Z2525 121),(R (R Z6961 u85 85) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3276,Z7836,Z3276,Z3276⟩⟩,⟨⟨Z922,Z4596,Z922,Z922⟩,⟨Z1799,(R Z6049 u85 85),Z1799,Z1799⟩,⟨Z2700,(R Z7133 u98 98),Z2700,Z2700⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5085,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6726,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2949 57),Z7347,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4226,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1449,Z5403,Z1449,Z1449⟩,⟨Z2401,(R Z6891 u98 98),Z2401,Z2401⟩,⟨Z3192,(R Z7631 u85 85),Z3192,Z3192⟩⟩,⟨⟨Z761,Z4460,Z761,Z761⟩,⟨(R u27 Z1558 27),(R Z5769 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2580,(R Z6998 u98 98),Z2580,Z2580⟩,Z3297⟩,⟨⟨(R u91 Z980 91),Z4650,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6170 u10 10) u74 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7188 u10 10) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4078,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1348,Z5136,Z1348,Z1348⟩,⟨(R u44 Z2230 44),(R (R Z6749 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2981 121),(R Z7419 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z647,Z4280,Z647,Z647⟩,⟨Z1502,(R Z5466 u36 36),Z1502,Z1502⟩,⟨Z2437,(R (R Z6912 u10 10) u74 74),Z2437,Z2437⟩,⟨Z3208,(R Z7744 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z787,(R Z4514 u36 36),Z787,Z787⟩,⟨(R u91 Z1596 91),(R Z5788 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,Z7024,Z2639,Z2639⟩,Z3372⟩,⟨⟨Z1030,Z4684,Z1030,Z1030⟩,⟨(R u101 Z1933 101),Z6238,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2811,(R (R (R Z7226 u10 10) u74 74) u85 85),Z2811,Z2811⟩,Z3690⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z4126,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1383 91),Z5177,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),Z6773,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,Z7480,Z3100,Z3100⟩⟩,⟨⟨Z686,(R Z4332 u36 36),Z686,Z686⟩,⟨Z1518,Z5633,Z1518,Z1518⟩,⟨Z2463,(R Z6936 u98 98),Z2463,Z2463⟩,⟨Z3259,Z7771,Z3259,Z3259⟩⟩,⟨⟨Z819,Z4552,Z819,Z819⟩,⟨Z1645,(R Z5857 u120 120),Z1645,Z1645⟩,⟨Z2665,(R (R Z7048 u10 10) u74 74),Z2665,Z2665⟩,Z3460⟩,⟨⟨Z1113,Z4728,Z1113,Z1113⟩,⟨(R u101 Z1987 101),Z6512,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2864,(R (R (R Z7255 u10 10) u74 74) u98 98),Z2864,Z2864⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1181 88),Z5037,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2102 121),Z6676,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2934 121),(R Z7294 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4180,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R Z5342 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6851,Z2374,Z2374⟩,⟨Z3172,(R Z7585 u85 85),Z3172,Z3172⟩⟩,⟨⟨Z728,Z4416,Z728,Z728⟩,⟨Z1543,(R Z5749 u120 120),Z1543,Z1543⟩,⟨Z2547,(R Z6967 u85 85),Z2547,Z2547⟩,⟨Z3280,Z7852,Z3280,Z3280⟩⟩,⟨⟨(R Z932 u66 66),(R Z4608 u120 120),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1815,Z6060,Z1815,Z1815⟩,⟨(R u101 Z2729 101),Z7141,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5092 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,Z6730,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R Z7359 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4240 u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1470,Z5409,Z1470,Z1470⟩,⟨Z2418,Z6897,Z2418,Z2418⟩,⟨Z3196,(R Z7694 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z768,(R Z4474 u36 36),Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z5773 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2590 u98 98),Z7003,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3306⟩,⟨⟨(R Z1011 u24 24),(R Z4660 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1892 101),(R (R Z6190 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,(R (R Z7204 u10 10) u74 74),Z2788,Z2788⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4092,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u74 74),Z5145,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2239 44),(R (R (R Z6754 u10 10) u74 74) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7440,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z666,Z4292,Z666,Z666⟩,⟨Z1506,(R Z5532 u36 36),Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R Z6916 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3219,(R Z7755 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z801 u8 8),Z4526,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,Z5799,Z1622,Z1622⟩,⟨Z2645,Z7028,Z2645,Z2645⟩,Z3380⟩,⟨⟨Z1044,Z4692,Z1044,Z1044⟩,⟨(R u101 Z1941 101),(R Z6350 u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,(R (R Z7242 u10 10) u74 74),Z2824,Z2824⟩,Z3696⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),Z4144,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u91 Z1388 91),Z5184,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R Z6780 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,(R (R Z7491 u85 85) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z699,Z4348,Z699,Z699⟩,⟨Z1527,(R (R Z5668 u36 36) u120 120),Z1527,Z1527⟩,⟨Z2471,Z6941,Z2471,Z2471⟩,⟨Z3264,Z7787,Z3264,Z3264⟩⟩,⟨⟨Z826,(R Z4566 u36 36),Z826,Z826⟩,⟨(R u88 Z1649 88),(R Z5871 u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2681,(R (R Z7052 u10 10) u74 74),Z2681,Z2681⟩,Z3508⟩,⟨⟨(R u88 Z1132 88),Z4935,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1998 101),(R Z6538 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2871,(R (R Z7264 u10 10) u74 74),Z2871,Z2871⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),Z5061,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2119 44),(R (R Z6714 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2940 121),Z7304,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4194,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),(R Z5375 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,Z6870,Z2379,Z2379⟩,⟨Z3179,(R (R Z7593 u85 85) u98 98),Z3179,Z3179⟩⟩,⟨⟨Z739,(R Z4432 u36 36),Z739,Z739⟩,⟨Z1547,(R Z5754 u36 36),Z1547,Z1547⟩,⟨Z2558,Z6983,Z2558,Z2558⟩,Z3284⟩,⟨⟨Z936,Z4624,Z936,Z936⟩,⟨(R (R Z1865 u98 98) u108 108),Z6077,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),Z7164,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3891,Z139,Z139⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5115,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6735 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2973 121),Z7394,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4252,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1489,(R Z5433 u36 36),Z1489,Z1489⟩,⟨Z2429,(R (R Z6902 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3200,(R Z7735 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z773,Z4488,Z773,Z773⟩,⟨(R u27 Z1572 27),(R Z5778 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7008,Z2594,Z2594⟩,Z3313⟩,⟨⟨(R u88 Z1016 88),Z4668,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1896 101),(R (R Z6202 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u120 120),(R (R Z7209 u10 10) u74 74),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,⟨(R u27 Z1368 27),(R Z5154 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2276,(R (R Z6759 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7447 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨Z1510,(R Z5568 u120 120),Z1510,Z1510⟩,⟨(R u44 Z2446 44),Z6921,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3239,(R Z7759 u98 98),Z3239,Z3239⟩⟩,⟨⟨Z810,Z4536,Z810,Z810⟩,⟨(R Z1630 u24 24),Z5845,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2649,Z7034,Z2649,Z2649⟩,Z3386⟩,⟨⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u37 Z1962 37),Z6370,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2854 u120 120),(R (R Z7246 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u88 (R u72 Z396 72) 88),(R Z4152 u36 36),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u91 Z1392 91),Z5190,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2335,Z6788,Z2335,Z2335⟩,⟨(R u121 Z3132 121),Z7519,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4364,Z706,Z706⟩,⟨Z1531,(R Z5710 u36 36),Z1531,Z1531⟩,⟨(R Z2482 u108 108),Z6948,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3268,Z7794,Z3268,Z3268⟩⟩,⟨⟨Z894,(R (R Z4574 u36 36) u120 120),Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5966,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2688,Z7090,Z2688,Z2688⟩,Z3515⟩,⟨⟨(R u88 Z1136 88),Z4988,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6554 u98 98),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),(R (R Z7270 u10 10) u74 74),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3866,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u88 Z1232 88),Z5081,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6720,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z7317,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4208,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z5379 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6881,Z2388,Z2388⟩,⟨Z3184,(R Z7618 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z753,Z4446,Z753,Z753⟩,⟨Z1551,(R Z5761 u36 36),Z1551,Z1551⟩,⟨Z2568,(R Z6993 u98 98),Z2568,Z2568⟩,Z3291⟩,⟨⟨(R u91 Z971 91),(R Z4636 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1869 u108 108),Z6098,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2766,(R (R (R Z7178 u10 10) u74 74) u98 98),Z2766,Z2766⟩,Z3599⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4056,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1329,Z5125,Z1329,Z1329⟩,⟨(R u44 Z2224 44),Z6743,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2977 121),Z7406,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4268,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1498 u85 85),(R Z5450 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2433,(R (R (R Z6907 u10 10) u74 74) u98 98),Z2433,Z2433⟩,⟨Z3204,(R Z7739 u98 98),Z3204,Z3204⟩⟩,⟨⟨Z777,(R Z4500 u120 120),Z777,Z777⟩,⟨(R u91 Z1586 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z7013,Z2623,Z2623⟩,Z3326⟩,⟨⟨(R u88 Z1026 88),Z4676,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1901 101),(R (R Z6222 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R (R (R (R Z7217 u10 10) u74 74) u85 85) u98 98),Z2804,Z2804⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4116,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),Z5165,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2299,(R (R Z6763 u10 10) u74 74),Z2299,Z2299⟩,⟨Z3074,(R Z7451 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z679,Z4320,Z679,Z679⟩,⟨Z1514,Z5606,Z1514,Z1514⟩,⟨Z2451,Z6929,Z2451,Z2451⟩,⟨Z3247,(R Z7764 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u72 Z814 72),Z4544,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u88 Z1640 88),Z5850,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2656,(R (R (R Z7040 u10 10) u74 74) u85 85),Z2656,Z2656⟩,Z3443⟩,⟨⟨Z1103,(R Z4720 u120 120),Z1103,Z1103⟩,⟨(R u37 Z1972 37),(R (R Z6412 u85 85) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,(R (R (R Z7251 u10 10) u74 74) u98 98),Z2858,Z2858⟩,Z3749⟩⟩,⟨⟨⟨(R u72 Z401 72),Z4162,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u27 Z1396 27),Z5210,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,(R Z6807 u85 85),Z2348,Z2348⟩,⟨(R u121 Z3143 121),(R Z7526 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4380,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1535,Z5732,Z1535,Z1535⟩,⟨(R Z2486 u108 108),Z6956,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3272,Z7809,Z3272,Z3272⟩⟩,⟨⟨Z901,(R Z4584 u36 36),Z901,Z901⟩,⟨Z1765,(R (R Z6033 u10 10) u74 74),Z1765,Z1765⟩,⟨(R Z2695 u120 120),(R Z7118 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3531⟩,⟨⟨Z1140,(R (R Z5017 u36 36) u120 120),Z1140,Z1140⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6561 u98 98),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 Z2916 57),(R (R Z7280 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,Z5026,Z1164,Z1164⟩,⟨(R u57 Z2076 57),Z6654,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,(R Z4174 u120 120),Z512,Z512⟩,⟨(R u27 Z1401 27),Z5293,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,Z6837,Z2367,Z2367⟩,⟨Z3160,Z7564,Z3160,Z3160⟩⟩,⟨⟨(R Z723 u74 74),Z4404,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1540,Z5737,Z1540,Z1540⟩,⟨(R u121 Z2529 121),(R Z6962 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,Z7840,Z3277,Z3277⟩⟩,⟨⟨Z924,Z4598,Z924,Z924⟩,⟨Z1811,(R Z6050 u85 85),Z1811,Z1811⟩,⟨(R u37 Z2703 37),(R Z7134 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5089,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6727,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z7356 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4228,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1455,(R Z5404 u120 120),Z1455,Z1455⟩,⟨Z2406,Z6892,Z2406,Z2406⟩,⟨Z3193,(R Z7688 u98 98),Z3193,Z3193⟩⟩,⟨⟨Z764,Z4464,Z764,Z764⟩,⟨(R u27 Z1559 27),(R (R Z5770 u36 36) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2582,(R Z6999 u98 98),Z2582,Z2582⟩,Z3300⟩,⟨⟨(R u91 Z982 91),Z4652,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R (R Z6174 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2777 u38 38),(R (R Z7191 u10 10) u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4080,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1351,(R Z5138 u36 36),Z1351,Z1351⟩,⟨(R u44 Z2233 44),(R (R Z6750 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2982 121),(R Z7420 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z650,Z4284,Z650,Z650⟩,⟨Z1503,(R Z5472 u36 36),Z1503,Z1503⟩,⟨Z2438,(R (R Z6913 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3209,(R Z7745 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z789,(R Z4516 u36 36),Z789,Z789⟩,⟨(R u91 Z1597 91),Z5789,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,Z7025,Z2641,Z2641⟩,Z3373⟩,⟨⟨Z1031,Z4686,Z1031,Z1031⟩,⟨(R u101 Z1934 101),Z6250,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2813,(R (R (R Z7238 u10 10) u74 74) u98 98),Z2813,Z2813⟩,Z3691⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z4128,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u91 Z1384 91),(R Z5179 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),Z6776,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3101 u108 108),Z7481,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z687,Z4336,Z687,Z687⟩,⟨Z1519,(R Z5634 u120 120),Z1519,Z1519⟩,⟨Z2464,Z6937,Z2464,Z2464⟩,⟨Z3260,Z7773,Z3260,Z3260⟩⟩,⟨⟨(R u72 Z820 72),(R Z4556 u36 36),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u88 Z1646 88),(R Z5863 u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2675,(R (R Z7049 u10 10) u74 74),Z2675,Z2675⟩,Z3463⟩,⟨⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z6528,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2865,(R (R (R Z7256 u10 10) u74 74) u98 98),Z2865,Z2865⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1183 88),(R Z5038 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2106 121),Z6677,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),Z7296,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4184,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z5345,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,Z6852,Z2376,Z2376⟩,⟨Z3173,(R Z7587 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z729,Z4420,Z729,Z729⟩,⟨Z1544,Z5750,Z1544,Z1544⟩,⟨Z2553,(R Z6968 u85 85),Z2553,Z2553⟩,Z3281⟩,⟨⟨(R Z933 u66 66),Z4612,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1817,(R Z6062 u98 98),Z1817,Z1817⟩,⟨(R u101 Z2732 101),Z7142,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5095,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,(R (R Z6731 u10 10) u74 74),Z2211,Z2211⟩,⟨(R u57 Z2954 57),(R Z7361 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4244,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1476,(R Z5412 u120 120),Z1476,Z1476⟩,⟨Z2420,Z6898,Z2420,Z2420⟩,⟨Z3197,(R Z7695 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z770,(R Z4476 u36 36),Z770,Z770⟩,⟨(R u27 Z1566 27),(R Z5774 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2591 u98 98),Z7005,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3309⟩,⟨⟨Z1013,Z4662,Z1013,Z1013⟩,⟨(R u101 Z1893 101),(R (R (R Z6194 u10 10) u74 74) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2796,(R (R (R Z7205 u10 10) u74 74) u98 98),Z2796,Z2796⟩,Z3635⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4094,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1357 u74 74),(R Z5150 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2242 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7441,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z668,Z4296,Z668,Z668⟩,⟨Z1507,(R Z5544 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2442 44),Z6917,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3220,(R Z7756 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u72 Z805 72),Z4528,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1627 u24 24),Z5820,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2646,Z7030,Z2646,Z2646⟩,Z3382⟩,⟨⟨Z1046,(R Z4696 u120 120),Z1046,Z1046⟩,⟨(R u37 Z1959 37),Z6360,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2829,(R (R Z7243 u10 10) u74 74),Z2829,Z2829⟩,Z3727⟩⟩,⟨⟨⟨(R u88 (R u72 Z393 72) 88),Z4146,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u91 Z1389 91),(R Z5187 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z6782,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),(R Z7498 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z700,Z4352,Z700,Z700⟩,⟨Z1528,(R Z5671 u36 36),Z1528,Z1528⟩,⟨Z2475,Z6942,Z2475,Z2475⟩,⟨Z3265,Z7788,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z859 65),(R Z4568 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u88 Z1650 88),Z5872,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2682,(R Z7082 u85 85),Z2682,Z2682⟩,Z3509⟩,⟨⟨(R u88 Z1133 88),Z4945,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1999 101),(R Z6540 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2873,(R (R Z7266 u10 10) u74 74),Z2873,Z2873⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3861,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u88 Z1228 88),Z5076,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2128 44),Z6715,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2941 121),(R Z7307 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4196,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z5376 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z6871,Z2380,Z2380⟩,⟨Z3180,(R (R Z7594 u85 85) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z740,Z4436,Z740,Z740⟩,⟨Z1548,(R (R Z5757 u36 36) u120 120),Z1548,Z1548⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,Z3285⟩,⟨⟨(R u27 Z941 27),Z4626,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6078,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2753,Z7170,Z2753,Z2753⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5116,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),Z6737,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7398 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,Z4256,Z618,Z618⟩,⟨(R Z1494 u85 85),Z5441,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2430,(R (R Z6903 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3201,(R Z7736 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z774,Z4490,Z774,Z774⟩,⟨(R u91 Z1580 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z7010,Z2600,Z2600⟩,(R Z3314 u120 120)⟩,⟨⟨Z1018,Z4670,Z1018,Z1018⟩,⟨(R u101 Z1897 101),(R (R Z6210 u10 10) u74 74),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2801 u120 120),(R (R Z7211 u10 10) u74 74),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4104,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1371 27),(R Z5155 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2278 37),(R (R Z6760 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7448 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z673,Z4312,Z673,Z673⟩,⟨Z1511,Z5587,Z1511,Z1511⟩,⟨(R u44 Z2447 44),(R Z6922 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3240,(R Z7760 u98 98),Z3240,Z3240⟩⟩,⟨⟨(R u72 Z811 72),(R Z4538 u120 120),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1631 u24 24),(R Z5847 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2651,Z7035,Z2651,Z2651⟩,Z3390⟩,⟨⟨Z1100,(R Z4710 u120 120),Z1100,Z1100⟩,⟨(R u37 Z1969 37),Z6390,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2855 u120 120),(R (R Z7247 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u72 Z397 72),Z4154,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u91 Z1393 91),Z5191,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,Z6790,Z2341,Z2341⟩,⟨(R u121 Z3136 121),(R Z7522 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z707,Z4368,Z707,Z707⟩,⟨Z1532,(R (R Z5713 u36 36) u120 120),Z1532,Z1532⟩,⟨(R Z2483 u108 108),(R Z6949 u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3269,Z7803,Z3269,Z3269⟩⟩,⟨⟨(R u2 Z895 2),(R (R Z4576 u36 36) u120 120),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5978 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2689,Z7092,Z2689,Z2689⟩,Z3517⟩,⟨⟨(R u88 Z1137 88),Z5010,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6556 u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z7271 u10 10) u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3868,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5082,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z6721 u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2946,(R (R Z7322 u85 85) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z558 91),Z4210,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),(R Z5381 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R (R Z6884 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3186,(R Z7620 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z754,Z4448,Z754,Z754⟩,⟨Z1552,(R Z5765 u36 36),Z1552,Z1552⟩,⟨Z2571,(R Z6995 u98 98),Z2571,Z2571⟩,Z3293⟩,⟨⟨(R u91 Z973 91),Z4640,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6102 u10 10) u74 74),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2768,(R (R Z7182 u10 10) u74 74),Z2768,Z2768⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4060,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1330 u10 10),Z5127,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2226 44),Z6745,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2978 121),Z7408,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4272,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1499 u85 85),Z5452,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2434,(R (R Z6908 u10 10) u74 74),Z2434,Z2434⟩,⟨Z3205,(R Z7740 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z780,Z4504,Z780,Z780⟩,⟨(R u91 Z1590 91),(R (R Z5784 u36 36) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,Z7014,Z2626,Z2626⟩,Z3337⟩,⟨⟨(R u88 Z1027 88),(R Z4678 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1902 101),(R (R Z6224 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u120 120),(R (R (R Z7221 u10 10) u74 74) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3663⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4120,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1380 91),(R Z5174 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),(R Z6766 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3089,Z7465,Z3089,Z3089⟩⟩,⟨⟨Z680,Z4324,Z680,Z680⟩,⟨Z1515,(R Z5610 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2452 44),Z6932,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3251,(R Z7765 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z816,Z4546,Z816,Z816⟩,⟨(R u88 Z1641 88),Z5851,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2658,(R (R Z7042 u10 10) u74 74),Z2658,Z2658⟩,Z3446⟩,⟨⟨Z1104,Z4722,Z1104,Z1104⟩,⟨(R u37 Z1973 37),(R Z6438 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2860,(R (R (R Z7252 u10 10) u74 74) u98 98),Z2860,Z2860⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1397 27),(R Z5212 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R Z6809 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),(R Z7528 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4384 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1536,Z5733,Z1536,Z1536⟩,⟨(R Z2487 u108 108),Z6957,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3273,Z7810,Z3273,Z3273⟩⟩,⟨⟨Z913,(R Z4586 u36 36),Z913,Z913⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6034 u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2696 u120 120),Z7127,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3539⟩,⟨⟨Z1141,(R Z5018 u36 36),Z1141,Z1141⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6562 u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2923 57),(R (R Z7281 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),Z5029,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u121 Z2093 121),Z6661,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4176 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),(R Z5294 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R Z6842 u98 98),Z2368,Z2368⟩,⟨Z3167,Z7565,Z3167,Z3167⟩⟩,⟨⟨Z724,(R Z4408 u120 120),Z724,Z724⟩,⟨Z1541,(R Z5747 u120 120),Z1541,Z1541⟩,⟨Z2537,(R Z6963 u85 85),Z2537,Z2537⟩,⟨Z3278,Z7846,Z3278,Z3278⟩⟩,⟨⟨Z927,Z4600,Z927,Z927⟩,⟨Z1813,(R Z6052 u85 85),Z1813,Z1813⟩,⟨(R u37 Z2710 37),(R Z7135 u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5090,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2170,Z6728,Z2170,Z2170⟩,⟨(R u57 Z2951 57),(R Z7357 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4230,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1468,Z5405,Z1468,Z1468⟩,⟨Z2414,Z6893,Z2414,Z2414⟩,⟨Z3194,(R Z7691 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z765,Z4468,Z765,Z765⟩,⟨(R u27 Z1560 27),(R Z5771 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z7000 u98 98),Z2585,Z2585⟩,Z3302⟩,⟨⟨Z985,Z4656,Z985,Z985⟩,⟨(R u101 Z1890 101),(R (R Z6178 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z7192 u10 10) u74 74) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4084 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1354 u74 74),Z5141,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2235 44),(R (R (R Z6751 u10 10) u74 74) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7434 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z656,Z4288,Z656,Z656⟩,⟨Z1504,(R Z5490 u120 120),Z1504,Z1504⟩,⟨Z2439,(R (R Z6914 u10 10) u74 74),Z2439,Z2439⟩,⟨Z3210,(R Z7746 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z793,Z4520,Z793,Z793⟩,⟨(R u91 Z1598 91),Z5793,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,Z7026,Z2642,Z2642⟩,Z3376⟩,⟨⟨(R u88 Z1033 88),Z4688,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1939 101),(R Z6254 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2815,(R (R Z7239 u10 10) u74 74),Z2815,Z2815⟩,Z3692⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),Z4132,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z6777,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),Z7482,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z691,Z4344,Z691,Z691⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨Z2465,Z6938,Z2465,Z2465⟩,⟨Z3262,Z7774,Z3262,Z3262⟩⟩,⟨⟨(R u72 Z821 72),(R Z4560 u36 36),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u88 Z1647 88),(R Z5869 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2676,(R (R Z7050 u10 10) u74 74),Z2676,Z2676⟩,Z3469⟩,⟨⟨Z1115,Z4906,Z1115,Z1115⟩,⟨(R u101 Z1996 101),(R Z6534 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2867,(R (R Z7259 u10 10) u74 74),Z2867,Z2867⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1184 88),Z5039,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2112,Z6696,Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z7301,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R Z5363 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,Z6853,Z2377,Z2377⟩,⟨Z3174,(R (R Z7589 u85 85) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z733,Z4424,Z733,Z733⟩,⟨Z1545,Z5751,Z1545,Z1545⟩,⟨Z2554,(R Z6970 u85 85),Z2554,Z2554⟩,Z3282⟩,⟨⟨(R Z934 u66 66),Z4616,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1854,(R Z6064 u98 98),Z1854,Z1854⟩,⟨(R u101 Z2734 101),Z7149,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5098 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z6732,Z2214,Z2214⟩,⟨(R u57 Z2955 57),Z7366,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4248,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1477,Z5431,Z1477,Z1477⟩,⟨Z2424,Z6899,Z2424,Z2424⟩,⟨Z3198,(R Z7696 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z771,Z4480,Z771,Z771⟩,⟨(R u27 Z1570 27),(R (R Z5775 u36 36) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2592 u98 98),Z7006,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z1014 u24 24),Z4664,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1894 101),(R (R (R Z6196 u10 10) u74 74) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z7206 u10 10) u74 74),Z2797,Z2797⟩,Z3637⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4096,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1358 u74 74),(R Z5152 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6756 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7444 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z669,(R Z4300 u120 120),Z669,Z669⟩,⟨Z1508,(R Z5548 u36 36),Z1508,Z1508⟩,⟨Z2443,Z6918,Z2443,Z2443⟩,⟨Z3233,(R Z7757 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z806,Z4530,Z806,Z806⟩,⟨(R Z1628 u24 24),Z5829,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z7032,Z2647,Z2647⟩,Z3384⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4700,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u37 Z1960 37),(R Z6362 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,(R (R Z7244 u10 10) u74 74),Z2850,Z2850⟩,Z3737⟩⟩,⟨⟨⟨(R u72 Z394 72),Z4148,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u91 Z1390 91),(R Z5188 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,(R Z6783 u98 98),Z2325,Z2325⟩,⟨(R u57 Z3112 57),(R Z7500 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z701,(R Z4356 u120 120),Z701,Z701⟩,⟨Z1529,(R Z5689 u120 120),Z1529,Z1529⟩,⟨Z2476,Z6943,Z2476,Z2476⟩,⟨Z3266,Z7789,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z866 65),(R Z4570 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u88 Z1652 88),(R (R Z5962 u10 10) u74 74),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2683,(R Z7085 u98 98),Z2683,Z2683⟩,Z3510⟩,⟨⟨(R u88 Z1134 88),Z4964,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z2000 101),(R Z6550 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2876,(R (R Z7267 u10 10) u74 74),Z2876,Z2876⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3862,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u88 Z1229 88),Z5077,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 Z2129 44),Z6716,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2942 121),(R Z7310 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4204,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z5377 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z6872,Z2381,Z2381⟩,⟨Z3181,(R (R Z7595 u85 85) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z747,Z4440,Z747,Z747⟩,⟨Z1549,(R Z5758 u36 36),Z1549,Z1549⟩,⟨Z2562,Z6988,Z2562,Z2562⟩,Z3288⟩,⟨⟨(R u27 Z945 27),Z4628,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1867 u98 98),Z6079,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2755,(R (R Z7173 u10 10) u74 74),Z2755,Z2755⟩,Z3594⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4052,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1307,Z5120,Z1307,Z1307⟩,⟨(R Z2221 u108 108),Z6739,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7401 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,Z4260,Z621,Z621⟩,⟨(R Z1495 u85 85),Z5443,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2431,(R (R (R Z6904 u10 10) u74 74) u85 85),Z2431,Z2431⟩,⟨Z3202,(R Z7737 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z775,Z4492,Z775,Z775⟩,⟨(R u91 Z1584 91),(R Z5780 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z7011,Z2616,Z2616⟩,(R Z3315 u120 120)⟩,⟨⟨Z1019,Z4672,Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R (R Z6214 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u120 120),(R (R Z7212 u10 10) u74 74),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z4108 u120 120),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R Z5156 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),(R (R Z6761 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,(R Z7449 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z674,Z4316,Z674,Z674⟩,⟨Z1512,(R Z5594 u120 120),Z1512,Z1512⟩,⟨Z2449,Z6926,Z2449,Z2449⟩,⟨Z3245,(R Z7761 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u72 Z812 72),(R Z4540 u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1632 u24 24),(R Z5848 u120 120),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2652,(R (R Z7037 u10 10) u74 74),Z2652,Z2652⟩,Z3437⟩,⟨⟨Z1101,(R Z4712 u120 120),Z1101,Z1101⟩,⟨(R u37 Z1970 37),(R Z6408 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2856 u120 120),(R (R (R Z7248 u10 10) u74 74) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),Z4156,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨Z2342,Z6791,Z2342,Z2342⟩,⟨(R u121 Z3137 121),(R Z7523 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z711,Z4372,Z711,Z711⟩,⟨Z1533,(R Z5714 u36 36),Z1533,Z1533⟩,⟨(R Z2484 u108 108),Z6950,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3270,Z7805,Z3270,Z3270⟩⟩,⟨⟨Z896,(R Z4578 u36 36),Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6018,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2693,(R (R Z7097 u85 85) u98 98),Z2693,Z2693⟩,Z3519⟩,⟨⟨Z1138,(R Z5013 u36 36),Z1138,Z1138⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6558 u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2885 u24 24),(R (R Z7278 u10 10) u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3874,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5083,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6722,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2947 57),(R Z7329 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨Z1446,(R Z5399 u120 120),Z1446,Z1446⟩,⟨Z2392,Z6887,Z2392,Z2392⟩,⟨Z3187,(R Z7629 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z757,Z4452,Z757,Z757⟩,⟨Z1553,(R Z5767 u36 36),Z1553,Z1553⟩,⟨Z2574,(R Z6996 u98 98),Z2574,Z2574⟩,Z3294⟩,⟨⟨(R u91 Z977 91),Z4644,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z6114,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R (R Z7186 u10 10) u74 74),Z2771,Z2771⟩,Z3614⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,⟨(R Z1331 u10 10),(R Z5128 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2227 44),Z6746,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2979 121),(R Z7412 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4274 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R Z5454 u36 36),Z1500,Z1500⟩,⟨Z2435,(R (R Z6909 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3206,(R Z7742 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z783,Z4508,Z783,Z783⟩,⟨(R u91 Z1591 91),(R (R Z5785 u36 36) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,Z7022,Z2630,Z2630⟩,Z3339⟩,⟨⟨(R u88 Z1028 88),(R Z4680 u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u101 Z1903 101),(R (R Z6225 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,(R (R (R Z7224 u10 10) u74 74) u85 85),Z2806,Z2806⟩,Z3666⟩⟩,⟨⟨⟨Z352,Z4122,Z352,Z352⟩,⟨(R u91 Z1381 91),Z5175,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),Z6768,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3096,Z7474,Z3096,Z3096⟩⟩,⟨⟨Z681,Z4328,Z681,Z681⟩,⟨Z1516,(R Z5612 u36 36),Z1516,Z1516⟩,⟨(R u44 Z2453 44),(R Z6933 u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3252,(R Z7766 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u72 Z817 72),Z4548,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u88 Z1643 88),(R Z5853 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2660,(R (R (R Z7043 u10 10) u74 74) u98 98),Z2660,Z2660⟩,Z3449⟩,⟨⟨Z1105,Z4724,Z1105,Z1105⟩,⟨(R u37 Z1974 37),(R Z6494 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2861,(R (R (R Z7253 u10 10) u74 74) u98 98),Z2861,Z2861⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1398 27),(R Z5248 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R Z6812 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),(R Z7529 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4396,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1537,(R Z5734 u120 120),Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z6958,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3274,Z7811,Z3274,Z3274⟩⟩,⟨⟨Z918,(R Z4588 u36 36),Z918,Z918⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R Z6036 u10 10) u74 74),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨(R Z2698 u120 120),(R Z7128 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3540⟩,⟨⟨(R Z1146 u85 85),(R Z5020 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u72 Z2055 72),(R Z6564 u98 98),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2925 57),(R (R Z7282 u10 10) u74 74),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27927 ok27927)
